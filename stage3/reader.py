"""Read-only tools. No subprocess, script execution, or network capability."""
import copy
import hashlib
import time
import json
import os
from pathlib import Path


class Reader:
    def __init__(self, root, log=None):
        self.root = Path(root).resolve(strict=True)
        self.log = Path(log) if log else None
        self.reads = {}
        self.partial_reads = {}
        self.contract_evidence = set()
        self.contract_parts = {}
        self.delivery_budget = 24000

    def evidence_state(self):
        return (copy.deepcopy(self.reads), copy.deepcopy(self.partial_reads), set(self.contract_evidence),
                copy.deepcopy(self.contract_parts))

    def restore_evidence(self, state):
        self.reads, self.partial_reads, self.contract_evidence, self.contract_parts = state

    def record_read(self, path, start, end, digest):
        if start <= end:
            ranges = self.reads.setdefault(path, [])
            interval = (start, end, digest)
            if interval not in ranges:
                ranges.append(interval)

    @staticmethod
    def record_part(partials, key, start, end, total):
        intervals = partials.setdefault(key, [])
        if (start, end) not in intervals:
            intervals.append((start, end))
        reached = 0
        for first, stop in sorted(intervals):
            if first > reached:
                break
            reached = max(reached, stop)
        return reached == total

    def path(self, name):
        if not isinstance(name, str) or Path(name).is_absolute() or '\\' in name:
            raise ValueError('Use an input-relative POSIX path')
        if '..' in Path(name).parts:
            raise ValueError('Parent traversal is forbidden')
        path = (self.root / name).resolve(strict=True)
        if not path.is_relative_to(self.root):
            raise ValueError('Resolved path escapes input boundary')
        return path

    def canonical_name(self, name):
        return self.path(name).relative_to(self.root).as_posix()

    def lines(self, name):
        path = self.path(name)
        if not path.is_file():
            raise ValueError('Not a regular file')
        # Reject oversized/binary files explicitly rather than pretending they are empty.
        if path.stat().st_size > 8_000_000:
            raise ValueError('File exceeds 8 MB text limit; record this coverage gap')
        data = path.read_bytes()
        if b'\0' in data:
            raise ValueError('Binary file is not supported')
        return data.decode('utf-8', errors='strict').splitlines(), hashlib.sha256(data).hexdigest()

    def files(self, directory):
        base = self.path(directory)
        if base.is_file():
            yield base.relative_to(self.root).as_posix()
            return
        if not base.is_dir():
            raise ValueError('Not a directory or file')
        for parent, dirs, files in os.walk(base, followlinks=False):
            dirs[:] = sorted(d for d in dirs if not (Path(parent) / d).is_symlink())
            for name in sorted(files):
                yield (Path(parent) / name).relative_to(self.root).as_posix()

    def execute(self, action):
        try:
            op = action['tool']
            name = action.get('path', '.')
            if op == 'list':
                base = self.path(name)
                if not base.is_dir():
                    raise ValueError('Not a directory')
                offset = self.integer(action, 'offset', 0, 0, 1_000_000)
                items = []
                for p in sorted(base.iterdir()):
                    item = {'path': p.relative_to(self.root).as_posix()}
                    try:
                        target = self.path(item['path'])
                        item['kind'] = 'directory' if target.is_dir() else 'file'
                    except (ValueError, OSError):
                        item['kind'] = 'blocked_or_missing_link'
                    items.append(item)
                result = {'entries': items[offset:offset + 100], 'total': len(items),
                          'truncated': offset + 100 < len(items), 'next_offset': offset + 100}
            elif op == 'read':
                result = self.read(action)
            elif op == 'search':
                result = self.search(action)
            elif op == 'batch':
                result = self.batch(action)
            else:
                raise ValueError('Unknown tool; only list, search, read, batch are allowed')
        except (KeyError, ValueError, OSError, UnicodeError, TypeError) as exc:
            result = {'error': str(exc)}
        if self.log:
            with self.log.open('a', encoding='utf-8') as stream:
                stream.write(json.dumps({'action': action, 'result': result}, ensure_ascii=False) + '\n')
        return result

    def read(self, action):
        name = action.get('path', '.')
        start = self.integer(action, 'start', 1, 1, 10_000_000)
        count = self.integer(action, 'count', 120, 1, 200)
        column = self.integer(action, 'start_column', 1, 1, 8_000_000)
        lines, digest = self.lines(name)
        if start > max(1, len(lines)):
            raise ValueError('Start line exceeds file length')
        file_end = max(1, len(lines))
        default_end = min(file_end, start + count - 1)
        boundary = self.integer(action, 'end', default_end, start, file_end)
        continuation = {'end': boundary, 'count': count}
        canonical = self.canonical_name(name)
        base = {'path': canonical, 'sha256': digest, 'total_lines': len(lines)}
        capacity = min(self.delivery_budget, 24000) - len(json.dumps(base, ensure_ascii=False)) - 400
        selected, size = [], 0
        if column == 1:
            for index in range(start - 1, min(len(lines), boundary, start - 1 + count)):
                entry = {'line': index + 1, 'text': lines[index]}
                cost = len(json.dumps(entry, ensure_ascii=False)) + 2
                if size + cost > capacity:
                    break
                selected.append(entry)
                size += cost
        if not selected and lines:
            return self.read_line_part(base, start, lines[start - 1], column, capacity, boundary, continuation)
        if column != 1:
            raise ValueError('Start column exceeds file length')
        end = start + len(selected) - 1
        self.record_read(canonical, start, end, digest)
        next_action = ({'tool': 'read', 'path': canonical, 'start': end + 1, **continuation}
                       if end < min(boundary, len(lines)) else None)
        return {**base, 'lines': selected, 'start': start, 'end': end,
                'truncated': next_action is not None, 'next_start': end + 1, 'next_action': next_action}

    def read_line_part(self, base, line, text, column, capacity, boundary, continuation):
        if column > len(text):
            raise ValueError('Start column exceeds line length')
        start = column - 1
        low, high = start, min(len(text), start + max(0, capacity))
        while low < high:
            middle = (low + high + 1) // 2
            if len(json.dumps(text[start:middle], ensure_ascii=False)) <= capacity:
                low = middle
            else:
                high = middle - 1
        if low == start:
            raise ValueError('No source text fits the remaining delivery budget')
        path, digest = base['path'], base['sha256']
        complete = self.record_part(self.partial_reads, (path, line, digest), start, low, len(text))
        if complete:
            self.record_read(path, line, line, digest)
        if low < len(text):
            next_action = {'tool': 'read', 'path': path, 'start': line, 'start_column': low + 1}
        elif line < boundary:
            next_action = {'tool': 'read', 'path': path, 'start': line + 1}
        else:
            next_action = None
        if next_action:
            next_action.update(continuation)
        return {**base, 'partial_line': {'line': line, 'start_column': column, 'end_column': low,
                                        'text': text[start:low], 'line_complete': complete},
                'truncated': next_action is not None, 'next_action': next_action}

    def search(self, action):
        name = action.get('path', '.')
        query = action.get('query')
        if not isinstance(query, str) or not 1 <= len(query) <= 200:
            raise ValueError('Literal search requires 1–200 characters')
        offset = self.integer(action, 'offset', 0, 0, 1_000_000)
        start = self.integer(action, 'start_line', 1, 1, 10_000_000)
        limit = self.integer(action, 'limit', 20, 1, 40)
        paths = list(self.files(name))
        matches, skipped, size = [], [], 0
        edge_scan = getattr(self, "edge_search", False)
        stop = len(paths) if edge_scan else min(len(paths), offset + 100)
        deadline = time.monotonic() + 3
        for index in range(offset, stop):
            if edge_scan and index > offset and time.monotonic() >= deadline:
                return self.search_result(action, matches, skipped, index, 1, len(paths))
            filename = paths[index]
            try:
                lines, _ = self.lines(filename)
            except (ValueError, OSError, UnicodeError) as exc:
                skipped.append({'path': filename, 'error': str(exc)[:120]})
                if len(skipped) >= 10:
                    return self.search_result(action, matches, skipped, index + 1, 1, len(paths))
                continue
            for number in range(start if index == offset else 1, len(lines) + 1):
                line = lines[number - 1]
                if query not in line:
                    continue
                item = {'path': filename, 'line': number, 'text': line[:160],
                        'line_truncated': len(line) > 160}
                cost = len(json.dumps(item, ensure_ascii=False))
                if matches and (len(matches) >= limit or size + cost > 6000):
                    return self.search_result(action, matches, skipped, index, number, len(paths))
                matches.append(item); size += cost
        return self.search_result(action, matches, skipped, stop, 1, len(paths))

    @staticmethod
    def search_result(action, matches, skipped, offset, line, total):
        more = offset < total
        return {'matches': matches, 'skipped': skipped, 'truncated': more,
                'next_offset': offset, 'next_start_line': line,
                'next_action': {**action, 'offset': offset, 'start_line': line} if more else None,
                'note': 'Discovery snippets only, not read evidence. Follow next_action to avoid skipping matches.'}

    def batch(self, action):
        actions = action.get('actions')
        if (not isinstance(actions, list) or not 1 <= len(actions) <= 8
                or any(not isinstance(a, dict) or a.get('tool') not in ('read', 'search', 'list') for a in actions)):
            raise ValueError('batch requires 1–8 independent read/search/list actions; no nested batches')
        budget = min(24000, self.delivery_budget)
        before = self.evidence_state()
        result = {'results': [{'action': item, 'result': None} for item in actions],
                  'note': 'Inspect each result for errors and use any next_action to continue.'}

        def collect(share):
            previous_budget = self.delivery_budget
            try:
                self.delivery_budget = share
                for row in result['results']:
                    row['result'] = self.execute(row['action'])
                    if len(json.dumps(result, ensure_ascii=False)) > budget:
                        return False
                return True
            finally:
                self.delivery_budget = previous_budget

        available = budget - len(json.dumps(result, ensure_ascii=False))
        if collect(budget):
            return result
        self.restore_evidence(before)
        # Large reads may fit together when each returns a smaller page.
        before = self.evidence_state()
        for row in result['results']:
            row['result'] = None
        if available > 0 and collect(available // len(actions)):
            return result
        self.restore_evidence(before)
        return {'not_delivered': True, 'reason': 'batch result exceeds the delivery budget',
                'instruction': 'Split this batch or narrow ranges and retry.'}

    @staticmethod
    def integer(action, key, default, low, high):
        value = action.get(key, default)
        if type(value) is not int or not low <= value <= high:
            raise ValueError(f'{key} must be an integer in [{low}, {high}]')
        return value
