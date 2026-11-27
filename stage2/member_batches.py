"""Order functions consistently within a recursive component."""
from collections import deque


def member_order(members, nodes, outgoing, incoming, dependencies):
    component = set(members)

    def rank(ident):
        source = nodes[ident]["source"]
        return source["path"], source["line"], nodes[ident]["name"], ident

    roots = [ident for ident in members if dependencies[ident] - component or any(
        call["caller"] not in component for call in incoming[ident].values())]
    order, seen = [], set()
    for root in [*sorted(roots, key=rank), *sorted(members, key=rank)]:
        queue = deque([root])
        while queue:
            ident = queue.popleft()
            if ident in seen:
                continue
            order.append(ident)
            seen.add(ident)
            targets = {call["callee"] for call in outgoing[ident].values()} & component
            queue.extend(sorted(targets - seen, key=rank))
    return order
