# 程序需求与接口

更新日期 2026-11-23。本文记录 v2 已实现的程序接口，供后续阶段使用。全局流程与尚待开发的内容见 [开发初稿](WHOLE_LIBRARY_DEVELOPMENT_DRAFT.md)。

## 阶段一 调用图与待证明范围

### 运行条件

首版面向 C。用户提供可编译的源码树、实际编译数据库及必要的生成文件。每个编译单元采用一套编译配置。如果实际构建失败，应先修复构建环境或输入，再启动阶段一。阶段一本身只运行图分析器和 Clang 语法分析，因此它报告的是分析结果。

从 v2 根目录执行 `bash scripts/setup_graph.sh` 安装固定版本的 FM-Agent、CodeGraph 及其 Python 环境。已有相同版本环境可通过 `--deps-root` 指定其所在目录。环境检查要求 FM-Agent 处于固定提交且受版本控制的文件无改动。

### 命令行

```bash
python3 -m stage1 \
  --target /path/to/target \
  --compile-commands /path/to/build/compile_commands.json \
  --configuration 'Linux x86_64 release' \
  --output runs/example
```

| 参数 | 合同 |
| --- | --- |
| `--target` | 目标源码根目录 |
| `--compile-commands` | 实际编译数据库，支持 `arguments` 或 POSIX 格式的 `command` |
| `--configuration` | 平台、架构及配置说明。编译参数来自数据库 |
| `--entry` | 可重复。支持唯一函数名、`相对路径:函数名` 或输出中的函数 ID。省略时选择配置范围内的全部待证明函数 |
| `--reuse-libraries` | 可选。指定已证明复用库的 JSON 文件 |
| `--output` | 尚不存在的运行目录，须位于所有输入源码树之外 |
| `--deps-root` | 可选。包含 `.deps` 与 `.venv-graph` 的目录。默认使用 v2 根目录 |
| `--clang` | 可选。Clang 可执行文件的路径或命令名；默认从启动环境的 `PATH` 查找 `clang`。显式指定无效时报告错误，不回退到其他编译器 |

阶段一将选中的 Clang 转为绝对路径，所有编译器探测和 AST 分析均使用该路径，并在 `provenance.clang_path` 中记录。Python 接口对应 `analyze(..., clang=...)`。阶段二预处理复用此路径，并继续核对版本与目标平台；旧阶段一结果没有该字段时才从当前 `PATH` 查找。记录的路径不可用时报告配置错误，不静默换用其他 Clang。

两个阶段的 Clang 子进程均继承启动 spec-tool 时的环境，包括 `PATH`、`LD_LIBRARY_PATH`、`CPATH` 和 `C_INCLUDE_PATH`。阶段一仅覆盖构图后端的内部控制项，以固定所选编译器和本次快照编译数据库。环境本身不写入结果；跨阶段运行时应保持会影响头文件搜索的环境一致，编译器版本一致不代表环境也一致。

复用库配置示例。

```json
[
  {
    "id": "refmath",
    "root": "../refmath",
    "version": "v1.0",
    "compile_commands": "../refmath/build/compile_commands.json",
    "materials": ["../specs/refmath"]
  }
]
```

`id` 和 `root` 必填。ID 须唯一，以小写字母开头，可使用小写字母、数字、下划线和连字符。`target` 保留给待证明库。相对路径以配置文件目录为基准。允许将目标库内的子目录显式指定为复用库。

`version`、`compile_commands` 和 `materials` 可省略。目标项目的数据库已覆盖复用库编译单元时，直接使用对应记录。复用库编译单元由独立数据库描述时，提供该数据库以索引函数定义。只提供复用库目录时，可索引目标编译单元实际包含的复用头文件声明；复用库其余源码的覆盖情况见输出。`materials` 记录存在的契约、Rocq 文件或目录位置，供阶段二、三按需查找。

### 编译配置与复用判定

用户通过 `--target` 提供一份源码。阶段一在运行目录内自动建立一份供 CodeGraph、Clang 和后续阶段共用的快照；独立库的快照目录使用 `project/lib-<库ID>/`，嵌套的复用库沿用父库快照中的子目录。后续阶段按 `libraries[库ID].snapshot_root` 定位原文，旧运行仍使用各自记录的路径。程序重映射编译数据库中指向这些根目录的路径。数据库显式引用的外部头文件和构建目录仍可能需要原位置可访问。指向源码根之外的符号链接暂不支持。Clang 分析使用数据库的宏和头文件搜索路径，保留编译器系统头文件。分析范围以指定根目录中的 `.c` 编译单元及实际包含的头文件为准，当前版本针对常见的 Clang 兼容参数和项目布局。

阶段一按函数名、Clang 函数类型、链接属性和源码位置索引复用库。实际调用通过 Clang 声明链和目标定义归属确认。跨编译单元的复用定义要求有复用库声明来源和匹配的函数类型。只有已解析的复用库声明时，按用户提供的库及其构建配置建立声明边界。同名本地定义留在目标集，来源有歧义的调用保留为分析缺口。用户提供的复用库版本和当前构建配置应相互匹配，阶段二据此定位并检查对应契约。

### 输出契约

成功完成分析后，运行目录内的 `stage1.json` 是供后续阶段读取的入口。新文件使用紧凑 JSON，磁盘 `schema_version` 为 2。读入后恢复原有逻辑结构，历史磁盘版本 1 仍可直接读取。应一并保留 `project/` 和 provenance 指向的值流索引（新运行为 `value-flow.jsonl`）。该索引按翻译单元保存调用与指针赋值的来源，摘要绑定到本次快照。旧图缺少值流记录时，阶段二会报告索引缺口；可从相同源码和配置重新运行阶段一以取得这些证据。

| 字段 | 含义 |
| --- | --- |
| `status` | `analysis_completed` 表示运行结束，且未报告影响所选范围的分析缺口。`partial_analysis` 表示存在解析失败或范围内分析缺口 |
| `configuration` | 用户提供的配置说明 |
| `libraries` | 按库 ID 索引。每项包含 `source_root`、相对于运行目录的 `snapshot_root`、可选版本信息及 `materials` |
| `graph.nodes` | 按函数 ID 索引。每项包含库、函数名、符号、类型、链接属性、源码位置、状态及 `selected` 标记 |
| `graph.edges` | 从调用者到被调用者的边。每条边有 `caller`、`callee` 和 `callsites`。调用点包含文件位置、类别和证据来源 |
| `graph.reuse_index` | 从成功解析的编译单元取得的复用库声明及定义，可按名称和类型查询 |
| `graph.external_calls`、`graph.analysis_gaps` | 全图已识别的外部调用与分析缺口 |
| `scope` | 范围选择、待证明函数 ID、复用边界、递归分量及分量依赖 |
| `coverage` | 编译单元解析状态、未纳入配置的源码清单、所选范围内的分析缺口和外部调用 |
| `provenance` | 后端版本、编译数据库与分析适配器摘要、分析副本文件摘要、原始构图文件位置 |

位置字段采用一基行号。`source` 对应函数定义的位置，具有 `path`、`line`、`column` 和包含末行的 `end_line`。已归属源码的路径相对于所属库根目录，Clang 未提供列号时为 0。调用点路径相对于调用方库根目录，库外声明可以记录绝对路径。函数 ID 由库、源码位置、符号和类型计算，绑定这次源码组织及配置。源码行号或类型发生变化后应重新读取 ID。

成功解析的定义在逻辑图中附带 `translation_units`，列出看到该定义的编译单元。同一位置且同一类型的头文件定义会共用节点，并合并已识别的边。阶段二读取这类定义时应结合编译单元的参数检查宏差异。

磁盘版本 2 在 `graph.translation_units` 保存唯一的编译单元记录，在 `graph.translation_unit_groups` 保存编译单元下标序列。节点用 `translation_unit_group` 引用对应组。两级下标均从 0 开始。组内顺序和重复项照原数据保存，空组和缺少组字段分别对应空列表和缺少 `translation_units`。统一读取入口还原逻辑图并共享相同的只读组。原始后端图、值流索引、调用边及覆盖记录沿用各自格式。

函数状态为 `definition`、`reference_declaration` 或 `syntax_fallback`。最后一种来自编译单元解析失败时的旧版语法回退，类型可为空。调用点类别为 `direct`、`indirect_candidate` 或 `candidate`。候选边用于保守纳入可能的待证明目标，需结合 `analysis_gaps` 使用。旧版原始边、间接调用诊断和 Clang 错误保存在 `raw-graph.json`。其中的路径对应运行时的分析副本。

当调用点直接引用 Clang 标记为内建函数的隐式 `__builtin_*` 声明时，`graph.external_calls` 记录 `kind: "compiler_builtin"`、函数名、类型和调用位置。该记录的 `declaration_library` 和 `declaration` 均为 `null`。阶段二可以使用这条记录识别宏展开后的调用目标。

`scope` 字段如下。

| 字段 | 含义 |
| --- | --- |
| `mode`、`entry_ids` | `whole_library` 或 `entries`，以及已解析的入口 ID |
| `function_ids` | 阶段二应处理的目标函数 ID。全库模式包括无调用者的函数，入口模式沿已解析和候选调用边向下展开 |
| `reached_ids` | 范围遍历触及的函数，含为识别回调而查看的复用函数 |
| `reuse_boundaries` | 已识别的目标库到复用库调用边。callee 指向已有定义或复用声明 |
| `callback_dependencies` | 通过已知复用调用链回到目标库的依赖，用于调度 |
| `components`、`component_edges` | 待证明函数的强连通分量和分量间依赖。分量按调用者优先排列，边为 `[调用者分量 ID, 被调用者分量 ID]` |

阶段二从 `scope.function_ids` 和 `graph.nodes` 取得规约生成任务，通过 `libraries[节点库].snapshot_root / 节点.source.path` 读取函数原文。遇到 `reuse_boundaries` 时，按复用库、函数身份和配置定位其契约，检查调用处的前提和返回保证。已知回调继续纳入目标范围。存在 `partial_analysis` 时，阶段二应先检查缺口对当前函数及范围覆盖的影响。

命令行退出码为 0（分析完成）、2（部分分析，仍写出 `stage1.json`）、1（输入、环境或运行失败）。若失败发生在运行目录创建后，会写出 `failure.json` 并保留已有日志。命令行用法错误由 argparse 以退出码 2 报告，此时不会产生分析结果。调用方应同时检查 `stage1.json` 是否存在。

### 关键函数

| 实现 | 函数职责 |
| --- | --- |
| `stage1.pipeline.analyze` | Python 调用入口。接收与命令行对应的关键字参数，返回原逻辑版本 1 字典和普通列表，并写出磁盘版本 2 |
| `stage1.result.load_stage1`、`read_stage1` | 统一读取两个磁盘版本并返回逻辑版本 1。`read_stage1` 一并返回原始文件字节的 SHA-256，两者都支持核对预期摘要 |
| `stage1.inputs.read_inputs`、`compilation_units` | 读取源码根和复用库说明，检查并合并编译数据库 |
| `stage1.inputs.prepare_snapshot` | 建立分析副本，重映射源码及编译命令 |
| `stage1.fm_graph_worker.main` | 调用沿用的 FM-Agent、CodeGraph 和 Clang 后端，保留原始边与解析记录 |
| `stage1.ast_records.collect` | 从成功解析的 Clang AST 取得函数声明、定义和直接调用证据 |
| `stage1.graph.build_graph` | 结合 AST 与旧版候选边建立函数身份，确认复用边界并记录外部调用和分析缺口 |
| `stage1.graph.compute_scope` | 按入口或全库模式计算范围，保留已知回调，按强连通分量组织待证明函数 |

Python 入口示例。

```python
from stage1.pipeline import analyze

result = analyze(
    target="/path/to/target",
    compile_commands="/path/to/build/compile_commands.json",
    configuration="Linux x86_64 release",
    entries=("main.c:entry",),
    reuse_libraries="/path/to/reuse.json",
    output="runs/example",
)
```

### 验收与限制

设置 `LST_RUN_GRAPH_TESTS=1` 后执行 `python3 -m unittest discover -s tests -v`。如使用外部已安装的固定后端，再设置 `LST_DEPS_ROOT`。测试覆盖多入口、共享依赖、递归、复用截断、同名本地函数、已知回调、头文件声明复用、条件编译、未知间接调用以及 GCC 可编译而 Clang 解析失败的情况。

函数指针沿用旧后端的候选分析，解析不全时记录缺口。只通过复用库头文件确认身份时，工具无法从未参与分析的复用库函数体中发现回调。库外显式依赖若未包含在分析副本内，其内容不受副本摘要覆盖。当前运行只反映指定编译配置下的静态分析结果。

### 后续优化（低优先级）：精简调用图与增量读取

本轮已将阶段一结果改为紧凑 JSON，并集中存储节点上的编译单元及其组。2026-11-30 十函数实验使用的全库基线图按紧凑 JSON 计约 56.03 MB，其中节点上的编译文件列表约占 32.55 MB。后续可再评估函数目录、调用索引和按需加载。

阶段二 v3 检查点以快照路径和内容指纹引用只读基线，保存函数的补边发现，读取时还原完整图。调度器重新规划时，可直接遍历原有出边与本轮新增出边，避免为叠加少量新边而复制整图。新增目标引起的可达范围和递归分量变化仍需计算。验收时比较改造前后的调用位置、可达函数、复用边界及中断恢复结果，并测量检查点大小和重新规划的内存开销。

## 阶段二 自然语言规约生成

正式入口为 `python3 -m stage2`，Python 入口为 `stage2.pipeline.run`。阶段二按[反馈栈设计](STAGE2_FEEDBACK_STACK_DESIGN.md)先补边、冻结图，随后自顶向下编写带条件的规约、处理带来源的反馈，最后按具体用法向上归结状态。

```bash
python3 -m stage2 --stage1 runs/graph/stage1.json --top-level-spec docs/top-level.md --output runs/specs
```

- `--stop-after-functions` 限定本轮纳入的函数，`--workers` 指定并行角色会话上限。已纳入的强连通分量成员在同一首稿任务内协调供需，普通函数也可合批。逐函数记录结果。阶段二不设工具级上下文字符上限。
- 首次补边与写作共用 `--first-draft-seconds` 预算（默认 720 秒/函数）。整批可用时间等于本批各成员剩余时间之和，共享会话实际耗时只扣一次。审核及后续修订单独计时。
- `--background`、`--reuse-contracts`、`--contract-store` 分别指定补充材料、复用接口和内建规约。按函数保存正文与供需版本，按审核保存所用版本、材料引用和具体结论。模型以补证问题或反例向条款作者反馈。
- 新运行使用空输出目录。以相同输入、规则和设置使用 `--resume`，从已保存的步骤继续。可重试运行错误保留暂停帧。待定、阻塞及首稿超时分别保留依据和运行原因；本轮收尾后统一进入阶段三。
- 新磁盘格式 v4 延续 v3 的调用图增量。当前供需按调用位置引用版本表，正文在 `records[id].spec`。通过 `stage2.result.read_stage2` 读取 v1～v4 的完整视图，包括供需、审核理由和函数摘要。改变存储或规则后的历史检查点可用于交接，继续调度须使用创建时的版本。
- 正向审核、反向审核及补边后重跑的接口和验收见[阶段二审核与恢复需求](STAGE2_REVIEW_REQUIREMENTS.md)。在所列前提下规约正确且必要保障均已落实，记 `approved`；规约在这些前提下正确但仍有必要假设待证，记 `conditional`；即使前提成立仍有合法反例，记 `blocked`。正向审核取消逐调用位置的 `guarantees`。反向审核只接收当前函数给直接 callee 的供需和对应 callee 已验证的 spec，按实际用法判断调用前提与所需保证是否匹配，逐层向上传递已验证的性质。

分量版通过独立入口运行，组内统一写作、统一审核及检查点格式见[阶段二分量版设计](STAGE2_COMPONENT_DESIGN.md)。

## 阶段三 参考检索与公共内容生成

阶段三从阶段二的公共内容需求出发，读取目标函数、规约和调用点，检索相关的参考材料，生成并独立审核自然语言定义、引理和 strategy 建议。结果同时记录所用依据、适用条件和剩余证明义务。设计与验收情形见 [阶段三开发方案](STAGE3_DEVELOPMENT_PLAN.md)。

### 命令行

在 v2 根目录启动。生产 CLI 使用 Linux 或 WSL 下安装在 `/usr`（含 `/usr/local`）的 Codex CLI、可用的 `bwrap` 和基于 `~/.codex/auth.json` 的登录。模型通过临时会话接收输入和工具反馈，宿主执行受限的只读材料操作。

```bash
python3 -m stage3 \
  --stage2 runs/specs/stage2.json \
  --references reference-libraries.json \
  --output runs/common
```

| 参数 | 用途 |
| --- | --- |
| `--stage2` | 阶段二 `stage2.json`。需保留其绑定的阶段一文件、`project/` 源码副本和阶段二引用的其他文件 |
| `--stage1` | 可选。显式指定阶段一文件的位置，文件摘要须与阶段二记录一致。省略时使用 `stage1_result` |
| `--references` | 可选。参考库清单的 JSON 文件。省略时使用空参考索引，仍可按目标依据起草或记录缺口 |
| `--top-level-spec`、`--background` | 可选。分别提供一份顶层规约文件及可重复指定的背景文件或目录。阶段二显式提交的顶层规约自动进入需求材料包，已引用材料保留原出处和摘要 |
| `--output`、`--resume` | 新建运行目录，或使用既有运行目录和匹配的输入续跑 |
| `--need-id`、`--max-needs` | 可重复选择已有的需求 ID，或限制本次处理的排队需求数。初次运行仍导入全部需求，可从输出的需求表取得 ID，再续跑选中的需求 |
| `--model`、`--reasoning-effort` | 默认 `gpt-6.2-sol` 和 `high` |
| `--timeout`、`--context-chars`、`--max-requests` | 默认每条需求跨生成、审核和修订共 600 秒、24 次模型请求，会话上下文预算为 100000 字符 |
| `--max-read-chars`、`--max-reads`、`--max-files` | 每条需求新读参考原文的字符、交付次数和不同文件数上限，默认分别为 60000、24、12。向独立审核转交已经读取的原文单独计入统计 |
| `--max-revisions` | 每条需求的修订轮次上限，默认 1 |

运行时在标准错误输出需求 ID 与处理状态，结束时在标准输出写出 JSON 摘要。退出码 1 表示输入或运行错误，130 表示手动中断。显式提供 `--need-id` 时，选中需求均为 `accepted` 返回 0，否则返回 2。省略 `--need-id` 时，运行状态为 `partial` 返回 2，`completed` 或因本次处理上限而处于 `in_progress` 返回 0。命令行用法错误也由 argparse 返回 2。

### 材料、索引与引用

参考库清单示例。

```json
{
  "libraries": [
    {
      "id": "resource-library",
      "role": "reference",
      "root": "../proofs",
      "files": ["theories/**/*.v", "qcp/*.strategies"],
      "version": "v1.0",
      "configuration": "QCP proof configuration"
    },
    {
      "id": "refmath",
      "role": "reuse",
      "root": "../refmath"
    }
  ]
}
```

也可直接提供库记录数组。`id` 和 `root` 必填，库 ID 唯一，相对根路径以清单所在目录为基准。`role` 默认为 `reference`。要按阶段一函数身份补查复用契约，使用 `reuse` 角色和相同的库 ID。`files` 可省略，指定时使用相对于库根目录的 POSIX 路径或 glob。省略时递归发现 `.c`、`.h`、`.v` 和 `.strategies`。显式指定的其他格式可作为文本文件检索。版本和配置随条目保存。

- 证据读取使用阶段一源码清单和摘要定位函数原文及编译参数，按阶段二材料别名还原已引用的背景和契约。调用条件和检查通过 `call_id` 关联，保留检查保存方，多个调用位置各有记录。复用契约按实际被调函数的库和路径及阶段二为该函数显式绑定的区间定位，保留命名分支。索引中同路径但摘要不同的复用契约是版本待核对的候选。
- C 索引记录函数声明及 QCP 命名契约、`With`、`Require`、`Ensure` 和 Coq 指令。Rocq 索引记录声明、可识别的参数和逻辑结构、导入关系及单独的证明体区间，可标出部分生成验证材料。strategy 索引记录多行规则的编号、左右侧、检查和动作。无法识别的结构保留出处。
- 生成和审核通过 `list_files`、`search_references`、`list_entries` 和 `related_entries` 查候选，通过 `read_entry` 读取原文，通过 `list_sources`、`read_source` 查目标与背景材料，并可通过 `shared_items` 查已经审核的内容。搜索支持 `text`、`objects`、`have`、`need`、`symbols` 和 `kind`，也可按文件、库或角色限缩范围。`related_entries` 返回显式符号、导入、契约和证明关系的线索，保留歧义候选。
- 原文引用采用条目 ID、路径、从 1 起算且包含末行的 `start_line`、`end_line` 和 `file_sha256`。参考路径相对于对应库根，目标证据使用运行材料别名。程序校验引用是否在本次会话实际交付，独立审核以正文和原文检查方向、目标条件、依赖和内容。

### 输出和续跑

生产运行输出 `stage3.json` 和 `stage3.md`。JSON 采用 `schema_version: 2` 和 `mode: "production"`，是续跑与下游读取入口。Markdown 在本次运行结束时从 JSON 导出。

| 字段 | 含义 |
| --- | --- |
| `identity` | 阶段一和阶段二文件、目标证据清单、参考库文件与索引版本、提示词、模型和处理预算的身份信息 |
| `needs` | 按需求 ID 索引。ID 由函数 ID、需求顺序及原始内容摘要生成。每条保留阶段二的原始需求 `kind/use/need/evidence`、规约状态、审核原因、未验证依赖、相关调用和冲突调用 ID |
| `blocked_functions` | 无草稿或尚未产出阶段二草稿的函数、调用和原因。有草稿的冲突需求仍保留在 `needs` 中 |
| `items` | 已审核的共享定义、引理和 strategy。条目有类别、标题、正文、参考原文 ID、依赖及由内容生成的 ID。同一条目可被多处使用 |
| `uses` | 按需求 ID 索引，保留处理状态、关联的共享条目、调用点、对象对应、使用条件、剩余义务、引用、搜索范围、审核意见和会话用量。尚待处理的需求只出现在 `needs` 中 |
| `sources` | 按证据 ID 索引的原文和出处，供核对已引用的证据与审核发现 |
| `status`、`summary` | 运行状态与需求、覆盖、共享条目和用量统计。`in_progress` 表示有待处理需求，`partial` 表示已记录待复核项、可重试受阻项或无可用草稿的函数，`completed` 表示导入需求均已审核结案且无受阻函数 |

`uses[need_id].status` 为 `accepted`、`needs_review` 或 `retryable`。审核可以接受有具体说明的缺口。`coverage` 为 `complete`、`partial` 或 `uncovered`。`disposition` 为 `direct_reference`、`adaptation`、`inspiration`、`new_content` 或 `gap`。`applicability` 保留阶段二的冲突或条件，取值为 `blocked_upstream`、`conditional_upstream` 或 `requires_target_validation`。每个用途的 `target_validation` 为 `not_run`。Rocq 和 QCP 的目标验证留给后续阶段。

程序按需求原子保存 JSON。每个运行目录同一时刻只允许一个写进程。修订额度用尽后保留未提交稿和审核意见。模型或交互受阻、可恢复的读取失败会记录原因和可重试状态。追加 `--resume` 处理尚未开始的需求及 `retryable` 记录，跳过已审核结果和待人工复核的稿件。续跑核验输入和处理设置；对于已经接受的需求，还按文件复核生成和审核曾收到的目标材料以及编译配置的 SHA-256。允许调整本次超时、需求选择与处理数。若绑定源码暂时不可用，可在恢复原始文件后续跑；有意修改输入材料时使用新运行目录。

输入较长时，模型可用 `list_context` 和 `read_context` 分页定位、读取调用记录、复用契约、相关函数与目标证据。修订时可沿用已读原文及审核意见所引的原文。审核与修订中的原文转交单独计数，不重复消耗新读额度。

### Python 接口与实现位置

| 实现 | 职责 |
| --- | --- |
| `stage3.pipeline.run` | 生产入口。接受 `stage2_result`、`output`、`model_factory`、可选 `stage1_result`、`reference_manifest`、`top_level_spec`、`background`、`resume`、`need_ids`、`max_needs`、`limits`、`model_identity` 和 `progress`，返回与 `stage3.json` 相同的字典 |
| `stage3.evidence.load_evidence`、`Evidence.for_need` | 核验阶段一身份、导入需求、按调用和来源交付目标证据及读取错误 |
| `stage3.index.build_index`、`ReferenceIndex` | 从清单或内存库记录建立索引，实现查询、读取原文、按实际路径查契约及查关联线索 |
| `stage3.index_formats.parse_c`、`parse_rocq`、`parse_strategies` | 按格式提取条目、结构、来源区间和显式关联 |
| `stage3.exchange.Limits`、`ReadTools`、`exchange` | 处理交互额度、只读操作和每轮实际交付的原文 |
| `stage3.pipeline.run_need`、`stage3.reports.validate_draft`、`validate_review`、`commit_items` | 组织生成、独立审核和修订，校验引用、调用归属及条目依赖，提交共享条目 |
| `stage3.model.Stage3CodexModel`、`stage3.export.write_markdown` | 实现 CLI 使用的 Codex 模型后端及可读报告导出 |

`model_factory(role, need_id)` 返回 `model(messages, timeout=...)`，角色为 `write` 或 `review`，可注入固定响应运行测试。`progress(need_id, status)` 接收需求开始和保存后的状态。执行 `python3 -m unittest discover -s tests -v` 可运行当前阶段三的取证、索引、审核校验和续跑回归。

### 离线验收入口

`python3 -m stage3 --stage2 STAGE2_JSON --reference ROCQ_FILE --fixture REVIEW_JSON --output STAGE3_JSON` 保留单文件、固定查询和固定审核响应的回归入口。`--reference` 与 `--fixture` 必须成对使用，`--output` 指向一个尚不存在的 JSON 文件。该入口生成 `schema_version: 1` 和 `mode: "offline_fixed_review_fixture"` 的独立结果，含阶段二摘要、原需求和调用条件、方向排序、已交付原文、固定审核和逐用途中保留的缺口。冻结输入、数组方向排名与结果判定见 [阶段三离线验收](STAGE3_OFFLINE_ACCEPTANCE.md)。


## 补边要求更新（2026-11-25）

阶段二补边支持索引和源码两条取证路径。运行级索引告警、具体调用点问题、函数调用点枚举未核实分别记录。新增目标与全部目标确认分开保存；写作、审核和恢复读取统一工作图。详细开发与验收以 STAGE2_INCREMENTAL_DESIGN.md 的同日补充和 STAGE2_DEVELOPMENT_PLAN.md 第七节为准；与旧的索引必需及自动关闭缺口描述冲突时，以本次补充为准。

## 写作首轮材料与交稿限时（2026-11-26）

写作 agent 应在首轮收到与本函数有关的源码、宏或条件定义及本次配置下的实际展开片段。无法确定的材料须标明位置和原因。每个函数在本轮首次处理至将有效草稿交给正文审核之间最多使用 15 分钟。到时仍未交稿，须终止该函数本轮处理并报告原因；其他函数可以继续。恢复同一轮时沿用该函数已使用的预算。
