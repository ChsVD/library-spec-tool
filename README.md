# 整库规约工具 v2

本分支提供三个阶段：构建库内函数调用图、生成逐函数自然语言规约、检索参考并生成公共定义、引理和 strategy。各阶段通过 JSON 交接；阶段三将独立审核结论、内容覆盖和目标端验证状态分开记录。

- [运行环境、CLI 与程序接口](PROGRAM_REQUIREMENTS.md)
- [v2 最终版的分量写作与审核](STAGE2_COMPONENT_DESIGN.md)
- [阶段二开发计划与回归验收](STAGE2_SIMPLIFIED_DEVELOPMENT_PLAN.md)
- [阶段三开发方案](STAGE3_DEVELOPMENT_PLAN.md)
- [阶段三生产验收结果](runs/stage3-acceptance-20261119/ACCEPTANCE.md)
- [Minimal Simplex 隔离样例](example/minimal-simplex)

在 Linux 或 WSL 的仓库根目录运行 `python3 -m stage1 --help`、`python3 -m stage2 --help` 或 `python3 -m stage3 --help` 查看参数。阶段一真实构图的依赖安装见 `scripts/setup_graph.sh`。

阶段一完成后，可以从工具入口直接生成和审核规约。例如，在仓库根目录运行：

```bash
python3 -m stage2 --stage1 runs/graph/stage1.json --output runs/specs \
  --top-level-spec docs/top-level.md --model gpt-6.2-sol --reasoning-effort high
```

将路径换成本次运行的阶段一文件、输出目录和顶层规约。可重复使用 `--background` 提供库的 README 或领域知识。首次运行创建输出目录；中断后以相同输入和模型配置追加 `--resume`。用 `--stop-after-functions 20` 可以限定本轮接纳 20 个函数。阶段三从 `runs/specs/stage2.json` 读取规约、上下层供需、函数审核结论、开放义务和已登记的顶层要求。

v2 最终版从补边已结束的阶段二检查点启动分量写作与审核。相互递归的函数共同交稿，阶段三读取新输出目录中的 `stage2.json`。

```bash
python3 -m stage2_component --stage1 runs/graph/stage1.json \
  --from-frozen runs/specs/stage2.json --output runs/component-specs \
  --top-level-spec docs/top-level.md --model gpt-6.1-sol --reasoning-effort high
```

随分支发布的历史运行记录保留原始路径和摘要。涉及冻结输入的集成测试按原实验目录 `/home/maxu/Projects/library-spec-tool-v2` 解析材料。新的分析运行会记录实际使用的路径。

阶段二补边使用 tree-sitter 标注 C 源码中的调用位置。可直接使用运行阶段一的图分析 Python 环境，或将环境变量 `LST_DEPS_ROOT` 指向含有 `.venv-graph/bin/python` 的工具目录。默认在本仓库查找。解析器不可用时，补边首包会说明原因，源码和已有索引仍可查询。补边任务的每轮动作、耗时和交付情况可在检查点的 `run.events` 任务记录下查看。
