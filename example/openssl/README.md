# OpenSSL 隔离实验环境

用于无模块版工具的 OpenSSL 首轮实验。当前完成输入准备及构建验收；函数范围由后续实验指定。

| 路径 | 内容 |
| --- | --- |
| `target/` | 从 OpenSSL Git 提交 `5f61ae81549a6872869469bcb2784cdc08be9271` 导出的 4.1.0-dev 源码，以及本次配置生成的 143 个 C、头文件和 include 片段 |
| [编译数据库](inputs/compile_commands.json) | 实际构建两份静态库时捕获的 1,109 条 C 命令，各自的工作目录绑定本机隔离目标。目录迁移后须调整工作目录并重新校验 |
| [构建验收记录](inputs/environment.json) | 配置、Clang 版本、生成文件清单、编译数据库与静态库摘要 |
| [参考库清单](inputs/reference-libraries.json) | 来自历史冻结快照的普通参考库 MiniGMP 与 SM2，分别 19 和 671 个 C、头文件、Rocq 或 strategy 文件。逐文件摘要见 [参考材料校验表](inputs/reference-sha256.json) |
| `../../runs/openssl-environment-20261119/` | 配置及构建日志、原始编译记录、静态库和链接冒烟测试；中间产物位于实验输入之外 |

## 构建与检查

采用 Linux x86-64、Clang 18.1.3 和 OpenSSL 配置 `linux-x86_64 no-asm no-shared no-tests no-module`，执行 `make build_generated` 后构建 `libcrypto.a` 和 `libssl.a`。本轮选择 C 实现，数据库覆盖这两个目标的 C 编译单元，其中 `crypto/bn/` 有 33 个。编译器使用系统工具链的标准头文件，项目传入的所有 `-I` 目录均位于 OpenSSL 目标树内。

按阶段一的输入读取及源码快照机制复制到临时目录，在该目录中对 1,109 个 C 编译单元逐个重放语法检查，全部通过。使用隔离头文件和两份静态库链接并执行小程序，验证 BIGNUM 从 41 加到 42 及 TLS 方法入口可用。未运行 OpenSSL 上游测试套件。

## 后续实验边界

阶段一输入为本目录的 `target/` 和编译数据库。MiniGMP、SM2 的材料用于参考，不作为 OpenSSL 的已证明调用边界。实验输入中未加入历史生成的 OpenSSL 规约和参考答案。阶段二正式运行前需确定首批评价的函数或入口范围；先生成小范围规约并人工核对，再决定是否扩大范围。
