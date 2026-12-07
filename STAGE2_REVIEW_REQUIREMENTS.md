# 阶段二审核与恢复需求

本轮在开发副本实施。按[修复记录](STAGE2_BUGFIX_20261203.md)第 01 至 07 项验收。

## 角色交换

正向审核交稿使用 `{"tool":"finish","report":{"results":{"函数ID":{"tag":"initial","status":"approved"}}}}`。各项回传派发的 tag。conditional、blocked 和 revise 提供 reason；涉及作者时用 feedback 列出 kind、target_function_id、call_ids，问题与反例统一写在 reason 中。正向审核与写作共用固定材料以及当前稿引用的源码行段，正向审核不补读。写作 batch 返回各子动作的结果，失败项说明请求及原因。

## 保存与重试

同一任务的每个函数分别接收、落盘和累计交稿格式错误。三次后仅暂停该函数；写作补读失败不计入。反馈与结果同次提交。恢复时继续未完成任务。模型服务失败、交稿格式未通过和超时可分别统计。

## 反向审核与实验入口

按调用关系自下而上核对供需和直接下层已验证的 spec。模型只接收这两类语义材料。保留尚未落实的其他条件。本轮实验从既有冻结调用图开始，使用新目录重新写作。旧实验和检查点可读。

## 对外入口与数据归属

| 使用方 | 接口 | 传递的数据 |
| --- | --- | --- |
| 命令行 | `python3 -m stage2 --stage1 STAGE1_JSON --output NEW_DIR --from-frozen OLD_STAGE2_JSON` | 同时传入本轮顶层规约、背景和复用接口配置。读取旧检查点的补边记录，重新构建并核对冻结图摘要，按旧实验已纳入的函数集合从首稿开始。 |
| Python 调用方 | `stage2.pipeline.run(..., from_frozen=path)` | 与命令行相同。正常中断恢复另用 `resume=True` 和该轮输出目录，两种启动方式互斥。 |
| 模型适配器 | `model_factory(role, function_id)` 返回 `model(messages, timeout=...)` | messages 为角色与消息内容的列表，模型返回一个 JSON 动作的文本。多函数批次按输入中的真实函数 ID 交回结果。 |
| 写作与后续交付 | `spec`、`supplies` | 正文包含 signature、pre_condition、post_condition。供需按 call_ids 合并，condition 表示适用条件，available 表示调用前可提供的条件，needed 表示返回后需要的保证。 |
| 阶段三或结果查看工具 | `stage2.result.read_stage2(path)` | 从阶段二检查点读取正文、供需与审核状态。阶段三入口在反向审核结束后接收本轮材料。 |

审核任务 tag 使用 initial、own_spec、callee_question 或 upstream_change。它们分别指首稿、自身规约修订、下层质疑和上层供需变化。反馈类型 own_spec 指向被审函数；upstream 指向写出受质疑供需的调用方，并给出相关 call_ids。输入 tag 不随反馈目标改变。

## 验收用例

1. 复用实际 OpenSSL 冻结图，核对摘要和全部 70 个函数 ID。首次派发写作，新检查点中的写作预算、反馈和审核从本轮开始计。
2. 重放 `ossl_sa_get` 通过结果以及原三函数混合交稿。检查每个函数的结论、退回字段、重试次数和中断后的派发对象。
3. 写作批量读取有效、无效、有效三个行段。审核首轮收到所用片段，审核端源码读取次数为零。
4. A → B → C 从下往上兑现保障。缩弱 C 的规约后保留 B 的待定项；有独立环境前提或缺少依据的循环继续待定。

## 接口细节与恢复

- 写作端的 `batch(actions)` 按请求顺序返回数组。每项保留原 `request`，成功项带 `result`，失败项带 `error` 和 `kind: "material_read"`。源码引用按 `{path,start,end,sha256}` 保存，行号从 1 开始，包含起止行。每个函数保留自己的首轮材料；同一次写作会话补读的公共片段可供该批作者共用。补查编译信息的实际回复也随稿交付。
- 角色交换的 `execute_batch(..., on_partial=..., submission_errors=...)` 在一轮提交校验后立即回传按函数 ID 分组的 `values` 和 `format_errors`。调度器把结果、反馈及错误次数一起写入检查点。错误次数绑定具体任务 ID。运行中断后继续计算原任务的次数；若某函数已因第三次错误暂停，显式恢复为它开启新的纠错机会。
- 模型的角色名为 `edge`、`write`、`review`、`reverse`。反向角色的输入为 `{"pairs":[{"supply":{"condition":"…","available":"…","needed":"…"},"verified_spec":{"signature":"…","pre_condition":"…","post_condition":"…"}}]}`。复用接口的已验证文字放在 `verified_spec.contract`。返回动作示例为 `{"tool":"finish","report":{"status":"approved"}}`。无法覆盖时交 conditional 和 reason。
- 当前实现用 reason 的开头“仅待下层兑现：”记录正向审核已判明的来源，避免新增输出字段或再询问模型一次。只有所有待证假设都来自直接下层时才使用。对来源未明确或还含环境假设的理由，即使下层供需匹配，当前版本也保留 conditional。缺少标记不会导致退稿。
- 检查点保留 `records[id].spec`、按版本引用的供需、`current_review_id`、已接收的任务及反馈待办；反向审核按实际材料绑定结果。诊断位于 `run.runtime_events` 和 `run.runtime_counts`。模型请求失败用 `model_request_failure`，逐函数格式错误用 `submission_format`，运行超时用 `timeout`，首次写作预算耗尽单列 `first_draft_budget`。

## 本次开发验收

开发副本启用固定阶段一后端后，全仓 84 项自动化测试通过。用上轮冻结检查点实际启动到首批派发前，核对 70 个函数 ID 和图摘要一致，新稿数为零。离线回放 safe_mul_int 所在批次的历史写作动作，三份首稿均被接收；定向审核首轮收到了 safe_math.h 的四段源码，固定回复一次通过，补读零次。把历史审核结果转换为本轮格式后，ossl_sa_get 一次接收，三函数混合交稿先保存两份，再只补交第三份。这些回放使用固定回复；70 个函数的在线模型质量与耗时仍待实测。