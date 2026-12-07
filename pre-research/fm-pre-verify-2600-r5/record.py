from pathlib import Path
import json,re,sys
d=Path(__file__).resolve().parent
def read(n):return (d/n).read_text()
n=int(sys.argv[1])
gate=read(f"gate{n}.log")
steps=re.findall(r"^FM STEP (\d+) (\w+) GREEN ([\d.]+)s (.+)$",gate,re.M)
assert [int(k[0]) for k in steps]==list(range(1,8)) and "FM RESULT GREEN" in gate
assert "运行器退出 0" in read(f"serial{n}.log")
assert "133 项公理核对" in read("lean-summary.log")
assert "5 项无公理" in read("lean-summary.log")
assert "Build completed successfully (1755 jobs)." in read("targets.log")
end=json.loads(read("before-post.json"))
start=json.loads(read("current.json"))
assert end["headRefOid"]==start["headRefOid"] and end["body"]==start["body"] and end["baseRefName"]=="main"
rows=read("audit.log").splitlines()
def line(pre):return next(l for l in rows if l.startswith(pre))
def out(l):print(l)
out("**结论：PASS。** 绑定头的七步闸门串行通过；149 项公开声明与冻结原稿核同。两次追平均未改动本 PR 的五个文件。")
out("")
out("核验者：第五轮非作者独立进程，`gpt-6.2-astra`，`xhigh`。")
out("")
out("* `head_sha` / `verified_head`：`c27f31d66244c15e1d5b1242970afff839edd47f`，分支 `proof/fm-w3-foundation-batch1`")
out("* `base_sha` / `verified_base`：`a4984f9c1204ea7bc6bc12c4c78be0175323e3f0`，`base_branch`：`main`")
out("* 重算的 `patch_id`：`3a3d853a82e213ee043517163842a48082b2e613`")
out("")
out("**第 1 项：七步闸门。** Apple M3 Ultra，Orb Ubuntu 25.10 aarch64，Lean 4.36.0。独立克隆 `--is-shallow-repository=false`，无对象替代库；从绑定基线检出并运行该基线的 `run.py`（`python3 -I`）。依赖取自外置 APFS 独占写时复制副本，工作目录为 3 GiB tmpfs，cgroup 内存上限 10 GiB。等待其他运行器退出后从第 1 步开始。")
out("")
out("| 步骤 | 结果与耗时 | 本轮输出 |\n|---|---|---|")
details=["`role=proof`","840 个受信文件，132 个内容模块，9 个依赖，1519 棵 Git 树","基线审计器构建成功","132 个文件头","35 组，5441 条命令，122 个派生目标类节点；闭包 3428 个模块，1764 个外部模块通过只读缓存核验","132 个模块均有产物；`Build completed successfully (3812 jobs).`","132 个模块，3564 条锁行"]
expected=[["role=proof"],["840","132","9","1519"],["binary="],["132"],["35","5441","122","3428","1764"],["132"],["132","3564"]]
for (i,key,t,s),dt,req in zip(steps,details,expected):
    assert all(x in s for x in req),s
    out(f"| {i} `{key}` | GREEN，{t} 秒 | {dt} |")
assert "Build completed successfully (3812 jobs)." in read(f"gate{n}.stderr.log")
out("\n最终输出 `FM RESULT GREEN 七步全绿`，退出码 0。")
out("\n第一次运行在第 5 步发现另一任务启动闸门，按串行要求仅停止本轮运行器。故障行：`FM FAULT shape SIGNAL - 运行脚本收到信号 15，中止`。上表只取对方退出后从第 1 步重跑的结果，不拼接第一次的步骤。")
out("")
out("**第 2、3 项：类型、定义体、公理和禁用构造。** 从冻结提交 `907fe04797fb00ff48ff659ed9ff2a50e3008b4b` 重新提取五份原稿，只给命名空间加隔离前缀。用[第二轮比对程序](https://github.com/Newchanlun/NewChanlun/blob/d681176ca940b7e95dc28deec176ff1f600b6c6b/pre-research/fm-pre-verify-2600-r2/OriginalCompare.lean)对照本轮构建产物：逐名核对宇宙参数个数，重命名宇宙参数后用 Lean `isDefEq` 比较完整类型。133 条定理及 16 个辅助定义的类型全部核同，16 个定义体也全部核同，清单外公开声明为 0。对 133 条定理逐条执行 `#print axioms`：5 条不依赖公理，其余 128 条只用到 `propext`、`Classical.choice`、`Quot.sound`。五个候选源文件中 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`extern`、`set_option`、`#eval` 均为零命中。")
out("")
out("**第 6 项：父提交、合并树与原始差分。** 以下依次记第三轮、第一次追平、第二次追平的基线和头为 `B0/H0`、`B1/H1`、`B2/H2`。B0 为 `cf482eae3b411769f6e7de4813453fdbf59e94ec`。每行依次是 `git rev-list --parents -1` 输出的合并提交、第一父、第二父：")
out("\n```text")
for s in rows:
    if s.startswith("git rev-list --parents -1 "): out(s.removeprefix("git rev-list --parents -1 "))
out("```")
out("\n`git merge-base B2 H2` 输出绑定基线。`git merge-tree --write-tree 第一父 第二父` 两次均退出 0，分别得到 `353874820bfe6a5ae5f6f963510be45f5006dc1c`、`54cf9ef0477d811ca38802d2c6a1c4ac765ae340`，逐个等于实际合并提交的整树。")
out("\n对三组基线和头分别执行 `git diff --raw -z --no-renames --no-abbrev B H`，三份输出各 720 字节；`cmp 旧 第一次`、`cmp 旧 第二次` 都无输出，均退出 0。共有的五条记录如下：旧模式均为 `000000`，旧对象均为 40 个零，新模式均为 `100644`，状态均为 `A`。")
out("\n```text")
raw=(d/"delta2.raw").read_bytes().split(b"\0")[:-1]
for meta,path in zip(raw[::2],raw[1::2]):out(meta.decode().split()[3]+"  "+path.decode())
out("```")
out("\n三组 `git diff B H | git patch-id --stable` 的完整输出均为：\n\n```text\n3a3d853a82e213ee043517163842a48082b2e613 0000000000000000000000000000000000000000\n```")
out("")
out("**第 5 项：追平记录逐条核对。** 与[第三轮发评前正文快照](https://github.com/Newchanlun/NewChanlun/blob/d05c48c1691b07515523baf2aedfae1e47b0fada/pre-research/fm-pre-verify-2600-r3/before-post.json)相比，仅插入第 50、51 行。删去这两行，整篇正文的 UTF-8 字节与快照相同。")
out("\n第一次追平，`git diff --name-only B0 B1` 输出六条：")
out("\n```text")
j=next(i for i,l in enumerate(rows) if l.startswith("git diff --name-only"))
out("\n".join(rows[j+1:j+7]));out("```")
out("\n第二次追平，`git diff --name-only B1 B2` 输出三条：")
out("\n```text");out("\n".join(rows[j+8:j+11]));out("```")
out("\n上述九条也是 `git diff --name-only B0 B2` 的全部路径。两条正文的父提交顺序、文件数、路径和稳定补丁标识均与实测相符。`git rev-parse H:formal_math` 在 H0、H1 上均为 `31018d4dbed59dc707102024d9937459c507774f`，在 H2 上为 `08198de01555ab55c0d752f1de53976de5fb4a65`；五个新增 blob 未变。基线 `.agents/playbooks/shipping.md:19` 分别排除了第一次涉及的 `.github/` 和第二次涉及的 `formal_math/`。")
out("\nOrb 对两次追平分别运行基线的 `precheck.py <repo> B H proof/fm-w3-foundation-batch1`，均退出 0：\n\n```text\nPRECHECK GREEN OK e49ce6e2661bc19826a86d0582d3fe601c009b1c role=proof\nPRECHECK GREEN OK c27f31d66244c15e1d5b1242970afff839edd47f role=proof\n```")
out("\n第二条正文所列命令，在 H2 的导出源码上用 Orb 断网沙箱和只读依赖复现。先用 `--no-build` 确认目标均已就绪，再运行：\n\n```text\nlake build --wfail Chan.Proofs.OrderIntervals Chan.Proofs.HistoryBasics Chan.Proofs.SymmetryBasics Chan.Proofs.CutChainBasics ChanTest.OrderIntervalsWitnesses\nBuild completed successfully (1755 jobs).\n```\n\n退出码 0。SafeCode 本机那次执行为主控自述；这里记录的是 Orb 复现。未改的正文沿用[第三轮 PASS](https://github.com/Newchanlun/NewChanlun/pull/2600#issuecomment-7485895900)，其中第二轮指出的 `private abbrev rank` 已订正。")
out("\n**第 4、7 项：文档与同题。** 两次追平没有改动五个文件的 blob。主干唯一的 Lean 差异是 `Segment.lean` 中 `parseSegments` 文档串删去“请问老大,上图分几段,怎样分?==”。从旧文件删去这段后，与新文件逐字节相等；没有新增或改写公开定理。五个文件均不直接或经仓内模块间接导入 `Chan.Defs.Base.Segment`。沿用[第二轮核验](https://github.com/Newchanlun/NewChanlun/pull/2600#issuecomment-7485761636)中的两项结果：五个文件的文档与对应声明相符；对基线 127 个模块、2081 个公开定理的同题核对未发现漏引。")
out("\n**受信输入与观察。** 两次追平合计对 `formal_math/verification/`、`formal_math/lakefile.toml`、`formal_math/lake-manifest.json`、`formal_math/lean-toolchain`、`formal_math/ChanTest/Probe.lean`、`scripts/fm_env.sh`、`.github/workflows/formal-math*.yml` 的路径差分为空。`formal_math/statement-lock.json` 在 B0、B2、H2 的 blob 同为 `95bfabf4686d0c46b8262f212c5f289159602741`。")
main, ref=read("main-end.txt").split()
assert ref=="refs/heads/main"
state="与绑定基线相同" if main=="a4984f9c1204ea7bc6bc12c4c78be0175323e3f0" else "已从绑定基线前进；本结论仍绑定 B2"
out(f"\n发评前回读 PR 头和正文与开工快照相同；当时远端 `main` 为 `{main}`，{state}。必需 CI 由主控合入时核对。")
out("\n[本轮完整命令输出与原始闸门日志](https://github.com/Newchanlun/NewChanlun/tree/wip/fm-pre-research-mirror/pre-research/fm-pre-verify-2600-r5)")

