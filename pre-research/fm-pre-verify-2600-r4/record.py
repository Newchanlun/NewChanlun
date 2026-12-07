from pathlib import Path
import json, re

p=Path(__file__).resolve().parent
g=(p/"gate1.log").read_text()
s=(p/"serial1.log").read_text()
assert "FM RESULT GREEN 七步全绿" in g and "运行器退出 0" in s
assert [int(x) for x in re.findall(r"^FM STEP (\d+) \S+ GREEN ",g,re.M)]==list(range(1,8))
end=json.loads((p/"收尾.json").read_bytes())
start=json.loads((p/"current.json").read_bytes())
assert end["body"]==start["body"] and start["headRefOid"]==end["headRefOid"]
h=end["headRefOid"]
b="8773b265ef978d80e515e435d837102298d12fb2"
assert h=="e49ce6e2661bc19826a86d0582d3fe601c009b1c"
main=(p/"main-end.txt").read_text().split()[0]
bodymain=(f"仍是绑定基线 `{b}`" if main==b else f"已前进至 `{main}`，本裁定仍绑定 `{b}`")
raw=(p/"new.raw").read_bytes()
assert raw==(p/"old.raw").read_bytes()
fields=raw.decode().split("\0")[:-1]
rows="\n".join(fields[i]+r"\0"+fields[i+1]+r"\0" for i in range(0,len(fields),2))
steps="\n".join(x for x in g.splitlines() if x.startswith(("FM STEP ","FM RESULT ")))
out=f"""**结论：PASS。** 本轮在新基线从第 1 步重跑，七步全绿。新旧两组差分逐字节相同；PR 正文仅在「追平记录」新增第 50 行，该行各项事实均核实。

核验者：第四轮非作者独立核验，`gpt-6.2-astra`，`xhigh`。

| 绑定项 | 实测值 |
|:---|:---|
| head_sha（H） | `{h}` |
| base_sha（B） | `{b}` |
| base_branch | `main` |
| 候选分支 | `proof/fm-w3-foundation-batch1` |
| 重算的 patch-id | `3a3d853a82e213ee043517163842a48082b2e613` |

**合并与差分（第 6 项）。** 下文小写 `h` 为旧头 `09315a3c1862ce5947233cebb954d99804fa5e6f`，`b` 为旧基线 `cf482eae3b411769f6e7de4813453fdbf59e94ec`。以下为本轮命令输出：

```text
$ git rev-list --parents -n 1 "$H"
{h} 09315a3c1862ce5947233cebb954d99804fa5e6f {b}
$ git merge-base "$B" "$H"
{b}
$ git diff "$B" "$H" | git patch-id --stable
3a3d853a82e213ee043517163842a48082b2e613 0000000000000000000000000000000000000000
$ git diff "$b" "$h" | git patch-id --stable
3a3d853a82e213ee043517163842a48082b2e613 0000000000000000000000000000000000000000
$ git rev-parse "$H:formal_math" "$h:formal_math"
31018d4dbed59dc707102024d9937459c507774f
31018d4dbed59dc707102024d9937459c507774f
$ git rev-parse "$B:formal_math" "$b:formal_math"
28b71b6aea5694176c678945873d1f43eb78ec29
28b71b6aea5694176c678945873d1f43eb78ec29
```

`git diff --raw -z --no-renames --no-abbrev` 分别取 `B H` 和 `b h`，各输出 {len(raw)} 字节。`cmp old.raw new.raw` 无输出，退出 0。两份共同输出如下，以 `\\0` 显示 NUL，每条记录另起一行。五条均为新增，无已有文件变动。

```text
{rows}
```

**主干追平与正文（第 5 项）。** `git diff --name-only "$b" "$B"` 的全部输出：

```text
.github/scripts/s-native-delta-weights.tsv
.github/scripts/s-session-test-weights.tsv
.github/workflows/ci.yml
rust/src/bin/s_session_v2/content_store.rs
rust/src/bin/s_session_v3/history.rs
rust/src/s_content.rs
```

与第三轮发评前快照比较，删去本轮正文第 50 行，剩余 UTF-8 字节完全相同。新增行的父提交顺序、树对象和两次补丁标识均见上方实测；6 个文件确为两个目录各 3 个。基线的 `precheck.py` 对新绑定输出 `PRECHECK GREEN OK {h} role=proof`。基线[合入流程第 19 行](https://github.com/Newchanlun/NewChanlun/blob/{b}/.agents/playbooks/shipping.md#L19)把整个 `.github/` 列为豁免排除路径。此次 `ci.yml` 差分只改 Rust 作业 `s-fields-native-1488-lib` 的调度条件及注释；六条路径均未改 `formal_math/`、`scripts/fm_env.sh` 或 `.github/workflows/formal-math*.yml`。因此需要独立重验，但闸门输入和已有数学核对的对象没有改变。

**七步闸门（第 1 项，本轮实跑）。** Apple Silicon Mac，Orb Ubuntu 25.10 aarch64，Lean 4.36.0，Python 3.13.7。独立完整对象克隆，检出绑定基线；受信 `run.py` 的 Git blob 为 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`。依赖使用外置 APFS 的独占副本，工作目录为 3 GiB tmpfs，运行组内存硬限 10 GiB。等另一闸门退出后，以干净环境和 `python3 -I` 从第 1 步串行运行，一次退出 0。

```text
{steps}
```

**沿用的证据（第 2、3、4、7 项及正文未改部分）。** 候选两端的 `formal_math` 树相同，两次基线的树也相同。以下引用[第二轮实贴记录](https://github.com/Newchanlun/NewChanlun/pull/2600#issuecomment-7485761636)及[第三轮实贴记录](https://github.com/Newchanlun/NewChanlun/pull/2600#issuecomment-7485895900)：

* 133 条公开定理、16 个公开辅助定义的完整类型与冻结原稿核同；16 个定义体也核同，无额外公开声明。五个文件无指定禁用构造。5 条定理无公理依赖，其余 128 条的公理并集为 `propext`、`Classical.choice`、`Quot.sound`。
* 五个文件的模块文档及文档串未发现与签名或定义体不符的句子。第二轮唯一阻断是正文把 `rank` 写作 `private def`；第三轮核实已改为 `private abbrev`。正文其余旧句沿用原核对，其中 SafeCode 当时的操作与限制仍是主控自述。
* 对照基线 127 个模块、2081 个公开定理，未发现同一陈述的证明漏引主干定理。

**观察。** 发评前复读，PR 头和正文与开工快照相同。远端 `main` {bodymain}。`ci-ok` 与 `DevSkim` 留给主控在合入时核对。
"""
(p/"COMMENT.md").write_text(out)

