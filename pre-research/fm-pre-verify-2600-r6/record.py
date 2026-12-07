from pathlib import Path
import re, json, sys
d=Path(__file__).resolve().parent
n=int(sys.argv[1])
a=json.loads((d/'current.json').read_text())
z=json.loads((d/'before-post.json').read_text())
assert all(a[k]==z[k] for k in ['headRefOid','headRefName','baseRefName','body'])
h=z['headRefOid'];b='cbad303db76b8496c8764e51ff1494ce2008c9f9';main=z['baseRefOid']
note=('发评前，PR 头和正文未变，远端 `main` 仍为本轮基线。' if main==b else f'发评前，PR 头和正文未变，远端 `main` 已前进至 `{main}`。本结论绑定上述基线。')
log=(d/f'gate{n}.log').read_text()
steps=re.findall(r'^FM STEP (\d+) (\w+) GREEN ([\d.]+)s',log,re.M)
assert [v[0] for v in steps]==list('1234567') and 'FM RESULT GREEN 七步全绿' in log
assert '运行器退出 0' in (d/f'serial{n}.log').read_text()
st='；'.join(f'{i} `{name}` GREEN（{t} 秒）' for i,name,t in steps)
note2=''
for i in range(1,n):
    lines=(d/f'gate{i}.log').read_text().splitlines()
    err='；'.join(x for x in lines if x.startswith('FM FAULT'))
    assert err
    note2+=f'第 {i} 次中止：`{err}`。'
if note2: note2+='本次从第 1 步完整重跑。'
report=f'''**结论：PASS。** 第六轮非作者独立核验：`gpt-6.2-astra`，`xhigh`。

* `head_sha` / `verified_head`：`{h}`
* `base_sha` / `verified_base`：`{b}`，`base_branch`：`main`
* 重算 `patch-id`：`3a3d853a82e213ee043517163842a48082b2e613`

**合并与差分。** `git rev-list --parents -n 1` 输出：
```text
{h} c27f31d66244c15e1d5b1242970afff839edd47f {b}
```
`git merge-tree --write-tree` 的结果与实际合并树均为 `3812dec706ae04f033685c981c977ee9f8a7e221`。第五轮与本轮的 `git diff --raw -z --no-renames --no-abbrev` 各 720 字节，`cmp` 无输出，退出 0。两轮头的 `git rev-parse <头>:formal_math` 均为 `08198de01555ab55c0d752f1de53976de5fb4a65`。本轮稳定补丁标识和完整路径差分如下：
```text
3a3d853a82e213ee043517163842a48082b2e613 0000000000000000000000000000000000000000
A  formal_math/Chan/Proofs/CutChainBasics.lean
A  formal_math/Chan/Proofs/HistoryBasics.lean
A  formal_math/Chan/Proofs/OrderIntervals.lean
A  formal_math/Chan/Proofs/SymmetryBasics.lean
A  formal_math/ChanTest/OrderIntervalsWitnesses.lean
```

**追平引入的改动。** 两轮基线之间，`git diff --name-only` 仅输出 `.github/workflows/ci.yml`。差分调整了 `s-fields-native-1488-lib`、`sandcastle-ts`、`deepagents-pilot` 的调度；后两者仍跳过 `formal_math_only`，DevSkim 只出现在并发说明的注释中。没有改动七步闸门、预检、DevSkim 检查或 `ci-ok` 的相关汇总条件。

**七步闸门。** 在绑定基线的独立检出运行 `run.py`，使用外置 APFS 独占依赖副本和 3 GiB 内存盘，串行执行。{note2}
{st}。输出 `FM RESULT GREEN 七步全绿`，退出 0。

**PR 正文。** 与[第五轮发评前快照](https://github.com/Newchanlun/NewChanlun/blob/b61a7548338abdab242d18a1da98e904f67a895a/pre-research/fm-pre-verify-2600-r5/before-post.json)相比，差分操作仅 `('insert', 51, 51, 51, 52)`：删去「追平记录」新增的第 52 行，其余正文字节完全相同。新增条目的父提交及顺序、主干唯一路径、子树和补丁标识均与上述输出一致；基线预检逐字输出 `PRECHECK GREEN OK {h} role=proof`。基线 shipping.md 第 19 行排除 `.github/`，该次追平不适用机械重绑定豁免。

**沿用的四项结论。** 两轮头的 `formal_math` 子树相同，主干未改 Lean 文件，直接引用[第五轮 PASS](https://github.com/Newchanlun/NewChanlun/pull/2600#issuecomment-7486916494)：133 条定理和 16 个辅助定义的类型、16 个定义体均与冻结原稿相符，清单外公开声明为 0；禁用构造为 0，公理未超出 `propext`、`Classical.choice`、`Quot.sound`；五个文件的文档与声明相符；未见与主干同题而未直接引用的定理。

**观察。** {note}必需 CI 由主控在合入时核对。'''
(d/'COMMENT.md').write_text(report+'\n')
