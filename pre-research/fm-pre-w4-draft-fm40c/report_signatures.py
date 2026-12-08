import hashlib
import re
import sys
from pathlib import Path

d = Path(sys.argv[1])
p = d / 'REPORT.md'
s = p.read_text().replace(
    '`ChanTest/StructImpulseWitnesses.lean`）改变起算方式',
    '`ChanTest/StructImpulseWitnesses.lean:100`）改变起算方式'
).replace(
    '以及 `ChanTest/ProxyKernelWitnesses.lean` 的代理判例。',
    '以及 `ChanTest.ProxyKernelWitnesses.red_sum_vs_signed_sum_opposite`、'
    '`variations_on_pathX`、`small_macd_hist_is_scaled_dea_step`（同命名空间，'
    '`ChanTest/ProxyKernelWitnesses.lean:20,29,40`）的代理判例。'
).replace(
    '运行前后在 `disk.log` 与 `build.log` 记录实际空间。',
    '起始 `df -h` 见 `disk.log`：Mac 根卷可用 61 GiB、AgentStorage 可用 28 GiB、Orb 原生卷可用 58 GiB；'
    '复制独占副本后 Orb 可用 39 GiB。'
).replace(
    '两文件从完成的基线上用 Lean 4.36.0 类型检查；',
    '两文件在固定基线上用 Lean 4.36.0 类型检查退出 0；18 条待证声明只有预期的占位证明告警。'
    '见证文件含 35 条见证与 1 条严格保序辅助定理，36 条均经公理依赖检查且不依赖 `sorryAx`。'
).replace(
    '结果见配套日志。',
    '结果见 `probe.log`、`build_local.log`、`build_extra.log`、`check.log` 和 `axioms.log`。'
)
sources = d.joinpath('Fm40cStmts.lean').read_text()
meta = {
'price_shift_nonrest': ('1a','恒等势非静止的四格没有反例。原价 [2,5] 平移至 [3,6]，内起与前驱两示例仍读三。'),
'price_posAffine_nonrest': ('1b','恒等势非静止的四格没有反例。原价 [2,5] 比例二平移一，读数三变六；首窗缺前驱仍无值。'),
'price_mirror': ('1c','恒等势六格均无反例；穷举同时将历史反号与方向翻转。'),
'scheduledSpeed_shift': ('1a','单位历时六格均无反例。非单位历时六读数平移前后均为 [4,1,3,4,4,4]。'),
'scheduledSpeed_posAffine': ('1b','单位历时六格均无反例。非单位历时原六读数比例二平移一后为 [8,2,6,8,8,8]。'),
'scheduledSpeed_mirror': ('1c','单位历时六格均无反例。非单位历时镜像反向后仍为 [4,1,3,4,4,4]。'),
'forceWeaker_strict_implies_nonStrict': ('2','读数 (3,2) 两档均真；(2,2) 只有非严格档真。'),
'makesNewExtreme_strictMono': ('4b','保序换价前后，后窗高分别为 11/2 与 8，均大于前窗高 2。'),
'progresses_strictMono': ('4b','同一后窗端价由 (4,11/2) 换为 (5,8)，均向上推进。'),
'bounds_strictMono': ('4b','原窗界 [4,11/2] 换成 [5,8]，恰为两极值分别取像。'),
'touches_mapEmb': ('4b','核 [0,2] 上界 2 触及、3 不触及，核与探测价换价后同样。'),
'trendSide_mapEmb': ('4b','两枢外缘 [0,2] 与 [4,6] 向上严格分离，换价为 [0,2] 与 [5,9] 也严格分离。'),
'matchesWindow_mapEmb': ('4b','同跨度的同核锚匹配、异核锚失败，换价后这两种结果分别保持。'),
'dip_readings_all': ('6a','七个正回吐量实算符合参数式；合并窗是 (2,2)。闭前提见百分之一与一两个内核实例。'),
'dip_positiveVariation_gap': ('6a','最小测试量千分之一仍有差 2001/500；七组实算符合 4 加两倍回吐量。'),
'dip_jump_in_every_neighborhood': ('6a','半径十分之一、回吐百分之一时，两差为 99/100 与 201/50，满足两道严格门。'),
'impulseIn_posVar_linear_on_common_branch': ('6b','两个权重一、结构和端价同配比。窗内增量三、五同支，合成八；异号样本为 0、2、1。'),
'impulsePre_posVar_linear_on_common_branch': ('6c','两个权重一且前驱同配比、相邻。增量 [−3,3] 与 [−6,5] 同支，读数 3、5、8；漏首跳样本为 2、5、6。')
}
if '\n## 新声明签名\n' in s:
    s = s.split('\n## 新声明签名\n')[0].rstrip() + '\n'
s += '\n## 新声明签名\n\n命名空间：`Chan.Proofs.ForceSpecBasics`。以下为原样签名，未附占位证明。\n'
for m in re.finditer(r'(?ms)^theorem (\w+)(.*?)(?= := by sorry)', sources):
    name = m.group(1)
    item, res = meta.pop(name)
    s += f'\n**第 {item} 项：`{name}`。** {res}\n\n```lean\n{m.group(0)}\n```\n'
assert not meta

s += '\n## 文件摘要\n\n'
for name in ('Fm40cStmts.lean','Fm40cWitnesses.lean'):
    h=hashlib.sha256(d.joinpath(name).read_bytes()).hexdigest()
    s += f'* `{name}` SHA-256：`{h}`\n'
p.write_text(s)
