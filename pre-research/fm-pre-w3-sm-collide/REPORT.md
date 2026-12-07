# #2596 第二、三组：两份封存稿的对撞

基线 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`。乙方揭示镜像 `b93094c1921554685cce704b1c513709d7584590`。封存稿未修改。引文包、甲稿、乙稿按字节核对的 SHA-256 分别为：

```text
cc3f573219b034c28d27f74aba72ef8399053f1498583e815c02f8a2d83332ca  PACK.md
d6d48f225d2a0bf4e12d479a9bfbb01c22c998c7875449fb6c475bd09034a3a6  RhythmF.lean
961c93e817b4d10674fc19f4c5329f12cd2c351589e9d08030bc3d245f039ade  RhythmN.lean
```

引文包提交 `33beaa8cff286eb555e4b0421f9ed602b04b5098`，甲方头 `89db04794a54b70eb5aa702c689c63664f97c7dd`，乙方头 `95c1ce9d68fa92c10d63bcd1d1210a1b16d82934`（7643 字节）。Mac 根卷可用约 10 GiB，不足 12 GiB，Orb 的 /var/tmp 可用约 11 GiB。按任务例外挂载只读金源，Orb 中本任务 packages 的挂载选项为 ro,relatime。工具链为 aarch64 Linux Lean 4.36.0。

## 逐对结论

| 定义 | 结论 | 内核证据（formal_math/Collide.lean 的 Collision 命名空间） |
|---|---|---|

| ConstructionOutcome | 等价 | outLeft 与 outRight，两方向的复合都是恒等。 |
| Rhythm | 等价 | rhLeft 与 rhRight，两方向的复合都是恒等。 |
| constructionOutcome? | 等价 | outcomeEq：所有分解、力度、方向、切点上，甲的结果经 Option.map outF 等于乙的结果。 |
| inConstruction | 等价 | insideEq：对 outcomeEq 的可选结果及其三个构造子分情形，两个 Bool 相等。 |
| rhythmAt? | 等价 | rhythmEq：用主干同切点一买一卖互斥，排除乙比甲多出的无值分支，逐点 Option.map rhF 相等。 |
