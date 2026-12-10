# 同一完成盘整块，两份合法枢账在同一切点给出相反三卖

固定十段价格输入、规则、观察深度和切点表后，甲账的参照枢下沿是 12，乙账是 8。同一笔 6→9 的回抽低于 12，却重入 [8,14]。两侧被读取的枢都是各自完成块里的唯一枢。[结果与适用范围](结果.md) · [Lean 源码](SignalCompleted.lean) · [内核回执](kernel.log)。

## 在另一台机器复核

用 Lean **4.36.0** 与 [NewChanlun 固定基线 b50acc475b](https://github.com/Newchanlun/NewChanlun/tree/b50acc475bac767ce65cad3d2acb0ec99fd1146d)。核文件直接导入 [ChanTest.SignalWitnesses](https://github.com/Newchanlun/NewChanlun/blob/b50acc475bac767ce65cad3d2acb0ec99fd1146d/formal_math/ChanTest/SignalWitnesses.lean)，因此要准备该测试模块，不能只有 `Chan` 核心库的编译产物。将本专题下载到一个目录，在该目录执行：

```sh
git clone --no-checkout https://github.com/Newchanlun/NewChanlun.git NewChanlun-replay
git -C NewChanlun-replay checkout --detach b50acc475bac767ce65cad3d2acb0ec99fd1146d
(cd NewChanlun-replay/formal_math && lake exe cache get && lake build +ChanTest.SignalWitnesses)
SIGNAL_MATH_LAKE="$PWD/NewChanlun-replay/formal_math/.lake" \
  LEAN_BIN="$(cd NewChanlun-replay/formal_math && elan which lean)" \
  bash check.sh SignalCompleted.lean
```

若已有该基线的构建产物，只需最后一条命令，把 `SIGNAL_MATH_LAKE` 指向其 `formal_math/.lake` 的绝对路径。作者的[原脚本](check.sh)只调用 Lean；显式指定缓存后，不依赖原机的 Orb 目录。[编译器版本](version.log)与原输出随包保留。
