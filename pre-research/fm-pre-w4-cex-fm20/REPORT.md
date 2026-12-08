# #2622 中枢陈述反例核验

## 1. 环境

基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。Apple Silicon 宿主，OrbStack Ubuntu 原生目录放源码与构建。Lean 4.36.0，aarch64 Linux，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。指定金源以 Linux 只读 bind 挂载到临时检出的 `.lake/packages`，挂载选项 `ro,relatime`。直接用 Lean 读取依赖的现成 olean，只编译 Chan 的导入闭包。开工时 macOS 根卷余 62 GiB，外置卷余 21 GiB（98% 已用），Orb 原生卷余 59 GiB。

原稿 SHA-256：陈述 `b8b8fb80c2fb535ad2af07403afd71bd371df094dbd0a1c635dfdd6290ba3b17`，判例 `3ace0a72abcf0439fd8c2e927066218d92d7efa896b284a2abf13a57ee224efc`，均与发稿相符。

## 2. 逐条表


