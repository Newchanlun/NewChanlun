**第八轮独立重绑定：〔结论〕。** 核验者：非作者独立工位，`gpt-6.2-astra`，`xhigh`。分支 `decl/fm-w3-rhythm`，角色 `decl`。

```text
head_sha    8bfeeb08a0b96067c04dc83c29af15e3fc4bd181
base_sha    0ed6ceb76e670fbc8f548e1d94d50735ed84adad
base_branch main
patch-id    bc53f3bb41605149674d9f6c954654bf0177e38d
```

**1. 合并没有手工改树。** `git rev-list --parents -n 1 "$head_sha"` 输出：
```text
8bfeeb08a0b96067c04dc83c29af15e3fc4bd181 9203149f2236523ec18aaff94199eacefb710c33 0ed6ceb76e670fbc8f548e1d94d50735ed84adad
```
对上列两父执行 `git merge-tree --write-tree`，退出 0，输出 `d3a242b28e4bc7468e56029be5e4ee265f12c63c`，与 `git rev-parse "$head_sha^{tree}"` 相同。第七、八轮各自基线到头的 `git diff --raw -z --no-renames --no-abbrev` 均为 657 字节，`cmp` 退出 0；两轮头的 `formal_math` 树均为 `9da1ebcb166c3ce6117b91d502442b256af03d39`。本轮重算 `git diff "$base_sha" "$head_sha" | git patch-id --stable` 的第一列如上。PR 差分仍只有五个文件，定义文件为新增。

**2. 追平改了 13 个路径。** `git diff --name-status 29704462 0ed6ceb7` 完整输出：
```text
M	.github/scripts/check-compile-negatives-1394.sh
M	.github/scripts/run-1488-delta-ci.py
M	.github/scripts/test_run_1488_delta_ci.py
M	.github/workflows/ci.yml
M	rust/Cargo.toml
M	rust/src/lib.rs
M	rust/src/theta_v0/classifier/divergence.rs
M	rust/src/theta_v0/classifier/mod.rs
M	rust/src/theta_v0/config.rs
M	rust/src/theta_v0/parser/mod.rs
M	rust/src/theta_v0/parser/segment.rs
M	rust/src/theta_v0/parser/stroke.rs
M	rust/src/theta_v0/policy_records.rs
```
没有指定受信路径、`formal_math/` 或 `.github/devskim*`。逐段读过四份 `.github/` 差分：负例脚本和 `ci.yml` 调整 Rust 测试的 Cargo 特征，#1488 脚本及其测试增加窄库特征闭包校验；未改 formal_math 闸门、预检、DevSkim 或 `ci-ok` 中与 formal_math 有关的汇总条件。

**3. 托管七步闸门。** 〔闸门〕

**4. PR 正文。** `wc -c`：本轮、第六轮发评快照、第七轮发评快照各 11149 字节；本轮与两份快照分别执行 `cmp`，均退出 0。正文记到 `7e0a72f92efeeaa861ce1c4ca7229608b99fa1da`。

**5. 沿用已核证据。** 原始差分和正文均逐字节相同，沿用[第七轮 PASS](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7492588009)及其所引记录：
* [第二轮](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7488286629)：定义文件 SHA-256 为 `375af84a0ecdcc0e62294e8e2f91cb08e6a7e39438ac1c1f01535bdd679d3c5c`；声明锁旧条目无删改，新增 64 条仅涉及指定七名，格式不变；两处台账只改 B-27，彼此对应且与定义相符。
* [第三轮](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7489324474)：DevSkim 复核清单仅改声明锁一项，摘要相符；扫描门精确匹配 3628 项，新增 0。
* [第六轮](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7491286271)：已逐句核对正文，包括[第五轮](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7490511162)指出并已订正的执行地点。

发评前再次读回 PR 头与正文；远端 `main` 为 `〔主干〕`。
