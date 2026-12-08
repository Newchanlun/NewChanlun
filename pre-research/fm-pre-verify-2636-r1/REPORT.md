# 第一轮独审核验记录
起始 df -h：Mac 外置 931 GiB 中可用 19 GiB，数据卷 926 GiB 中可用 39 GiB。Orb /var/tmp 为 /dev/vdb1，116 G 中可用 38 G。
开工 PR 头与任务相同。任务书原文摘要与指定值一致；正文 9462 字节，摘要与指定值一致。
第 1 项：运行 47972904763，作业 147163157148，pull_request_target；应用 15368 在绑定头 completed/success。gate.log 保存了七步结果，runner blob 从基线重算为 ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0。绑定 patch-id 实算 1f48f591f42de8588901ae0fa0f164028274d027。
第 4 项：在独占 Orb 依赖上先以 --no-build 校验外部导入，再构建 19 个指定模块，退出 0。axioms.log 记录 50 条原始公理结果。第 7 项：库存逐文件对上，基线 153、本头 172、证明线 161 另有八项；Cases 三文件的 olean 均存在。第 6 项的文件表、追平前后与草稿的字节核对见 inventory.log。
