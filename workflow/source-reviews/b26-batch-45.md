# 第 45 批 B26 #41–#48 原文与交付总评

Lean 证据提交：`8185980f22e6cc09b65aefa0ded9bf7f7350e8c6`。七篇研究有原创理论目标，一篇明确为综述并筛退。八份固定原件的三缓存摘要一致，共 137 页。27 条原创 Claim 全部登记并逐条评分；40 条新编译声明只支撑明确的有限公式、阈值、分支和资源恒等式，不将支撑结果提升为完整论文证明。

| Paper | 数学 / 渐近 / 电路 / 资源 | 整篇 | 保留的开放 Claim 与边界 |
|---|---|---|---|
| SuperTele05 | C / N/A / C / C | D | c003 开放，c001、c002、c004 为 C；Pauli 对合和链计数已证，ABE 可分性、激活协议与全 relay 结论保留。 |
| DephWerner17 | C / C / N/A / N/A | C | 标量 PT/QP 阈值和端点已证；完整 SEP 优化、Gaussian 严格区间与准概率构造保留。 |
| LongDistPur21 | C / N/A / C / C | D | c002 开放，c001、c003 为 C；保真度更新和效率代数已证，11 km 实验、CHSH/QKD 与实测资源数据保留。 |
| DeGauss13 | C / N/A / C / C | C | 移位热权重、有限 Hankel 行列式和小挤压界已证；无限范围、Hankel PSD、微扰谱与无条件制备保留。 |
| HyperDistill23 | C / N/A / C / C | C | 接受权重、场景输出、单位转换效率和辅助误差改善已证；完整误差表、增益—产率优化、实现与速率比较保留。 |
| SymmetricCost07 | C / C / D / C | D | c003、c004 开放，c001、c002、c005 为 C；有限 Schmidt 尾包络、退化权重和上界已证，概率极限、通用协议、强逆命题和克隆指数保留。 |
| AllBipDistill18 | C / N/A / C / C | C | 秩条件、UBB/GES 计数和上界已证；正交性、不可扩展性、PPT 纠缠及全混合态 1-蒸馏保留。 |

## 勘误、筛退与独立结果

七篇原创研究均未登记新勘误。`DephWerner17`、`DeGauss13`、`HyperDistill23` 和 `AllBipDistill18` 整篇 C 通过；其余三篇整篇 D，开放 Claim 不由有限公式抵消。逐 Claim 的机器核验报告与本目录中的 `<Paper>-cNNN.json` 对应，整篇回执与各篇 `<Paper>-report.json` 对应。

`BipBound24` 固定为 `2406.13491v3`，摘要和引言明确为 review，已按 `screened_out_review` 筛退，不登记原创 Claim 或 Lean 实现。[筛退记录](BipBound24-screening.json)保留该判定，并追溯 Horodecki 1998 年束缚纠缠原始论文和 1997 年 PPT 判据原始论文。21 个有限对象中 18 个登记 direct，SuperTele05 的激活分支、SymmetricCost07 的克隆比较和 AllBipDistill18 的 PPT 投影保持 open。
