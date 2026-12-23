# Lean Packed Arithmetic

从强哥德巴赫相关的有限区间计算中提取的通用 Lean 4 引理。研究中已完成模 79 的 543,114 项整数比较及汇总定理的独立内核重放，另有 63 个基础模数通过适配样本核验。完整研究命题仍未获得平台验收。

## 内容

`pack` 用固定二进制位宽把自然数列打包成一个整数。`join` 证明分段拼接等价于一次打包，`fits` 给出无溢出条件，`convert_eq` 证明改变位宽时各项保持原值。`product` 将截断多项式乘积与打包整数乘法对应起来，其系数上界假设列在定理中。

## 复核

安装 elan 后，在仓库根目录运行：

```sh
lake update
lake exe cache get
lake build
```

工具链和 Mathlib 提交已固定。源码采用 MIT + NO CLAUDE (MITNC-1.0) 许可证。
