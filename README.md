# A price-level proof of the endowed assignment separation

[Zenodo DOI](https://doi.org/10.5281/zenodo.25751432)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Hatfield and Milgrom, §IV, p. 927, after Theorem 14](https://cramton.umd.edu/market-design-papers/hatfield-milgrom-matching-with-contracts.pdf#page=15). Another proof of the known negative answer of [Ostrovsky and Paes Leme, Theorem 1](https://doi.org/10.3982/TE1840), not a first solution. Five assignment price systems yield an Ingleton inequality violated by the eight-item Vámos rank. The minimum maximum absolute error on the ten displayed bundles is exactly 1/10, not a claim about the full power set. Lean checks finite matrices, demand at all real prices and both bounds. Infinite-market suprema and comparison with strong exchangeability are on paper.

[Hatfield 与 Milgrom，§IV 第 927 页定理 14 后](https://cramton.umd.edu/market-design-papers/hatfield-milgrom-matching-with-contracts.pdf#page=15)。[Ostrovsky 与 Paes Leme 定理 1](https://doi.org/10.3982/TE1840) 已知否定答案的另一证明，非首解。五组指派价格推出 Ingleton 不等式，八元 Vámos 秩违反该式。指定十束上的最小最大绝对误差恰为 1/10，不断言全幂集上的最优值。Lean 验证有限矩阵、任意实价需求及双边界；无限市场的上确界扩展与强交换性比较仅在正文证明。

## Verification

Lean 4.36.0 with Mathlib pinned at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. One standalone module, 20 standard-axiom checks including Eight.gs, MatrixForm.separation, MatrixForm.compareSchedules, MatrixForm.oneSided and Sharp.attained. The regression checks all 32 masks, 16 overlap patterns, 131072 exchange obligations, 4225 ordered basis pairs and computes all ten assignment optima by dynamic programming.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Hatfield and Milgrom, American Economic Review 95(4) (2005), 913–935, §IV p. 927, unnumbered question after Theorem 14](https://doi.org/10.1257/0002828054825466)
- [Ostrovsky and Paes Leme, Theoretical Economics 10 (2015), 853–865, Theorem 1 p. 856 (prior solution)](https://doi.org/10.3982/TE1840)
- [Živný, Cohen and Jeavons, Discrete Applied Mathematics 157 (2009), 3347–3358, preprint Figures 2–3 (Boolean antecedent)](https://arxiv.org/pdf/0811.1885#page=10)
- [Bonin and Savitsky, Linear Algebra and its Applications 488 (2016), 396–429, on strong base-orderability](https://arxiv.org/abs/1507.05521)
- [Husić, Loho, Smith and Végh, TheoretiCS 3 (2024), Article 24 (broader class)](https://doi.org/10.46298/theoretics.24.24)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
