# Local block statistics of rational min-plus automata with finite entries

**The fixed-machine dichotomy, effective finite test, and explicit rate bounds.**

This repository contains the Lean formalization of Theorem A and the accompanying mathematical manuscript. The project was organized and submitted by **Tualatin Kerman**. The mathematical derivation, writing, cross-checks and Lean implementation were performed by AI agents (Codex and Dot). No independent human peer review or priority claim is implied.

## Main theorem (Lean verified)

For a fixed finite rational min-plus machine with all entries finite, let $F_k(n)$ be the maximum cost discrepancy among length-$n$ words whose counts of every overlapping factor of length at most $k$ coincide, and $D_k=\limsup_{n\to\infty} F_k(n)/n$. With $d$ states, a positive common matrix denominator $q$, $s$ normalized product classes including a separate formal unit, and one-cut cost bound $C$, precisely one alternative holds:

- **Local:** a weighted sum of the length-$K$ overlapping factor counts approximates the optimal cost with uniformly bounded additive error, for some $1\le K\le s$. The least such $K$ can be obtained by finite tests.
- **Persistent:** for every $k\ge1$, $1/[2qd^3(k+s-2)]\le D_k\le C/k$.

The finite-word threshold characterization in Lean is equivalent to the normalized limsup definition; the real-valued definition in `Rate.lean` uses the infimum of eventual upper rates. All endpoint weights are rational and finite. Forbidden transitions are **not** covered.

## Reproduce the formalization

Requires Lean v4.19.0 (commit 6caaee842e94) and mathlib v4.19.0 pinned to commit c44e0c8ee63ca166450922a373c7409c5d26b00b. With elan installed:

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit prints the axioms of all major statements. In the verified local build of 24 source modules (approximately 228 named source declarations), all printed dependencies were only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, custom axioms or `native_decide` in the formalization.

| Result | Lean declaration |
|---|---|
| Complete dichotomy, exact explicit rates in threshold form | `A1.paperA` in `PaperA.lean` |
| Real-valued asymptotic rate version | `A1.paperA_rate` in `Rate.lean` |
| Fixed-order bounded-error characterization | `A1.fixed_order_criterion` |
| Sharp finite cutoff | `A1.finite_cutoff_sharp` |
| Finite representative bound and test | `A1.short_representatives_card`, `A1.suffixAdd_iff_bounded_test` |
| Exact rational periodic evaluation | `A1.period_value_of_repeat`, `A1.bounded_period_repeat` |
| State-count denominator bound, via min-plus eigenvector and attaining cycle | `A1.period_grid_d` |
| Explicit defect separation, persistent lower bound, upper bound | `A1.explicit_defect_gap`, `A1.sharp_persistent_rate`, `A1.factor_gap_upper` |

The paper's finite decision algorithm follows from enumerating normalized classes under letter appends, testing contexts and representative prefixes up to the proved bounds, and evaluating periodic values by finite repeats. Lean verifies these mathematical bounds and criteria, not the separate Python implementation.

## Manuscript and supplementary computations

The manuscript is in `paper/A1_proof.pdf` (TeX source included). Its independent fixed-order LP result (called Theorem B **inside that paper**) and exact examples are paper/computational results and **not** claimed Lean-verified. This release does not contain unrelated projects or results.

The original exact-computation inputs and Python checks are in `reproduction/`:

```sh
cd reproduction
python -B verify.py
python -B binary.py
```

The reference runs verified 48 exact paired LP certificates, 6158 words, 24288 stratified equivalence classes and 1280 cross-checks. They are supplementary computational evidence, not substitutes for the Lean proofs.

## 中文说明

本项目研究有限有理 min-plus 自动机的短连续子词统计能否以统一有界误差重建整词代价。结论是存在某个有限阶的有界误差表示，或者每字最坏差异必然按 $1/k$ 衰减，且有显式上下界。定理 A 的二分、截止界、判据和显式界均已由 Lean 内核检查；原稿附带的固定阶线性规划定理 B 不在此次形式化范围内。

组织者 Tualatin Kerman；论文推导、交叉检查与 Lean 形式化均由 AI 完成。不主张首发或人类同行评审。