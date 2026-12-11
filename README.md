# Disproof of Problem 2.70 (I. V. Lvov) from *The Dniester Notebook*

[![unsolved-science PR #4905](https://img.shields.io/badge/unsolved--science-PR%20%234905-blue)](https://github.com/Okidoki9903/unsolved-science/pull/4905)
[![Verify Lean 4](https://github.com/sntntHb/dniester-problem-2-70-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/dniester-problem-2-70-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076850.svg)](https://doi.org/10.5281/zenodo.25076850)

Standalone, first-principles **Lean 4 (`v4.36.0`, `Init`-only, zero external imports)** formalization and Python verification of the negative resolution of **Problem 2.70** (posed by **I. V. Lvov**) from *The Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules* (4th ed., 1993; English translation, 2006; `MATH-10009`).

## Problem Statement (Verbatim)

> **2.70.** *(I. V. Lvov)* Is it true that every (right) primitive ring is a subdirect product of subdirectly indecomposable (right) primitive rings?

## Main Result

**Answer: NO** — disproved for **both right primitive and left primitive** associative rings.

Let $K = \operatorname{Frac}(\mathbb{Z}[t]) = \mathbb{Q}(t)$ and let $\sigma : K \to K$ be the infinite-order field automorphism induced by $t \mapsto 2t$. We construct the skew polynomial ring $R = K[x; \sigma]$ ($x a = \sigma(a) x$) from first principles and prove:
1. **$R$ is both right primitive and left primitive** (`Dniester270.SkewPoly.isRightPrimitive`, `Dniester270.SkewPoly.isLeftPrimitive`), via the simple faithful module $V = K$ and Dedekind's linear independence lemma for distinct powers of $\sigma$.
2. **Complete two-sided ideal classification** (`Dniester270.SkewPoly.ideal_classification`): every nonzero two-sided ideal of $R$ equals $(x^d)$ for some $d \in \mathbb{N}$.
3. **Subdirect obstruction** (`Dniester270.dniester_2_70_disproof`): in any subdirect representation of $R$ into subdirectly indecomposable right (resp. left) primitive rings, no kernel can be $0$ (since $\bigcap_{d \ge 1} (x^d) = 0$) and no kernel can be $(x^d)$ for $d \ge 2$ (since $R/(x^d)$ has a nonzero nilpotent ideal, contradicting primitivity). Hence every kernel contains $x$, contradicting injectivity.

## Repository Contents

- `Dniester270.lean` — Complete standalone Lean 4 (`v4.36.0`, `Init`-only, 2,897 lines) formalization from integer polynomials and $\mathbb{Q}(t)$ through `Dniester270.dniester_2_70_disproof`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `verify_all.py` — Portable stdlib-only Python verifier running exact algebraic checks on $\mathbb{Q}(t)[x; \sigma]$, static hygiene checks, and Lean 4 compilation/axiom checks.
- `REPORT.md` — Full mathematical exposition, literature audit, and Lean 4 theorem map.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean Dniester270.lean
python verify_all.py
```

Both commands exit `0` with zero warnings, zero external imports, and standard axioms only.
