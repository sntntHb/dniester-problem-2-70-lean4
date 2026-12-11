# Resolution of Problem 2.70 (I. V. Lvov) from *The Dniester Notebook*

**Status:** `SOLVED_COMPLETE` (Negative resolution — explicit counterexample, fully formalized in pure Lean 4 `v4.36.0`)

---

## 1. Verbatim Problem Statement

From *The Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules* (4th Russian edition, Novosibirsk, 1993, edited by V. T. Filippov, V. K. Kharchenko, and I. P. Shestakov; English translation by M. R. Bremner and M. V. Kochetov, *Non-Associative Algebra and its Applications*, Lecture Notes in Pure and Applied Mathematics, Vol. 246, Chapman & Hall/CRC, 2006, pp. 461–516):

> **2.70.** *(I. V. Lvov)* Is it true that every (right) primitive ring is a subdirect product of subdirectly indecomposable (right) primitive rings?

---

## 2. Literature Audit (1976–2026)

Problem 2.70 was first posed by I. V. Lvov in the 2nd edition of *The Dniester Notebook* (1976) and remained unmarked (unsolved, with no remark or citation) in the 4th edition (1993) and its English translation (2006).

An extensive literature search across ring theory and radical theory (1976–2026) — covering works by I. V. Lvov, Yu. M. Andrunakievich, R. Wiegandt, B. J. Gardner (*Radical Theory of Rings*, 2004), E. R. Puczyłowski, K. I. Beidar, D. A. Jordan, R. S. Irving, J. Lawrence, and G. M. Bergman — confirms:
- By Birkhoff's theorem, every ring is a subdirect product of subdirectly indecomposable rings.
- By Jacobson's theorem, every semiprimitive ring ($J(R) = 0$) is a subdirect product of right primitive rings, and every subdirectly indecomposable semiprimitive ring is both left and right primitive.
- No prior resolution (proof or counterexample) of Problem 2.70 was found in the literature.

---

## 3. Complete Mathematical Resolution

**Answer: NO.**

There exists a unital associative domain $R$ which is **both right primitive and left primitive**, yet is **neither** a subdirect product of subdirectly indecomposable right primitive rings **nor** a subdirect product of subdirectly indecomposable left primitive rings.

### 3.1. Construction of the Counterexample

Let $K = \operatorname{Frac}(\mathbb{Z}[t]) = \mathbb{Q}(t)$ be the field of rational functions over $\mathbb{Q}$, and let $\sigma : K \to K$ be the field automorphism induced by $t \mapsto 2t$:
$$\sigma\left(\frac{p(t)}{q(t)}\right) = \frac{p(2t)}{q(2t)}, \qquad \sigma^{-1}\left(\frac{p(t)}{q(t)}\right) = \frac{p(t/2)}{q(t/2)}.$$
Clearly $\sigma$ has **infinite order**: for every integer $n \ge 1$, $\sigma^n(t) = 2^n t \neq t$.

Let $R = K[x; \sigma]$ be the **skew polynomial ring** (Ore extension) over $K$ with elements $`\sum_{k=0}^m c_k x^k`$ ($`c_k \in K`$) and multiplication defined by $x \cdot a = \sigma(a) \cdot x$ for all $a \in K$, i.e.,
$$\left(\sum_i a_i x^i\right) \left(\sum_j b_j x^j\right) = \sum_n \left(\sum_{i=0}^n a_i \sigma^i(b_{n-i})\right) x^n.$$

### 3.2. Proof That $R$ Is Both Right Primitive and Left Primitive

1. **Right primitivity:** Equip $V = K$ with the right $R$-module action
   $$v \cdot \left(\sum_{j=0}^m c_j x^j\right) = \sum_{j=0}^m \sigma^{-j}(v c_j) = \sum_{j=0}^m \sigma^{-j}(v) \sigma^{-j}(c_j).$$
   - *Module axioms:* For monomials $a x^i$ and $b x^j$,
     $$(v \cdot a x^i) \cdot b x^j = \sigma^{-j}\big(\sigma^{-i}(va) b\big) = \sigma^{-(i+j)}(v a \sigma^i(b)) = v \cdot (a \sigma^i(b) x^{i+j}) = v \cdot ((a x^i)(b x^j)).$$
   - *Simplicity:* $1 \cdot 1 = 1 \neq 0$, so $V R \neq 0$. If $N \subseteq V$ is a nonzero right $R$-submodule containing $w \neq 0$, then for every $u \in K$, $w \cdot (w^{-1} u) = u \in N$, so $N = V$.
   - *Faithfulness:* Suppose $`f = \sum_{j=0}^{m-1} c_j x^j \in R`$ annihilates $V$. Then $`\sum_{j=0}^{m-1} \sigma^{-j}(v) \sigma^{-j}(c_j) = 0`$ for all $v \in K$. Since $\sigma$ has infinite order, the automorphisms $\sigma^0, \sigma^{-1}, \dots, \sigma^{-(m-1)}$ are pairwise distinct. By Dedekind's lemma on linear independence of distinct field automorphisms, $`\sigma^{-j}(c_j) = 0`$ for all $j < m$, whence $`c_j = 0`$ for all $j$, i.e. $f = 0$.

2. **Left primitivity:** Symmetrically, $V = K$ is a simple faithful left $R$-module under
   $$\left(\sum_{j=0}^m c_j x^j\right) \cdot v = \sum_{j=0}^m c_j \sigma^j(v).$$

### 3.3. Complete Classification of Two-Sided Ideals of $R$

**Theorem.** Every nonzero two-sided ideal $I \triangleleft R$ equals $(x^d) = \{ g \in R : \forall k < d,\; \operatorname{coeff}(g, k) = 0 \}$ for some $d \in \mathbb{N}$.

*Proof.* Choose a nonzero polynomial $f \in I$ of minimal degree $d \ge 0$, and normalize to monic $`f_1 = c_d^{-1} f = x^d + \sum_{k=0}^{d-1} a_k x^k \in I`$. For any $a \in K$, the element
$$g = \sigma^d(a) f_1 - f_1 a = \sum_{k=0}^{d-1} \big(\sigma^d(a) - \sigma^k(a)\big) a_k x^k \in I$$
has degree $< d$, hence $g = 0$ by minimality of $d$. For each $k < d$, since $\sigma$ has infinite order there exists $a \in K$ with $\sigma^d(a) \neq \sigma^k(a)$, forcing $`a_k = 0`$. Thus $`f_1 = x^d \in I`$.

For any $g \in I$, write $g = q x^d + r$ where $`q = \sum_{k \ge 0} g_{k+d} x^k`$ and $`r = \sum_{k < d} g_k x^k`$. Then $q x^d \in I$, so $r = g - q x^d \in I$ has degree $< d$, forcing $r = 0$, i.e. $g \in (x^d)$. Conversely, every $g \in (x^d)$ equals $q x^d \in I$. $\blacksquare$

### 3.4. Obstruction to Subdirect Decomposition

**Lemma.** No right (resp. left) primitive ring $S$ can contain a nonzero nilpotent two-sided ideal $J$.

*Proof.* Suppose $J \triangleleft S$ is nonzero and $J^d = 0$ ($d \ge 1$), and let $M$ be a simple faithful right $S$-module. If $M J = 0$, faithfulness yields $J = 0$, a contradiction. Otherwise $M J$ is a nonzero submodule of simple $M$, so $M J = M$. By induction, $M = M J^k$ for all $k \ge 1$, whence $M = M J^d = 0$, contradicting $M S \neq 0$. The left case is symmetric. $\blacksquare$

**Theorem (Disproof of Problem 2.70).** $R = K[x; \sigma]$ is not a subdirect product of subdirectly indecomposable right (resp. left) primitive rings.

*Proof.* Suppose $`\{\varphi_i : R \twoheadrightarrow S_i\}_{i \in \iota}`$ is a family of surjective ring homomorphisms onto subdirectly indecomposable right primitive rings $`S_i`$ with $`\bigcap_{i \in \iota} \ker(\varphi_i) = \{0\}`$. Fix any $i \in \iota$ and let $`P_i = \ker(\varphi_i)`$:
- If $`P_i = \{0\}`$, then $`\varphi_i : R \xrightarrow{\sim} S_i`$ is an isomorphism, so $R$ itself would be subdirectly indecomposable. However, for any nonzero $a \in R$ of degree $d$, $a \notin (x^{d+1})$ while $(x^{d+1})$ is a nonzero two-sided ideal of $R$, so $`\bigcap_{I \neq 0} I = \{0\}`$, a contradiction.
- Otherwise $`P_i \neq \{0\}`$, so $`P_i = (x^d)`$ for some $d \in \mathbb{N}$ by the ideal classification.
  - If $d \ge 2$, then $`J = \varphi_i((x))`$ is a two-sided ideal of $`S_i`$ containing $`\varphi_i(x) \neq 0`$ (since $x \notin (x^d)$) and satisfying $`J^d = \varphi_i((x)^d) \subseteq \varphi_i((x^d)) = \{0\}`$, contradicting the Lemma since $`S_i`$ is right primitive.
  - Hence $d \le 1$, so $`x \in (x^d) = P_i`$, i.e. $`\varphi_i(x) = 0`$.

Thus $`\varphi_i(x) = 0`$ for every $i \in \iota$. By injectivity of the subdirect product, $x = 0$ in $R$, a contradiction. The left primitive case is identical. $\blacksquare$

---

## 4. Lean 4 Formalization and Verification

The entire proof is formalized from first principles in a single standalone pure Lean 4 (`v4.36.0`) file:
- **File:** [Dniester270.lean](Dniester270.lean) (2,897 lines, `Init`-only, zero external imports)
- **Verification script:** [verify_all.py](verify_all.py) (stdlib-only Python)

### Key Theorems in `Dniester270.lean`

| Theorem / Definition | Role |
|---|---|
| `AssocRing`, `RingHom`, `TwoSidedIdeal` | General (not necessarily unital) associative rings, homomorphisms, and two-sided ideals |
| `IsSubdirectlyIndecomposable` | Nonzero intersection of all nonzero two-sided ideals |
| `IsRightPrimitive`, `IsLeftPrimitive` | Existence of a simple faithful right/left module |
| `IsSubdirectProductOf` | Family of surjective homomorphisms onto rings with property $P$ whose kernels intersect trivially |
| `not_rightPrimitive_of_nonzero_nilpotent_ideal` | General obstruction: nonzero nilpotent ideal rules out right primitivity |
| `not_leftPrimitive_of_nonzero_nilpotent_ideal` | Left-sided analogue |
| `FieldAut.dedekind_iter`, `FieldAut.dedekind_invIter` | Dedekind's linear independence lemma for distinct powers of an infinite-order field automorphism |
| `SkewPoly.ring` | Skew polynomial ring $K[x; \sigma]$ |
| `SkewPoly.isRightPrimitive`, `SkewPoly.isLeftPrimitive` | $K[x; \sigma]$ is both right and left primitive |
| `SkewPoly.ideal_classification` | Every nonzero two-sided ideal of $K[x; \sigma]$ equals $(x^d)$ for some $d \in \mathbb{N}$ |
| `SkewPoly.not_subdirectlyIndecomposable` | $K[x; \sigma]$ is not subdirectly indecomposable |
| `SkewPoly.not_subdirectProduct_rightPrimitive` | $K[x; \sigma]$ is not a subdirect product of subdirectly indecomposable right primitive rings |
| `SkewPoly.not_subdirectProduct_leftPrimitive` | Left-primitive analogue |
| `IntPoly`, `RatFunc.field`, `RatFunc.sigma2`, `RatFunc.sigma2_hasInfiniteOrder` | Explicit construction of $K = \operatorname{Frac}(\mathbb{Z}[t]) = \mathbb{Q}(t)$ and infinite-order automorphism $\sigma(t) = 2t$ |
| `dniester_2_70_disproof` | Main theorem resolving Problem 2.70 in the negative (both right and left primitive) |

### Verification Output

- `lean Dniester270.lean` (Lean `v4.36.0`): **exit code 0, zero warnings, zero errors**.
- `#print axioms Dniester270.dniester_2_70_disproof`:
  ```
  'Dniester270.dniester_2_70_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- `python verify_all.py`: **ALL VERIFICATIONS PASSED** (independent exact-arithmetic algebraic checks on $\mathbb{Q}(t)[x; \sigma]$, static hygiene audit, and Lean 4 compilation/axiom verification).
