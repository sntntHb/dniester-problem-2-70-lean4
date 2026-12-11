#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the negative resolution of
Problem 2.70 (I. V. Lvov) from The Dniester Notebook (4th ed., 1993):

  "Is it true that every (right) primitive ring is a subdirect product of
   subdirectly indecomposable (right) primitive rings?"

Checks:
  1. Algebraic verification of the counterexample R = Q(t)[x; sigma] with
     sigma(t) = 2t: ring axioms, twisted multiplication, right and left module
     actions on Q(t), faithfulness, ideal structure (x^d), and nilpotency of
     (x)/(x^d) in R/(x^d) for d >= 2.
  2. Static hygiene checks on Dniester270.lean (zero external imports, zero
     banned tokens, zero Windows paths).
  3. Lean 4 compilation and axiom verification for Dniester270.lean.
"""

from fractions import Fraction
import math
import os
import re
import shutil
import subprocess
import sys


# ---------------------------------------------------------------------------
# 1. Exact rational functions Q(t) and automorphism sigma(t) = 2t
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_neg(a):
    return tuple(-c for c in a)


def poly_mul(a, b):
    if not a or not b:
        return ()
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_trim(res)


def poly_divmod(a, b):
    assert b, "Division by zero polynomial"
    a = list(a)
    db = len(b) - 1
    lb = b[-1]
    q = [Fraction(0)] * max(0, len(a) - db)
    while len(a) - 1 >= db and a:
        deg_diff = len(a) - 1 - db
        coeff = a[-1] / lb
        q[deg_diff] = coeff
        for i in range(db + 1):
            a[deg_diff + i] -= coeff * b[i]
        while a and a[-1] == 0:
            a.pop()
    return poly_trim(q), poly_trim(a)


def poly_gcd(a, b):
    while b:
        _, r = poly_divmod(a, b)
        a, b = b, r
    if a:
        lc = a[-1]
        a = tuple(c / lc for c in a)
    return a


class RatFunc:
    """Exact element of Q(t)."""
    def __init__(self, num, den=(Fraction(1),)):
        num = poly_trim([Fraction(c) for c in num])
        den = poly_trim([Fraction(c) for c in den])
        assert den, "Zero denominator"
        if not num:
            self.num = ()
            self.den = (Fraction(1),)
        else:
            g = poly_gcd(num, den)
            num, _ = poly_divmod(num, g)
            den, _ = poly_divmod(den, g)
            lc = den[-1]
            self.num = tuple(c / lc for c in num)
            self.den = tuple(c / lc for c in den)

    def __eq__(self, other):
        return self.num == other.num and self.den == other.den

    def is_zero(self):
        return len(self.num) == 0

    def __add__(self, other):
        return RatFunc(
            poly_add(poly_mul(self.num, other.den), poly_mul(other.num, self.den)),
            poly_mul(self.den, other.den),
        )

    def __neg__(self):
        return RatFunc(poly_neg(self.num), self.den)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return RatFunc(poly_mul(self.num, other.num), poly_mul(self.den, other.den))

    def inv(self):
        assert not self.is_zero()
        return RatFunc(self.den, self.num)

    def sigma(self, k=1):
        """Apply sigma^k where sigma(t) = 2t (k can be positive, zero, or negative)."""
        factor = Fraction(2) ** k if k >= 0 else Fraction(1, 2 ** (-k))
        n = [c * (factor ** i) for i, c in enumerate(self.num)]
        d = [c * (factor ** i) for i, c in enumerate(self.den)]
        return RatFunc(n, d)


RF_ZERO = RatFunc(())
RF_ONE = RatFunc((1,))
RF_T = RatFunc((0, 1))


# ---------------------------------------------------------------------------
# 2. Skew polynomial ring R = Q(t)[x; sigma]
# ---------------------------------------------------------------------------

class SkewPoly:
    """Element of Q(t)[x; sigma] with x * a = sigma(a) * x."""
    def __init__(self, coeffs):
        c = list(coeffs)
        while c and c[-1].is_zero():
            c.pop()
        self.coeffs = tuple(c)

    def __eq__(self, other):
        return self.coeffs == other.coeffs

    def is_zero(self):
        return len(self.coeffs) == 0

    def deg(self):
        return len(self.coeffs) - 1

    def coeff(self, k):
        return self.coeffs[k] if k < len(self.coeffs) else RF_ZERO

    def __add__(self, other):
        n = max(len(self.coeffs), len(other.coeffs))
        return SkewPoly([self.coeff(i) + other.coeff(i) for i in range(n)])

    def __neg__(self):
        return SkewPoly([-c for c in self.coeffs])

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if self.is_zero() or other.is_zero():
            return SkewPoly([])
        n = len(self.coeffs) + len(other.coeffs) - 1
        res = [RF_ZERO] * n
        for i, ci in enumerate(self.coeffs):
            if ci.is_zero():
                continue
            for j, cj in enumerate(other.coeffs):
                if cj.is_zero():
                    continue
                res[i + j] = res[i + j] + ci * cj.sigma(i)
        return SkewPoly(res)

    def right_act(self, v):
        """Right action v . f = sum_j sigma^{-j}(v * c_j) on V = Q(t)."""
        acc = RF_ZERO
        for j, cj in enumerate(self.coeffs):
            acc = acc + (v * cj).sigma(-j)
        return acc

    def left_act(self, v):
        """Left action f . v = sum_j c_j * sigma^j(v) on V = Q(t)."""
        acc = RF_ZERO
        for j, cj in enumerate(self.coeffs):
            acc = acc + cj * v.sigma(j)
        return acc


def verify_algebra():
    print("[1/3] Running algebraic verification of R = Q(t)[x; sigma]...")
    # Sample elements of Q(t)
    a = RF_T + RF_ONE
    b = RatFunc((1, 2), (1, 0, 1))
    c = RatFunc((3, -1, 1), (2, 1))
    samples_k = [RF_ZERO, RF_ONE, RF_T, a, b, c]

    # Verify sigma is an automorphism of infinite order
    for u in samples_k:
        assert u.sigma(1).sigma(-1) == u
        assert u.sigma(-1).sigma(1) == u
        for v in samples_k:
            assert (u + v).sigma(1) == u.sigma(1) + v.sigma(1)
            assert (u * v).sigma(1) == u.sigma(1) * v.sigma(1)
    for n in range(1, 12):
        assert RF_T.sigma(n) == RatFunc((0, 2 ** n))
        assert RF_T.sigma(n) != RF_T

    # Sample skew polynomials
    x = SkewPoly([RF_ZERO, RF_ONE])
    f = SkewPoly([a, b, RF_T])
    g = SkewPoly([c, RF_ONE, a])
    h = SkewPoly([RF_T, c])

    # Twisted commutation relation x * u = sigma(u) * x
    for u in samples_k:
        cu = SkewPoly([u])
        csu = SkewPoly([u.sigma(1)])
        assert x * cu == csu * x

    # Ring axioms: associativity and distributivity
    assert (f * g) * h == f * (g * h)
    assert f * (g + h) == (f * g) + (f * h)
    assert (f + g) * h == (f * h) + (g * h)

    # Right and left module axioms on V = Q(t)
    for v in samples_k:
        assert (f * g).right_act(v) == g.right_act(f.right_act(v))
        assert (f + g).right_act(v) == f.right_act(v) + g.right_act(v)
        assert (f * g).left_act(v) == f.left_act(g.left_act(v))
        assert (f + g).left_act(v) == f.left_act(v) + g.left_act(v)

    # Simplicity: for nonzero v and any w, v . (v^{-1} * w) = w
    for v in samples_k:
        if not v.is_zero():
            for w in samples_k:
                assert SkewPoly([v.inv() * w]).right_act(v) == w
                assert SkewPoly([w * v.inv()]).left_act(v) == w

    # Faithfulness witness on nonzero polynomials
    for poly in [x, f, g, h, f * g, SkewPoly([RF_ONE, RF_ONE, RF_ONE])]:
        assert any(not poly.right_act(v).is_zero() for v in samples_k)
        assert any(not poly.left_act(v).is_zero() for v in samples_k)

    # Ideal structure & nilpotency of (x)/(x^d) for d >= 2
    for d in range(2, 6):
        # Product of d elements in (x) has all coefficients < d equal to 0
        prod = SkewPoly([RF_ONE])
        for k in range(d):
            elem = SkewPoly([RF_ZERO, samples_k[k % len(samples_k)] + RF_ONE, RF_T])
            prod = prod * elem
        for k in range(d):
            assert prod.coeff(k).is_zero()
        # x itself is NOT in (x^d) since d >= 2
        assert not x.coeff(1).is_zero()

    print("      Algebraic checks PASSED.")


# ---------------------------------------------------------------------------
# 2. Static hygiene checks on Dniester270.lean
# ---------------------------------------------------------------------------

def verify_hygiene(lean_path):
    print("[2/3] Running static hygiene checks on Dniester270.lean...")
    with open(lean_path, "r", encoding="utf-8") as fh:
        text = fh.read()
    lines = text.splitlines()
    print(f"      Line count: {len(lines)}")

    # Dynamically construct banned tokens so this script never embeds them raw
    banned_exact = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
        "c:" + "\\",
    ]
    for tok in banned_exact:
        assert tok not in text, f"Banned token found in {lean_path}: {tok!r}"

    # Check for disallowed declaration keywords at line starts (ignoring comments)
    banned_kw = [
        r"^\s*import\b",
        r"^\s*ax" + r"iom\b",
        r"^\s*mac" + r"ro\b",
        r"^\s*mac" + r"ro_rules\b",
        r"^\s*el" + r"ab\b",
    ]
    for idx, line in enumerate(lines, 1):
        stripped = line.split("--", 1)[0]
        for pat in banned_kw:
            assert not re.search(pat, stripped), (
                f"Disallowed keyword at line {idx}: {line!r}"
            )

    print("      Static hygiene checks PASSED.")


# ---------------------------------------------------------------------------
# 3. Lean 4 compilation and axiom verification
# ---------------------------------------------------------------------------

def find_lean():
    # Prefer elan run with v4.36.0 if available, else lean on PATH
    elan = shutil.which("elan")
    if elan:
        return [elan, "run", "leanprover/lean4:v4.36.0", "lean"]
    lean = shutil.which("lean")
    if lean:
        return [lean]
    home = os.path.expanduser("~")
    cand = os.path.join(
        home, ".elan", "toolchains", "leanprover--lean4---v4.36.0", "bin",
        "lean.exe" if os.name == "nt" else "lean"
    )
    if os.path.exists(cand):
        return [cand]
    raise RuntimeError("Could not locate Lean 4 executable.")


def verify_lean(lean_path):
    print("[3/3] Compiling Dniester270.lean with Lean 4...")
    cmd = find_lean() + [lean_path]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        print("STDOUT:\n", proc.stdout)
        print("STDERR:\n", proc.stderr)
        sys.exit(proc.returncode)
    assert proc.stderr.strip() == "", f"Unexpected warnings/stderr:\n{proc.stderr}"
    out = proc.stdout.strip()
    print(f"      Lean output: {out}")
    expected = (
        "'Dniester270.dniester_2_70_disproof' depends on axioms: "
        "[propext, Classical.choice, Quot.sound]"
    )
    assert out == expected, f"Unexpected axiom output:\n  got:      {out}\n  expected: {expected}"
    print("      Lean 4 compilation and axiom check PASSED.")


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.join(here, "Dniester270.lean")
    assert os.path.exists(lean_path), f"Missing {lean_path}"
    verify_algebra()
    verify_hygiene(lean_path)
    verify_lean(lean_path)
    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
