/-
  Resolution of Problem 2.70 (I. V. Lvov) from The Dniester Notebook
  (Unsolved Problems in the Theory of Rings and Modules, 4th ed., 1993):

    "2.70. (I. V. Lvov) Is it true that every (right) primitive ring is a
     subdirect product of subdirectly indecomposable (right) primitive rings?"

  Answer: NO.

  Counterexample: Let K = Frac(Z[t]) = Q(t) be the field of rational functions
  over Q, and let sigma : K -> K be the field automorphism induced by t |-> 2t,
  which has infinite order. The skew polynomial ring R = K[x; sigma] (with
  multiplication x * a = sigma(a) * x) is a unital associative domain that is
  both right primitive and left primitive, yet is neither a subdirect product
  of subdirectly indecomposable right primitive rings nor a subdirect product
  of subdirectly indecomposable left primitive rings.

  Self-contained pure Lean 4 (Init-only, zero external imports).
-/

namespace Dniester270

-- ============================================================================
-- Section 1: General Ring, Ideal, Module, Primitivity, and Subdirect Product
-- ============================================================================

structure AssocRing (R : Type u) where
  zero : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

namespace AssocRing

variable {R : Type u} (rR : AssocRing R)

def sub (a b : R) : R := rR.add a (rR.neg b)

theorem add_right_neg (a : R) : rR.add a (rR.neg a) = rR.zero := by
  rw [rR.add_comm, rR.add_left_neg]

theorem add_left_cancel {a b c : R} (h : rR.add a b = rR.add a c) : b = c := by
  have h1 : rR.add (rR.neg a) (rR.add a b) = rR.add (rR.neg a) (rR.add a c) :=
    congrArg (rR.add (rR.neg a)) h
  rw [← rR.add_assoc, ← rR.add_assoc, rR.add_left_neg, rR.zero_add, rR.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : rR.mul a rR.zero = rR.zero := by
  have h : rR.add (rR.mul a rR.zero) (rR.mul a rR.zero) = rR.add (rR.mul a rR.zero) rR.zero := by
    rw [← rR.left_distrib, rR.add_zero, rR.add_zero]
  exact rR.add_left_cancel h

theorem zero_mul (a : R) : rR.mul rR.zero a = rR.zero := by
  have h : rR.add (rR.mul rR.zero a) (rR.mul rR.zero a) = rR.add (rR.mul rR.zero a) rR.zero := by
    rw [← rR.right_distrib, rR.add_zero, rR.add_zero]
  exact rR.add_left_cancel h

theorem neg_zero : rR.neg rR.zero = rR.zero := by
  have h : rR.add rR.zero (rR.neg rR.zero) = rR.add rR.zero rR.zero := by
    rw [rR.add_right_neg, rR.add_zero]
  exact rR.add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : R} (h : rR.add a b = rR.zero) : b = rR.neg a := by
  apply rR.add_left_cancel (a := a)
  rw [h, rR.add_right_neg]

theorem mul_neg (a b : R) : rR.mul a (rR.neg b) = rR.neg (rR.mul a b) := by
  apply rR.neg_eq_of_add_eq_zero
  rw [← rR.left_distrib, rR.add_right_neg, rR.mul_zero]

theorem neg_mul (a b : R) : rR.mul (rR.neg a) b = rR.neg (rR.mul a b) := by
  apply rR.neg_eq_of_add_eq_zero
  rw [← rR.right_distrib, rR.add_right_neg, rR.zero_mul]

theorem sub_eq_zero_iff (a b : R) : rR.sub a b = rR.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : rR.add (rR.add a (rR.neg b)) b = rR.add rR.zero b := congrArg (fun x => rR.add x b) h
    rw [rR.add_assoc, rR.add_left_neg, rR.add_zero, rR.zero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact rR.add_right_neg b

end AssocRing

structure RingHom {R : Type u} {S : Type v} (rR : AssocRing R) (rS : AssocRing S) where
  toFun : R → S
  map_zero : toFun rR.zero = rS.zero
  map_add : ∀ a b, toFun (rR.add a b) = rS.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (rR.mul a b) = rS.mul (toFun a) (toFun b)

theorem RingHom.map_neg {R : Type u} {S : Type v} {rR : AssocRing R} {rS : AssocRing S}
    (φ : RingHom rR rS) (a : R) : φ.toFun (rR.neg a) = rS.neg (φ.toFun a) := by
  apply rS.neg_eq_of_add_eq_zero
  rw [← φ.map_add, rR.add_right_neg, φ.map_zero]

structure TwoSidedIdeal {R : Type u} (rR : AssocRing R) where
  mem : R → Prop
  zero_mem : mem rR.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (rR.add a b)
  neg_mem : ∀ {a}, mem a → mem (rR.neg a)
  mul_left_mem : ∀ r {a}, mem a → mem (rR.mul r a)
  mul_right_mem : ∀ {a}, mem a → ∀ r, mem (rR.mul a r)

def RingHom.ker {R : Type u} {S : Type v} {rR : AssocRing R} {rS : AssocRing S}
    (φ : RingHom rR rS) : TwoSidedIdeal rR where
  mem x := φ.toFun x = rS.zero
  zero_mem := φ.map_zero
  add_mem ha hb := by rw [φ.map_add, ha, hb, rS.add_zero]
  neg_mem ha := by rw [φ.map_neg, ha, rS.neg_zero]
  mul_left_mem r := fun {a} ha => by rw [φ.map_mul, ha, rS.mul_zero]
  mul_right_mem := fun {a} ha r => by rw [φ.map_mul, ha, rS.zero_mul]

/-- A ring is subdirectly indecomposable (subdirectly irreducible) iff the
    intersection of all its nonzero two-sided ideals is nonzero. -/
def IsSubdirectlyIndecomposable {R : Type u} (rR : AssocRing R) : Prop :=
  ∃ a : R, a ≠ rR.zero ∧
    ∀ I : TwoSidedIdeal rR, (∃ x : R, I.mem x ∧ x ≠ rR.zero) → I.mem a

structure RightModule {R : Type u} (rR : AssocRing R) (M : Type v) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : M → R → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ x r s, smul x (rR.add r s) = add (smul x r) (smul x s)
  add_smul : ∀ x y r, smul (add x y) r = add (smul x r) (smul y r)
  smul_mul : ∀ x r s, smul x (rR.mul r s) = smul (smul x r) s

namespace RightModule

variable {R : Type u} {M : Type v} {rR : AssocRing R} (modM : RightModule rR M)

theorem add_left_cancel {x y z : M} (h : modM.add x y = modM.add x z) : y = z := by
  have h1 : modM.add (modM.neg x) (modM.add x y) = modM.add (modM.neg x) (modM.add x z) :=
    congrArg (modM.add (modM.neg x)) h
  rw [← modM.add_assoc, ← modM.add_assoc, modM.add_left_neg, modM.zero_add, modM.zero_add] at h1
  exact h1

theorem smul_zero (x : M) : modM.smul x rR.zero = modM.zero := by
  have h : modM.add (modM.smul x rR.zero) (modM.smul x rR.zero) =
           modM.add (modM.smul x rR.zero) modM.zero := by
    rw [← modM.smul_add, rR.add_zero, modM.add_zero]
  exact modM.add_left_cancel h

theorem zero_smul (r : R) : modM.smul modM.zero r = modM.zero := by
  have h : modM.add (modM.smul modM.zero r) (modM.smul modM.zero r) =
           modM.add (modM.smul modM.zero r) modM.zero := by
    rw [← modM.add_smul, modM.add_zero, modM.add_zero]
  exact modM.add_left_cancel h

theorem smul_neg (x : M) (r : R) : modM.smul x (rR.neg r) = modM.neg (modM.smul x r) := by
  apply modM.add_left_cancel (x := modM.smul x r)
  rw [← modM.smul_add, rR.add_right_neg, modM.smul_zero, modM.add_comm, modM.add_left_neg]

end RightModule

structure RightSubmodule {R : Type u} {M : Type v} {rR : AssocRing R}
    (modM : RightModule rR M) where
  mem : M → Prop
  zero_mem : mem modM.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (modM.add x y)
  neg_mem : ∀ {x}, mem x → mem (modM.neg x)
  smul_mem : ∀ {x} r, mem x → mem (modM.smul x r)

def IsSimpleRightModule {R : Type u} {M : Type v} {rR : AssocRing R}
    (modM : RightModule rR M) : Prop :=
  (∃ x : M, ∃ r : R, modM.smul x r ≠ modM.zero) ∧
  ∀ N : RightSubmodule modM, (∀ x, N.mem x → x = modM.zero) ∨ (∀ x, N.mem x)

def IsFaithfulRightModule {R : Type u} {M : Type v} {rR : AssocRing R}
    (modM : RightModule rR M) : Prop :=
  ∀ r : R, (∀ x : M, modM.smul x r = modM.zero) → r = rR.zero

def IsRightPrimitive {R : Type u} (rR : AssocRing R) : Prop :=
  ∃ (M : Type u) (modM : RightModule rR M),
    IsSimpleRightModule modM ∧ IsFaithfulRightModule modM

structure LeftModule {R : Type u} (rR : AssocRing R) (M : Type v) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : R → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  add_smul : ∀ r s x, smul (rR.add r s) x = add (smul r x) (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  mul_smul : ∀ r s x, smul (rR.mul r s) x = smul r (smul s x)

namespace LeftModule

variable {R : Type u} {M : Type v} {rR : AssocRing R} (modM : LeftModule rR M)

theorem add_left_cancel {x y z : M} (h : modM.add x y = modM.add x z) : y = z := by
  have h1 : modM.add (modM.neg x) (modM.add x y) = modM.add (modM.neg x) (modM.add x z) :=
    congrArg (modM.add (modM.neg x)) h
  rw [← modM.add_assoc, ← modM.add_assoc, modM.add_left_neg, modM.zero_add, modM.zero_add] at h1
  exact h1

theorem zero_smul (x : M) : modM.smul rR.zero x = modM.zero := by
  have h : modM.add (modM.smul rR.zero x) (modM.smul rR.zero x) =
           modM.add (modM.smul rR.zero x) modM.zero := by
    rw [← modM.add_smul, rR.add_zero, modM.add_zero]
  exact modM.add_left_cancel h

theorem smul_zero (r : R) : modM.smul r modM.zero = modM.zero := by
  have h : modM.add (modM.smul r modM.zero) (modM.smul r modM.zero) =
           modM.add (modM.smul r modM.zero) modM.zero := by
    rw [← modM.smul_add, modM.add_zero, modM.add_zero]
  exact modM.add_left_cancel h

theorem neg_smul (r : R) (x : M) : modM.smul (rR.neg r) x = modM.neg (modM.smul r x) := by
  apply modM.add_left_cancel (x := modM.smul r x)
  rw [← modM.add_smul, rR.add_right_neg, modM.zero_smul, modM.add_comm, modM.add_left_neg]

end LeftModule

structure LeftSubmodule {R : Type u} {M : Type v} {rR : AssocRing R}
    (modM : LeftModule rR M) where
  mem : M → Prop
  zero_mem : mem modM.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (modM.add x y)
  neg_mem : ∀ {x}, mem x → mem (modM.neg x)
  smul_mem : ∀ r {x}, mem x → mem (modM.smul r x)

def IsSimpleLeftModule {R : Type u} {M : Type v} {rR : AssocRing R}
    (modM : LeftModule rR M) : Prop :=
  (∃ r : R, ∃ x : M, modM.smul r x ≠ modM.zero) ∧
  ∀ N : LeftSubmodule modM, (∀ x, N.mem x → x = modM.zero) ∨ (∀ x, N.mem x)

def IsFaithfulLeftModule {R : Type u} {M : Type v} {rR : AssocRing R}
    (modM : LeftModule rR M) : Prop :=
  ∀ r : R, (∀ x : M, modM.smul r x = modM.zero) → r = rR.zero

def IsLeftPrimitive {R : Type u} (rR : AssocRing R) : Prop :=
  ∃ (M : Type u) (modM : LeftModule rR M),
    IsSimpleLeftModule modM ∧ IsFaithfulLeftModule modM

/-- A ring R is a subdirect product of a family of rings satisfying property P
    iff there is an indexed family of surjective ring homomorphisms onto rings
    satisfying P whose kernels intersect trivially. -/
def IsSubdirectProductOf {R : Type u} (rR : AssocRing R)
    (P : ∀ {S : Type u}, AssocRing S → Prop) : Prop :=
  ∃ (ι : Type u) (S : ι → Type u) (rS : ∀ i, AssocRing (S i))
    (φ : ∀ i, RingHom rR (rS i)),
    (∀ i, ∀ y : S i, ∃ x : R, (φ i).toFun x = y) ∧
    (∀ i, P (rS i)) ∧
    (∀ x y : R, (∀ i, (φ i).toFun x = (φ i).toFun y) → x = y)

-- ============================================================================
-- Section 2: Nilpotent Ideals Obstruct Primitivity
-- ============================================================================

/-- Predicate: `x` lies in the `k`-th power of ideal `J` (as a single `k`-fold
    product of elements of `J`, for `k ≥ 1`). -/
inductive IdealProdMem {R : Type u} {rR : AssocRing R} (J : TwoSidedIdeal rR) : Nat → R → Prop
  | one {a : R} : J.mem a → IdealProdMem J 1 a
  | step {k : Nat} {a b : R} : IdealProdMem J k a → J.mem b → IdealProdMem J (k + 1) (rR.mul a b)

/-- Submodule `M · J^k` generated by `{ m · p | m ∈ M, p ∈ J^k }`. -/
inductive RightModIdealPow {R : Type u} {M : Type v} {rR : AssocRing R}
    (modM : RightModule rR M) (J : TwoSidedIdeal rR) (k : Nat) : M → Prop
  | zero : RightModIdealPow modM J k modM.zero
  | gen {m : M} {p : R} : IdealProdMem J k p → RightModIdealPow modM J k (modM.smul m p)
  | add {x y : M} : RightModIdealPow modM J k x → RightModIdealPow modM J k y →
      RightModIdealPow modM J k (modM.add x y)

theorem RightModIdealPow.neg {R : Type u} {M : Type v} {rR : AssocRing R}
    {modM : RightModule rR M} {J : TwoSidedIdeal rR} {k : Nat} {x : M}
    (hx : RightModIdealPow modM J k x) : RightModIdealPow modM J k (modM.neg x) := by
  induction hx with
  | zero =>
    have h0 : modM.neg modM.zero = modM.zero := by
      apply modM.add_left_cancel (x := modM.zero)
      rw [modM.add_comm modM.zero (modM.neg modM.zero), modM.add_left_neg, modM.add_zero]
    rw [h0]
    exact RightModIdealPow.zero
  | @gen m p hp =>
    rw [← modM.smul_neg]
    have hnp : IdealProdMem J k (rR.neg p) := by
      induction hp with
      | one ha => exact IdealProdMem.one (J.neg_mem ha)
      | step ha hb ih =>
        rw [← rR.neg_mul]
        exact IdealProdMem.step ih hb
    exact RightModIdealPow.gen hnp
  | @add a b hx hy ihx ihy =>
    have hneg : modM.neg (modM.add a b) = modM.add (modM.neg a) (modM.neg b) := by
      apply modM.add_left_cancel (x := modM.add a b)
      rw [modM.add_comm (modM.add a b), modM.add_left_neg]
      rw [modM.add_assoc, ← modM.add_assoc b (modM.neg a), modM.add_comm b (modM.neg a)]
      rw [modM.add_assoc (modM.neg a) b (modM.neg b), modM.add_comm b (modM.neg b),
          modM.add_left_neg, modM.add_zero, modM.add_comm a (modM.neg a), modM.add_left_neg]
    rw [hneg]
    exact RightModIdealPow.add ihx ihy

theorem RightModIdealPow.smul {R : Type u} {M : Type v} {rR : AssocRing R}
    {modM : RightModule rR M} {J : TwoSidedIdeal rR} {k : Nat} {x : M}
    (hx : RightModIdealPow modM J k x) (r : R) :
    RightModIdealPow modM J k (modM.smul x r) := by
  induction hx with
  | zero =>
    rw [modM.zero_smul]
    exact RightModIdealPow.zero
  | @gen m p hp =>
    rw [← modM.smul_mul]
    have hpr : IdealProdMem J k (rR.mul p r) := by
      cases hp with
      | one ha => exact IdealProdMem.one (J.mul_right_mem ha r)
      | step ha hb =>
        rw [rR.mul_assoc]
        exact IdealProdMem.step ha (J.mul_right_mem hb r)
    exact RightModIdealPow.gen hpr
  | add hx hy ihx ihy =>
    rw [modM.add_smul]
    exact RightModIdealPow.add ihx ihy

theorem RightModIdealPow.smul_ideal {R : Type u} {M : Type v} {rR : AssocRing R}
    {modM : RightModule rR M} {J : TwoSidedIdeal rR} {k : Nat} {x : M} {b : R}
    (hx : RightModIdealPow modM J k x) (hb : J.mem b) :
    RightModIdealPow modM J (k + 1) (modM.smul x b) := by
  induction hx with
  | zero =>
    rw [modM.zero_smul]
    exact RightModIdealPow.zero
  | @gen m p hp =>
    rw [← modM.smul_mul]
    exact RightModIdealPow.gen (IdealProdMem.step hp hb)
  | add hx hy ihx ihy =>
    rw [modM.add_smul]
    exact RightModIdealPow.add ihx ihy

theorem not_rightPrimitive_of_nonzero_nilpotent_ideal {R : Type u} {rR : AssocRing R}
    (J : TwoSidedIdeal rR) (hJne : ∃ a, J.mem a ∧ a ≠ rR.zero)
    (d : Nat) (hd : 1 ≤ d) (hnil : ∀ p, IdealProdMem J d p → p = rR.zero) :
    ¬ IsRightPrimitive rR := by
  rintro ⟨M, modM, ⟨⟨m0, r0, hmr0⟩, hsimple⟩, hfaith⟩
  let N1 : RightSubmodule modM := {
    mem := RightModIdealPow modM J 1
    zero_mem := RightModIdealPow.zero
    add_mem := fun hx hy => RightModIdealPow.add hx hy
    neg_mem := fun hx => hx.neg
    smul_mem := fun r hx => hx.smul r
  }
  have hall1 : ∀ x : M, RightModIdealPow modM J 1 x := by
    rcases hsimple N1 with htriv | hall
    · exfalso
      rcases hJne with ⟨a, haJ, hane⟩
      apply hane
      apply hfaith a
      intro x
      exact htriv (modM.smul x a) (RightModIdealPow.gen (IdealProdMem.one haJ))
    · exact hall
  have hallk : ∀ k : Nat, 1 ≤ k → ∀ x : M, RightModIdealPow modM J k x := by
    intro k hk
    induction k with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
    | succ k' ih =>
      cases k' with
      | zero => exact hall1
      | succ k'' =>
        intro x
        have hx1 : RightModIdealPow modM J 1 x := hall1 x
        have ih' : ∀ y : M, RightModIdealPow modM J (k'' + 1) y := ih (Nat.succ_le_succ (Nat.zero_le _))
        induction hx1 with
        | zero => exact RightModIdealPow.zero
        | @gen m p hp =>
          cases hp with
          | one hpJ => exact (ih' m).smul_ideal hpJ
          | step _ _ => contradiction
        | add _ _ iha ihb => exact RightModIdealPow.add iha ihb
  have hzero : ∀ x : M, x = modM.zero := by
    intro x
    have hxd : RightModIdealPow modM J d x := hallk d hd x
    induction hxd with
    | zero => rfl
    | @gen m p hp =>
      rw [hnil p hp, modM.smul_zero]
    | add _ _ iha ihb =>
      rw [iha, ihb, modM.add_zero]
  exact hmr0 (hzero (modM.smul m0 r0))

/-- Left-module analogue: `J^k · M`. -/
inductive LeftModIdealPow {R : Type u} {M : Type v} {rR : AssocRing R}
    (modM : LeftModule rR M) (J : TwoSidedIdeal rR) (k : Nat) : M → Prop
  | zero : LeftModIdealPow modM J k modM.zero
  | gen {p : R} {m : M} : IdealProdMem J k p → LeftModIdealPow modM J k (modM.smul p m)
  | add {x y : M} : LeftModIdealPow modM J k x → LeftModIdealPow modM J k y →
      LeftModIdealPow modM J k (modM.add x y)

theorem LeftModIdealPow.neg {R : Type u} {M : Type v} {rR : AssocRing R}
    {modM : LeftModule rR M} {J : TwoSidedIdeal rR} {k : Nat} {x : M}
    (hx : LeftModIdealPow modM J k x) : LeftModIdealPow modM J k (modM.neg x) := by
  induction hx with
  | zero =>
    have h0 : modM.neg modM.zero = modM.zero := by
      apply modM.add_left_cancel (x := modM.zero)
      rw [modM.add_comm modM.zero (modM.neg modM.zero), modM.add_left_neg, modM.add_zero]
    rw [h0]
    exact LeftModIdealPow.zero
  | @gen p m hp =>
    rw [← modM.neg_smul]
    have hnp : IdealProdMem J k (rR.neg p) := by
      induction hp with
      | one ha => exact IdealProdMem.one (J.neg_mem ha)
      | step ha hb ih =>
        rw [← rR.neg_mul]
        exact IdealProdMem.step ih hb
    exact LeftModIdealPow.gen hnp
  | @add a b hx hy ihx ihy =>
    have hneg : modM.neg (modM.add a b) = modM.add (modM.neg a) (modM.neg b) := by
      apply modM.add_left_cancel (x := modM.add a b)
      rw [modM.add_comm (modM.add a b), modM.add_left_neg]
      rw [modM.add_assoc, ← modM.add_assoc b (modM.neg a), modM.add_comm b (modM.neg a)]
      rw [modM.add_assoc (modM.neg a) b (modM.neg b), modM.add_comm b (modM.neg b),
          modM.add_left_neg, modM.add_zero, modM.add_comm a (modM.neg a), modM.add_left_neg]
    rw [hneg]
    exact LeftModIdealPow.add ihx ihy

theorem IdealProdMem.mul_left {R : Type u} {rR : AssocRing R} {J : TwoSidedIdeal rR}
    {k : Nat} {p : R} (hp : IdealProdMem J k p) (r : R) :
    IdealProdMem J k (rR.mul r p) := by
  induction hp with
  | one ha => exact IdealProdMem.one (J.mul_left_mem r ha)
  | step ha hb ih =>
    rw [← rR.mul_assoc]
    exact IdealProdMem.step ih hb

theorem IdealProdMem.step_left {R : Type u} {rR : AssocRing R} {J : TwoSidedIdeal rR}
    {k : Nat} {a p : R} (ha : J.mem a) (hp : IdealProdMem J k p) :
    IdealProdMem J (k + 1) (rR.mul a p) := by
  induction hp with
  | one hb => exact IdealProdMem.step (IdealProdMem.one ha) hb
  | step hb hc ih =>
    rw [← rR.mul_assoc]
    exact IdealProdMem.step ih hc

theorem LeftModIdealPow.smul {R : Type u} {M : Type v} {rR : AssocRing R}
    {modM : LeftModule rR M} {J : TwoSidedIdeal rR} {k : Nat} {x : M}
    (r : R) (hx : LeftModIdealPow modM J k x) :
    LeftModIdealPow modM J k (modM.smul r x) := by
  induction hx with
  | zero =>
    rw [modM.smul_zero]
    exact LeftModIdealPow.zero
  | @gen p m hp =>
    rw [← modM.mul_smul]
    exact LeftModIdealPow.gen (hp.mul_left r)
  | add hx hy ihx ihy =>
    rw [modM.smul_add]
    exact LeftModIdealPow.add ihx ihy

theorem LeftModIdealPow.smul_ideal {R : Type u} {M : Type v} {rR : AssocRing R}
    {modM : LeftModule rR M} {J : TwoSidedIdeal rR} {k : Nat} {a : R} {x : M}
    (ha : J.mem a) (hx : LeftModIdealPow modM J k x) :
    LeftModIdealPow modM J (k + 1) (modM.smul a x) := by
  induction hx with
  | zero =>
    rw [modM.smul_zero]
    exact LeftModIdealPow.zero
  | @gen p m hp =>
    rw [← modM.mul_smul]
    exact LeftModIdealPow.gen (IdealProdMem.step_left ha hp)
  | add hx hy ihx ihy =>
    rw [modM.smul_add]
    exact LeftModIdealPow.add ihx ihy

theorem not_leftPrimitive_of_nonzero_nilpotent_ideal {R : Type u} {rR : AssocRing R}
    (J : TwoSidedIdeal rR) (hJne : ∃ a, J.mem a ∧ a ≠ rR.zero)
    (d : Nat) (hd : 1 ≤ d) (hnil : ∀ p, IdealProdMem J d p → p = rR.zero) :
    ¬ IsLeftPrimitive rR := by
  rintro ⟨M, modM, ⟨⟨r0, m0, hrm0⟩, hsimple⟩, hfaith⟩
  let N1 : LeftSubmodule modM := {
    mem := LeftModIdealPow modM J 1
    zero_mem := LeftModIdealPow.zero
    add_mem := fun hx hy => LeftModIdealPow.add hx hy
    neg_mem := fun hx => hx.neg
    smul_mem := fun r _ hx => hx.smul r
  }
  have hall1 : ∀ x : M, LeftModIdealPow modM J 1 x := by
    rcases hsimple N1 with htriv | hall
    · exfalso
      rcases hJne with ⟨a, haJ, hane⟩
      apply hane
      apply hfaith a
      intro x
      exact htriv (modM.smul a x) (LeftModIdealPow.gen (IdealProdMem.one haJ))
    · exact hall
  have hallk : ∀ k : Nat, 1 ≤ k → ∀ x : M, LeftModIdealPow modM J k x := by
    intro k hk
    induction k with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
    | succ k' ih =>
      cases k' with
      | zero => exact hall1
      | succ k'' =>
        intro x
        have hx1 : LeftModIdealPow modM J 1 x := hall1 x
        have ih' : ∀ y : M, LeftModIdealPow modM J (k'' + 1) y := ih (Nat.succ_le_succ (Nat.zero_le _))
        induction hx1 with
        | zero => exact LeftModIdealPow.zero
        | @gen p m hp =>
          cases hp with
          | one hpJ => exact LeftModIdealPow.smul_ideal hpJ (ih' m)
          | step _ _ => contradiction
        | add _ _ iha ihb => exact LeftModIdealPow.add iha ihb
  have hzero : ∀ x : M, x = modM.zero := by
    intro x
    have hxd : LeftModIdealPow modM J d x := hallk d hd x
    induction hxd with
    | zero => rfl
    | @gen p m hp =>
      rw [hnil p hp, modM.zero_smul]
    | add _ _ iha ihb =>
      rw [iha, ihb, modM.add_zero]
  exact hrm0 (hzero (modM.smul r0 m0))

-- ============================================================================
-- Section 3: Fields, Field Automorphisms, Finite Sums, and Dedekind's Lemma
-- ============================================================================

structure Field (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

namespace Field

variable {K : Type u} (fK : Field K)

def sub (a b : K) : K := fK.add a (fK.neg b)

theorem right_distrib (a b c : K) : fK.mul (fK.add a b) c = fK.add (fK.mul a c) (fK.mul b c) := by
  rw [fK.mul_comm, fK.left_distrib, fK.mul_comm c a, fK.mul_comm c b]

theorem add_right_neg (a : K) : fK.add a (fK.neg a) = fK.zero := by
  rw [fK.add_comm, fK.add_left_neg]

theorem add_left_cancel {a b c : K} (h : fK.add a b = fK.add a c) : b = c := by
  have h1 : fK.add (fK.neg a) (fK.add a b) = fK.add (fK.neg a) (fK.add a c) :=
    congrArg (fK.add (fK.neg a)) h
  rw [← fK.add_assoc, ← fK.add_assoc, fK.add_left_neg, fK.zero_add, fK.zero_add] at h1
  exact h1

theorem mul_zero (a : K) : fK.mul a fK.zero = fK.zero := by
  have h : fK.add (fK.mul a fK.zero) (fK.mul a fK.zero) = fK.add (fK.mul a fK.zero) fK.zero := by
    rw [← fK.left_distrib, fK.add_zero, fK.add_zero]
  exact fK.add_left_cancel h

theorem zero_mul (a : K) : fK.mul fK.zero a = fK.zero := by
  rw [fK.mul_comm, fK.mul_zero]

theorem neg_zero : fK.neg fK.zero = fK.zero := by
  have h : fK.add fK.zero (fK.neg fK.zero) = fK.add fK.zero fK.zero := by
    rw [fK.add_right_neg, fK.add_zero]
  exact fK.add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : K} (h : fK.add a b = fK.zero) : b = fK.neg a := by
  apply fK.add_left_cancel (a := a)
  rw [h, fK.add_right_neg]

theorem mul_neg (a b : K) : fK.mul a (fK.neg b) = fK.neg (fK.mul a b) := by
  apply fK.neg_eq_of_add_eq_zero
  rw [← fK.left_distrib, fK.add_right_neg, fK.mul_zero]

theorem neg_mul (a b : K) : fK.mul (fK.neg a) b = fK.neg (fK.mul a b) := by
  rw [fK.mul_comm, fK.mul_neg, fK.mul_comm]

theorem inv_mul_cancel (a : K) (ha : a ≠ fK.zero) : fK.mul (fK.inv a) a = fK.one := by
  rw [fK.mul_comm, fK.mul_inv_cancel a ha]

theorem mul_eq_zero {a b : K} (h : fK.mul a b = fK.zero) : a = fK.zero ∨ b = fK.zero := by
  by_cases ha : a = fK.zero
  · exact Or.inl ha
  · right
    have h1 : fK.mul (fK.inv a) (fK.mul a b) = fK.mul (fK.inv a) fK.zero :=
      congrArg (fK.mul (fK.inv a)) h
    rw [← fK.mul_assoc, fK.inv_mul_cancel a ha, fK.one_mul, fK.mul_zero] at h1
    exact h1

theorem sub_eq_zero_iff (a b : K) : fK.sub a b = fK.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : fK.add (fK.add a (fK.neg b)) b = fK.add fK.zero b := congrArg (fun x => fK.add x b) h
    rw [fK.add_assoc, fK.add_left_neg, fK.add_zero, fK.zero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact fK.add_right_neg b

/-- Finite sum `∑_{i=0}^{n-1} f i` in the field `K`. -/
def finSum (f : Nat → K) : Nat → K
  | 0 => fK.zero
  | n + 1 => fK.add (finSum f n) (f n)

theorem finSum_zero (f : Nat → K) : fK.finSum f 0 = fK.zero := rfl

theorem finSum_succ (f : Nat → K) (n : Nat) :
    fK.finSum f (n + 1) = fK.add (fK.finSum f n) (f n) := rfl

theorem finSum_congr {f g : Nat → K} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    fK.finSum f n = fK.finSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem finSum_eq_zero {f : Nat → K} {n : Nat} (h : ∀ i, i < n → f i = fK.zero) :
    fK.finSum f n = fK.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), fK.add_zero]

theorem finSum_add (f g : Nat → K) (n : Nat) :
    fK.finSum (fun i => fK.add (f i) (g i)) n = fK.add (fK.finSum f n) (fK.finSum g n) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, finSum_zero, fK.add_zero]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    rw [fK.add_assoc, ← fK.add_assoc (fK.finSum g n) (f n) (g n)]
    rw [fK.add_comm (fK.finSum g n) (f n)]
    rw [fK.add_assoc (f n) (fK.finSum g n) (g n), ← fK.add_assoc]

theorem finSum_neg (f : Nat → K) (n : Nat) :
    fK.finSum (fun i => fK.neg (f i)) n = fK.neg (fK.finSum f n) := by
  apply fK.neg_eq_of_add_eq_zero
  rw [← fK.finSum_add]
  apply fK.finSum_eq_zero
  intro i _
  exact fK.add_right_neg (f i)

theorem finSum_mul_left (c : K) (f : Nat → K) (n : Nat) :
    fK.mul c (fK.finSum f n) = fK.finSum (fun i => fK.mul c (f i)) n := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, fK.mul_zero]
  | succ n ih => rw [finSum_succ, finSum_succ, fK.left_distrib, ih]

theorem finSum_mul_right (f : Nat → K) (c : K) (n : Nat) :
    fK.mul (fK.finSum f n) c = fK.finSum (fun i => fK.mul (f i) c) n := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, fK.zero_mul]
  | succ n ih => rw [finSum_succ, finSum_succ, fK.right_distrib, ih]

theorem finSum_eq_of_zero_above {f : Nat → K} {m n : Nat} (hmn : m ≤ n)
    (hz : ∀ i, m ≤ i → i < n → f i = fK.zero) :
    fK.finSum f n = fK.finSum f m := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    rw [hm]
  | succ n ih =>
    by_cases hle : m ≤ n
    · rw [finSum_succ, hz n hle (Nat.lt_succ_self n), fK.add_zero]
      exact ih hle (fun i hmi hin => hz i hmi (Nat.lt_succ_of_lt hin))
    · have hm : m = n + 1 := Nat.le_antisymm hmn (Nat.gt_of_not_le hle)
      rw [hm]

theorem finSum_swap (f : Nat → Nat → K) (m n : Nat) :
    fK.finSum (fun i => fK.finSum (fun j => f i j) n) m =
    fK.finSum (fun j => fK.finSum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    rw [finSum_zero]
    symm
    apply fK.finSum_eq_zero
    intro j _
    rfl
  | succ m ih =>
    rw [finSum_succ, ih, ← fK.finSum_add]
    apply fK.finSum_congr
    intro j _
    rfl

theorem finSum_eq_single {f : Nat → K} {n k : Nat} (hk : k < n)
    (hz : ∀ i, i < n → i ≠ k → f i = fK.zero) :
    fK.finSum f n = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    rw [finSum_succ]
    by_cases hkn : k = n
    · subst hkn
      rw [fK.finSum_eq_zero (fun i hi => hz i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), fK.zero_add]
    · have hklt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
      rw [ih hklt (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne),
          hz n (Nat.lt_succ_self n) (Ne.symm hkn), fK.add_zero]

/-- Reindexing double triangular sum `∑_{i=0}^{n} ∑_{j=0}^{n-i} g i j = ∑_{s=0}^{n} ∑_{i=0}^{s} g i (s - i)`. -/
theorem finSum_tri_swap (g : Nat → Nat → K) (n : Nat) :
    fK.finSum (fun i => fK.finSum (fun j => g i j) (n + 1 - i)) (n + 1) =
    fK.finSum (fun s => fK.finSum (fun i => g i (s - i)) (s + 1)) (n + 1) := by
  have lhs_eq :
      fK.finSum (fun i => fK.finSum (fun j => g i j) (n + 1 - i)) (n + 1) =
      fK.finSum (fun i => fK.finSum (fun s => if i ≤ s then g i (s - i) else fK.zero) (n + 1)) (n + 1) := by
    apply fK.finSum_congr
    intro i hi
    -- Prove `∑_{j=0}^{n-i} g i j = ∑_{s=0}^{n} (if i ≤ s then g i (s-i) else 0)` by induction on `n + 1`
    have hshift : ∀ m : Nat, i ≤ m →
        fK.finSum (fun j => g i j) (m - i) =
        fK.finSum (fun s => if i ≤ s then g i (s - i) else fK.zero) m := by
      intro m him
      induction m with
      | zero =>
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero him
        subst hi0; rfl
      | succ m ihm =>
        by_cases hle : i ≤ m
        · have hsub : m + 1 - i = (m - i) + 1 := Nat.succ_sub hle
          rw [hsub, finSum_succ, finSum_succ, ihm hle]
          simp [hle]
        · have hmeq : i = m + 1 := Nat.le_antisymm him (Nat.gt_of_not_le hle)
          subst hmeq
          rw [Nat.sub_self, finSum_zero]
          symm
          apply fK.finSum_eq_zero
          intro s hs
          have hnot : ¬ (m + 1 ≤ s) := Nat.not_le_of_gt hs
          simp [hnot]
    exact hshift (n + 1) (Nat.le_of_lt hi)
  rw [lhs_eq, fK.finSum_swap]
  apply fK.finSum_congr
  intro s hs
  rw [fK.finSum_eq_of_zero_above (m := s + 1) (Nat.succ_le_of_lt hs)]
  · apply fK.finSum_congr
    intro i hi
    have hle : i ≤ s := Nat.le_of_lt_succ hi
    simp [hle]
  · intro i hi _
    have hnot : ¬ (i ≤ s) := Nat.not_le_of_gt hi
    simp [hnot]

end Field

structure FieldAut {K : Type u} (fK : Field K) where
  toFun : K → K
  invFun : K → K
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ a, toFun (invFun a) = a
  map_zero : toFun fK.zero = fK.zero
  map_one : toFun fK.one = fK.one
  map_add : ∀ a b, toFun (fK.add a b) = fK.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (fK.mul a b) = fK.mul (toFun a) (toFun b)

namespace FieldAut

variable {K : Type u} {fK : Field K} (σ : FieldAut fK)

theorem inv_map_zero : σ.invFun fK.zero = fK.zero := by
  have h : σ.invFun (σ.toFun fK.zero) = fK.zero := σ.left_inv fK.zero
  rw [σ.map_zero] at h
  exact h

theorem inv_map_one : σ.invFun fK.one = fK.one := by
  have h : σ.invFun (σ.toFun fK.one) = fK.one := σ.left_inv fK.one
  rw [σ.map_one] at h
  exact h

theorem inv_map_add (a b : K) : σ.invFun (fK.add a b) = fK.add (σ.invFun a) (σ.invFun b) := by
  have h : σ.toFun (fK.add (σ.invFun a) (σ.invFun b)) = fK.add a b := by
    rw [σ.map_add, σ.right_inv, σ.right_inv]
  rw [← h, σ.left_inv]

theorem inv_map_mul (a b : K) : σ.invFun (fK.mul a b) = fK.mul (σ.invFun a) (σ.invFun b) := by
  have h : σ.toFun (fK.mul (σ.invFun a) (σ.invFun b)) = fK.mul a b := by
    rw [σ.map_mul, σ.right_inv, σ.right_inv]
  rw [← h, σ.left_inv]

theorem map_neg (a : K) : σ.toFun (fK.neg a) = fK.neg (σ.toFun a) := by
  apply fK.neg_eq_of_add_eq_zero
  rw [← σ.map_add, fK.add_right_neg, σ.map_zero]

theorem map_finSum (f : Nat → K) (n : Nat) :
    σ.toFun (fK.finSum f n) = fK.finSum (fun i => σ.toFun (f i)) n := by
  induction n with
  | zero => exact σ.map_zero
  | succ n ih => rw [fK.finSum_succ, fK.finSum_succ, σ.map_add, ih]

theorem inv_map_finSum (f : Nat → K) (n : Nat) :
    σ.invFun (fK.finSum f n) = fK.finSum (fun i => σ.invFun (f i)) n := by
  induction n with
  | zero => exact σ.inv_map_zero
  | succ n ih => rw [fK.finSum_succ, fK.finSum_succ, σ.inv_map_add, ih]

def iter : Nat → K → K
  | 0, a => a
  | n + 1, a => σ.toFun (iter n a)

def invIter : Nat → K → K
  | 0, a => a
  | n + 1, a => σ.invFun (invIter n a)

theorem iter_zero (a : K) : σ.iter 0 a = a := rfl
theorem invIter_zero (a : K) : σ.invIter 0 a = a := rfl

theorem iter_add (m n : Nat) (a : K) : σ.iter (m + n) a = σ.iter m (σ.iter n a) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.succ_add]
    exact congrArg σ.toFun ih

theorem invIter_add (m n : Nat) (a : K) : σ.invIter (m + n) a = σ.invIter m (σ.invIter n a) := by
  induction m with
  | zero => simp [invIter]
  | succ m ih =>
    rw [Nat.succ_add]
    exact congrArg σ.invFun ih

theorem iter_invIter (n : Nat) (a : K) : σ.iter n (σ.invIter n a) = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    calc σ.iter (n + 1) (σ.invIter (n + 1) a)
      _ = σ.toFun (σ.iter n (σ.invFun (σ.invIter n a))) := rfl
      _ = σ.toFun (σ.iter n (σ.invIter (n + 1) a)) := rfl
      _ = σ.toFun (σ.iter n (σ.invIter n (σ.invFun a))) := by
            have h1 : σ.invIter (n + 1) a = σ.invIter n (σ.invFun a) := by
              rw [show n + 1 = n + 1 from rfl, σ.invIter_add n 1 a]; rfl
            rw [h1]
      _ = σ.toFun (σ.invFun a) := congrArg σ.toFun (ih (σ.invFun a))
      _ = a := σ.right_inv a

theorem invIter_iter (n : Nat) (a : K) : σ.invIter n (σ.iter n a) = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h1 : σ.iter (n + 1) a = σ.iter n (σ.toFun a) := by
      rw [σ.iter_add n 1 a]; rfl
    calc σ.invIter (n + 1) (σ.iter (n + 1) a)
      _ = σ.invFun (σ.invIter n (σ.iter n (σ.toFun a))) := by rw [h1]; rfl
      _ = σ.invFun (σ.toFun a) := congrArg σ.invFun (ih (σ.toFun a))
      _ = a := σ.left_inv a

theorem iter_map_zero (n : Nat) : σ.iter n fK.zero = fK.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, ih, σ.map_zero]

theorem iter_map_one (n : Nat) : σ.iter n fK.one = fK.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, ih, σ.map_one]

theorem iter_map_add (n : Nat) (a b : K) :
    σ.iter n (fK.add a b) = fK.add (σ.iter n a) (σ.iter n b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, ih, σ.map_add]

theorem iter_map_mul (n : Nat) (a b : K) :
    σ.iter n (fK.mul a b) = fK.mul (σ.iter n a) (σ.iter n b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, ih, σ.map_mul]

theorem iter_map_neg (n : Nat) (a : K) :
    σ.iter n (fK.neg a) = fK.neg (σ.iter n a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, ih, σ.map_neg]

theorem iter_map_finSum (n : Nat) (f : Nat → K) (m : Nat) :
    σ.iter n (fK.finSum f m) = fK.finSum (fun i => σ.iter n (f i)) m := by
  induction m with
  | zero => exact σ.iter_map_zero n
  | succ m ih => rw [fK.finSum_succ, fK.finSum_succ, σ.iter_map_add, ih]

theorem invIter_map_zero (n : Nat) : σ.invIter n fK.zero = fK.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [invIter, ih, σ.inv_map_zero]

theorem invIter_map_one (n : Nat) : σ.invIter n fK.one = fK.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp [invIter, ih, σ.inv_map_one]

theorem invIter_map_add (n : Nat) (a b : K) :
    σ.invIter n (fK.add a b) = fK.add (σ.invIter n a) (σ.invIter n b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [invIter, ih, σ.inv_map_add]

theorem invIter_map_mul (n : Nat) (a b : K) :
    σ.invIter n (fK.mul a b) = fK.mul (σ.invIter n a) (σ.invIter n b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [invIter, ih, σ.inv_map_mul]

theorem invIter_map_finSum (n : Nat) (f : Nat → K) (m : Nat) :
    σ.invIter n (fK.finSum f m) = fK.finSum (fun i => σ.invIter n (f i)) m := by
  induction m with
  | zero => exact σ.invIter_map_zero n
  | succ m ih => rw [fK.finSum_succ, fK.finSum_succ, σ.invIter_map_add, ih]

theorem iter_eq_zero_iff (n : Nat) (a : K) : σ.iter n a = fK.zero ↔ a = fK.zero := by
  constructor
  · intro h
    have h1 := congrArg (σ.invIter n) h
    rw [σ.invIter_iter, σ.invIter_map_zero] at h1
    exact h1
  · intro h; rw [h, σ.iter_map_zero]

theorem invIter_eq_zero_iff (n : Nat) (a : K) : σ.invIter n a = fK.zero ↔ a = fK.zero := by
  constructor
  · intro h
    have h1 := congrArg (σ.iter n) h
    rw [σ.iter_invIter, σ.iter_map_zero] at h1
    exact h1
  · intro h; rw [h, σ.invIter_map_zero]

/-- `σ` has infinite order: no positive power `σ^n` is the identity. -/
def HasInfiniteOrder : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ a : K, σ.iter n a ≠ a

theorem inv_hasInfiniteOrder (hinf : σ.HasInfiniteOrder) :
    ∀ n : Nat, 1 ≤ n → ∃ a : K, σ.invIter n a ≠ a := by
  intro n hn
  rcases hinf n hn with ⟨a, ha⟩
  refine ⟨σ.iter n a, ?_⟩
  rw [σ.invIter_iter]
  exact Ne.symm ha

theorem iter_ne_of_lt (hinf : σ.HasInfiniteOrder) {i j : Nat} (hij : i < j) :
    ∃ a : K, σ.iter i a ≠ σ.iter j a := by
  have hd : 1 ≤ j - i := Nat.sub_pos_of_lt hij
  rcases hinf (j - i) hd with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  intro heq
  apply ha
  have hsum : (j - i) + i = j := Nat.sub_add_cancel (Nat.le_of_lt hij)
  have h1 : σ.iter i (σ.iter (j - i) a) = σ.iter i a := by
    rw [← σ.iter_add, Nat.add_comm i (j - i), hsum, ← heq]
  have h2 := congrArg (σ.invIter i) h1
  rw [σ.invIter_iter, σ.invIter_iter] at h2
  exact h2

theorem invIter_ne_of_lt (hinf : σ.HasInfiniteOrder) {i j : Nat} (hij : i < j) :
    ∃ a : K, σ.invIter i a ≠ σ.invIter j a := by
  have hd : 1 ≤ j - i := Nat.sub_pos_of_lt hij
  rcases σ.inv_hasInfiniteOrder hinf (j - i) hd with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  intro heq
  apply ha
  have hsum : (j - i) + i = j := Nat.sub_add_cancel (Nat.le_of_lt hij)
  have h1 : σ.invIter i (σ.invIter (j - i) a) = σ.invIter i a := by
    rw [← σ.invIter_add, Nat.add_comm i (j - i), hsum, ← heq]
  have h2 := congrArg (σ.iter i) h1
  rw [σ.iter_invIter, σ.iter_invIter] at h2
  exact h2

/-- Dedekind's lemma for distinct powers `σ^0, ..., σ^(n-1)`. -/
theorem dedekind_iter (hinf : σ.HasInfiniteOrder) :
    ∀ n : Nat, ∀ c : Nat → K,
      (∀ v : K, fK.finSum (fun j => fK.mul (c j) (σ.iter j v)) n = fK.zero) →
      ∀ j, j < n → c j = fK.zero := by
  intro n
  induction n with
  | zero =>
    intro _ _ j hj
    exact False.elim (Nat.not_lt_zero j hj)
  | succ n ih =>
    intro c hrel
    have hcoeff_lt : ∀ j, j < n → c j = fK.zero := by
      intro j hj
      rcases σ.iter_ne_of_lt hinf hj with ⟨a, ha⟩
      -- For all v, ∑_{i=0}^{n-1} c_i (σ^i(a) - σ^n(a)) σ^i(v) = 0
      have hsub_rel : ∀ v : K,
          fK.finSum (fun i => fK.mul (fK.mul (c i) (fK.sub (σ.iter i a) (σ.iter n a))) (σ.iter i v)) n =
          fK.zero := by
        intro v
        have h1 := hrel (fK.mul a v)
        have h2 := congrArg (fK.mul (σ.iter n a)) (hrel v)
        rw [fK.mul_zero] at h2
        have hdiff : fK.sub
            (fK.finSum (fun i => fK.mul (c i) (σ.iter i (fK.mul a v))) (n + 1))
            (fK.mul (σ.iter n a) (fK.finSum (fun i => fK.mul (c i) (σ.iter i v)) (n + 1))) = fK.zero := by
          rw [h1, h2]
          exact fK.add_right_neg fK.zero
        rw [fK.finSum_mul_left] at hdiff
        unfold Field.sub at hdiff
        rw [← fK.finSum_neg, ← fK.finSum_add] at hdiff
        rw [fK.finSum_succ] at hdiff
        have hlast : fK.add (fK.mul (c n) (σ.iter n (fK.mul a v)))
            (fK.neg (fK.mul (σ.iter n a) (fK.mul (c n) (σ.iter n v)))) = fK.zero := by
          rw [σ.iter_map_mul, fK.mul_comm (σ.iter n a) (fK.mul (c n) (σ.iter n v)),
              fK.mul_assoc, fK.mul_comm (σ.iter n v) (σ.iter n a)]
          exact fK.add_right_neg _
        rw [hlast, fK.add_zero] at hdiff
        rw [← hdiff]
        apply fK.finSum_congr
        intro i _
        unfold Field.sub
        rw [fK.left_distrib, fK.right_distrib, σ.iter_map_mul]
        rw [fK.mul_assoc (c i) (σ.iter i a) (σ.iter i v)]
        rw [fK.mul_neg, fK.neg_mul, fK.mul_assoc (c i) (σ.iter n a) (σ.iter i v)]
        rw [fK.mul_comm (σ.iter n a) (fK.mul (c i) (σ.iter i v)),
            fK.mul_assoc (c i) (σ.iter i v) (σ.iter n a),
            fK.mul_comm (σ.iter i v) (σ.iter n a)]
      have hzero_j := ih (fun i => fK.mul (c i) (fK.sub (σ.iter i a) (σ.iter n a))) hsub_rel j hj
      rcases fK.mul_eq_zero hzero_j with hc | hdiff0
      · exact hc
      · exfalso
        exact ha ((fK.sub_eq_zero_iff _ _).mp hdiff0)
    intro j hj
    by_cases hjn : j < n
    · exact hcoeff_lt j hjn
    · have hjeq : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hjn)
      rw [hjeq]
      have h1 := hrel fK.one
      rw [fK.finSum_succ] at h1
      have hprev : fK.finSum (fun i => fK.mul (c i) (σ.iter i fK.one)) n = fK.zero := by
        apply fK.finSum_eq_zero
        intro i hi
        rw [hcoeff_lt i hi, fK.zero_mul]
      rw [hprev, fK.zero_add, σ.iter_map_one, fK.mul_one] at h1
      exact h1

/-- Dedekind's lemma for distinct inverse powers `σ^0, σ^(-1), ..., σ^(-(n-1))`. -/
theorem dedekind_invIter (hinf : σ.HasInfiniteOrder) :
    ∀ n : Nat, ∀ c : Nat → K,
      (∀ v : K, fK.finSum (fun j => fK.mul (σ.invIter j v) (c j)) n = fK.zero) →
      ∀ j, j < n → c j = fK.zero := by
  let σInv : FieldAut fK := {
    toFun := σ.invFun
    invFun := σ.toFun
    left_inv := σ.right_inv
    right_inv := σ.left_inv
    map_zero := σ.inv_map_zero
    map_one := σ.inv_map_one
    map_add := σ.inv_map_add
    map_mul := σ.inv_map_mul
  }
  have hiter : ∀ k a, σInv.iter k a = σ.invIter k a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg σ.invFun ih
  have hinfInv : σInv.HasInfiniteOrder := by
    intro n hn
    rcases σ.inv_hasInfiniteOrder hinf n hn with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [hiter]
    exact ha
  intro n c hrel
  apply σInv.dedekind_iter hinfInv n c
  intro v
  rw [← hrel v]
  apply fK.finSum_congr
  intro j _
  rw [hiter, fK.mul_comm]

end FieldAut

-- ============================================================================
-- Section 4: Skew Polynomial Ring K[x; sigma]
-- ============================================================================

structure SkewPoly {K : Type u} (fK : Field K) where
  coeff : Nat → K
  bound : ∃ N : Nat, ∀ k, N ≤ k → coeff k = fK.zero

namespace SkewPoly

variable {K : Type u} {fK : Field K} (σ : FieldAut fK)

theorem ext {f g : SkewPoly fK} (h : ∀ k, f.coeff k = g.coeff k) : f = g := by
  cases f; cases g
  congr
  funext k
  exact h k

def zero : SkewPoly fK where
  coeff _ := fK.zero
  bound := ⟨0, fun _ _ => rfl⟩

def const (a : K) : SkewPoly fK where
  coeff k := if k = 0 then a else fK.zero
  bound := ⟨1, fun k hk => by
    have hne : k ≠ 0 := Nat.ne_of_gt hk
    simp [hne]⟩

def one : SkewPoly fK := const fK.one

def xPow (d : Nat) : SkewPoly fK where
  coeff k := if k = d then fK.one else fK.zero
  bound := ⟨d + 1, fun k hk => by
    have hne : k ≠ d := Nat.ne_of_gt hk
    simp [hne]⟩

def xVar : SkewPoly fK := xPow 1

def add (f g : SkewPoly fK) : SkewPoly fK where
  coeff k := fK.add (f.coeff k) (g.coeff k)
  bound := by
    rcases f.bound with ⟨Nf, hNf⟩
    rcases g.bound with ⟨Ng, hNg⟩
    refine ⟨max Nf Ng, fun k hk => ?_⟩
    rw [hNf k (Nat.le_trans (Nat.le_max_left _ _) hk),
        hNg k (Nat.le_trans (Nat.le_max_right _ _) hk), fK.add_zero]

def neg (f : SkewPoly fK) : SkewPoly fK where
  coeff k := fK.neg (f.coeff k)
  bound := by
    rcases f.bound with ⟨Nf, hNf⟩
    refine ⟨Nf, fun k hk => ?_⟩
    rw [hNf k hk, fK.neg_zero]

/-- Twisted multiplication: `(f * g)_n = ∑_{i=0}^{n} f_i * σ^i(g_{n-i})`. -/
def mul (f g : SkewPoly fK) : SkewPoly fK where
  coeff n := fK.finSum (fun i => fK.mul (f.coeff i) (σ.iter i (g.coeff (n - i)))) (n + 1)
  bound := by
    rcases f.bound with ⟨Nf, hNf⟩
    rcases g.bound with ⟨Ng, hNg⟩
    refine ⟨Nf + Ng, fun n hn => ?_⟩
    apply fK.finSum_eq_zero
    intro i hi
    by_cases hfi : Nf ≤ i
    · rw [hNf i hfi, fK.zero_mul]
    · have hilt : i < Nf := Nat.lt_of_not_le hfi
      have hge : Ng ≤ n - i := by omega
      rw [hNg (n - i) hge, σ.iter_map_zero, fK.mul_zero]

theorem add_assoc (f g h : SkewPoly fK) : add (add f g) h = add f (add g h) := by
  apply ext; intro k; exact fK.add_assoc _ _ _

theorem zero_add (f : SkewPoly fK) : add zero f = f := by
  apply ext; intro k; exact fK.zero_add _

theorem add_zero (f : SkewPoly fK) : add f zero = f := by
  apply ext; intro k; exact fK.add_zero _

theorem add_left_neg (f : SkewPoly fK) : add (neg f) f = zero := by
  apply ext; intro k; exact fK.add_left_neg _

theorem add_comm (f g : SkewPoly fK) : add f g = add g f := by
  apply ext; intro k; exact fK.add_comm _ _

theorem left_distrib (f g h : SkewPoly fK) :
    mul σ f (add g h) = add (mul σ f g) (mul σ f h) := by
  apply ext; intro n
  simp only [mul, add]
  rw [← fK.finSum_add]
  apply fK.finSum_congr
  intro i _
  rw [σ.iter_map_add, fK.left_distrib]

theorem right_distrib (f g h : SkewPoly fK) :
    mul σ (add f g) h = add (mul σ f h) (mul σ g h) := by
  apply ext; intro n
  simp only [mul, add]
  rw [← fK.finSum_add]
  apply fK.finSum_congr
  intro i _
  rw [fK.right_distrib]

theorem mul_assoc (f g h : SkewPoly fK) :
    mul σ (mul σ f g) h = mul σ f (mul σ g h) := by
  apply ext; intro n
  simp only [mul]
  -- LHS: ∑_{s=0}^{n} (∑_{i=0}^{s} f_i σ^i(g_{s-i})) σ^s(h_{n-s})
  -- RHS: ∑_{i=0}^{n} f_i σ^i(∑_{j=0}^{n-i} g_j σ^j(h_{n-i-j}))
  have hLHS :
      fK.finSum (fun s => fK.mul (fK.finSum (fun i => fK.mul (f.coeff i) (σ.iter i (g.coeff (s - i)))) (s + 1))
        (σ.iter s (h.coeff (n - s)))) (n + 1) =
      fK.finSum (fun s => fK.finSum (fun i =>
        fK.mul (f.coeff i) (fK.mul (σ.iter i (g.coeff (s - i))) (σ.iter i (σ.iter (s - i) (h.coeff (n - i - (s - i))))))) (s + 1)) (n + 1) := by
    apply fK.finSum_congr
    intro s hs
    rw [fK.finSum_mul_right]
    apply fK.finSum_congr
    intro i hi
    have his : i ≤ s := Nat.le_of_lt_succ hi
    rw [fK.mul_assoc, ← σ.iter_add, Nat.add_sub_of_le his]
    have hns : n - i - (s - i) = n - s := by omega
    rw [hns]
  have hRHS :
      fK.finSum (fun i => fK.mul (f.coeff i) (σ.iter i (fK.finSum (fun j => fK.mul (g.coeff j) (σ.iter j (h.coeff (n - i - j)))) (n - i + 1)))) (n + 1) =
      fK.finSum (fun i => fK.finSum (fun j =>
        fK.mul (f.coeff i) (fK.mul (σ.iter i (g.coeff j)) (σ.iter i (σ.iter j (h.coeff (n - i - j)))))) (n + 1 - i)) (n + 1) := by
    apply fK.finSum_congr
    intro i hi
    have hin : i ≤ n := Nat.le_of_lt_succ hi
    have hsub : n - i + 1 = n + 1 - i := by omega
    rw [hsub, σ.iter_map_finSum, fK.finSum_mul_left]
    apply fK.finSum_congr
    intro j _
    rw [σ.iter_map_mul]
  rw [hLHS, hRHS, fK.finSum_tri_swap]

def ring : AssocRing (SkewPoly fK) where
  zero := zero
  add := add
  neg := neg
  mul := mul σ
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := add_left_neg
  add_comm := add_comm
  mul_assoc := mul_assoc σ
  left_distrib := left_distrib σ
  right_distrib := right_distrib σ

theorem mul_const_left (a : K) (f : SkewPoly fK) (k : Nat) :
    (mul σ (const a) f).coeff k = fK.mul a (f.coeff k) := by
  simp only [mul]
  rw [fK.finSum_eq_single (k := 0) (Nat.zero_lt_succ k)]
  · simp [const, FieldAut.iter_zero]
  · intro i _ hi0
    simp [const, hi0, fK.zero_mul]

theorem mul_const_right (f : SkewPoly fK) (a : K) (k : Nat) :
    (mul σ f (const a)).coeff k = fK.mul (f.coeff k) (σ.iter k a) := by
  simp only [mul]
  rw [fK.finSum_eq_single (k := k) (Nat.lt_succ_self k)]
  · simp [const]
  · intro i hi hik
    have hne : k - i ≠ 0 := by omega
    simp [const, hne, σ.iter_map_zero, fK.mul_zero]

theorem mul_xPow_right (f : SkewPoly fK) (d k : Nat) :
    (mul σ f (xPow d)).coeff k = if d ≤ k then f.coeff (k - d) else fK.zero := by
  simp only [mul]
  by_cases hdk : d ≤ k
  · simp only [hdk, ite_true]
    rw [fK.finSum_eq_single (k := k - d) (by omega)]
    · have hsub : k - (k - d) = d := by omega
      simp [xPow, hsub, σ.iter_map_one, fK.mul_one]
    · intro i hi hne
      have hsubne : k - i ≠ d := by omega
      simp [xPow, hsubne, σ.iter_map_zero, fK.mul_zero]
  · simp only [hdk, ite_false]
    apply fK.finSum_eq_zero
    intro i hi
    have hsubne : k - i ≠ d := by omega
    simp [xPow, hsubne, σ.iter_map_zero, fK.mul_zero]

theorem xVar_ne_zero : (xVar (fK := fK)) ≠ zero := by
  intro h
  have h1 := congrArg (fun p => p.coeff 1) h
  simp [xVar, xPow, zero] at h1
  exact fK.one_ne_zero h1

-- ============================================================================
-- Section 4a: Right and Left Primitivity of K[x; sigma]
-- ============================================================================

/-- Right action of `K[x; σ]` on `K`: `v · (∑ c_j x^j) = ∑ σ^(-j)(v * c_j)`. -/
noncomputable def rightAction (v : K) (f : SkewPoly fK) : K :=
  fK.finSum (fun j => σ.invIter j (fK.mul v (f.coeff j))) (Classical.choose f.bound)

theorem rightAction_eq_of_bound (v : K) (f : SkewPoly fK) {N : Nat}
    (hN : ∀ k, N ≤ k → f.coeff k = fK.zero) :
    rightAction σ v f = fK.finSum (fun j => σ.invIter j (fK.mul v (f.coeff j))) N := by
  unfold rightAction
  let M := Classical.choose f.bound
  have hM : ∀ k, M ≤ k → f.coeff k = fK.zero := Classical.choose_spec f.bound
  change fK.finSum (fun j => σ.invIter j (fK.mul v (f.coeff j))) M = _
  by_cases hMN : M ≤ N
  · symm
    exact fK.finSum_eq_of_zero_above hMN (fun i hi _ => by
      rw [hM i hi, fK.mul_zero, σ.invIter_map_zero])
  · have hNM : N ≤ M := Nat.le_of_not_le hMN
    exact fK.finSum_eq_of_zero_above hNM (fun i hi _ => by
      rw [hN i hi, fK.mul_zero, σ.invIter_map_zero])

noncomputable def rightMod : RightModule (ring σ) K where
  zero := fK.zero
  add := fK.add
  neg := fK.neg
  smul := rightAction σ
  add_assoc := fK.add_assoc
  zero_add := fK.zero_add
  add_zero := fK.add_zero
  add_left_neg := fK.add_left_neg
  add_comm := fK.add_comm
  smul_add := fun v f g => by
    rcases f.bound with ⟨Nf, hNf⟩
    rcases g.bound with ⟨Ng, hNg⟩
    let N := max Nf Ng
    have hNf' : ∀ k, N ≤ k → f.coeff k = fK.zero := fun k hk => hNf k (Nat.le_trans (Nat.le_max_left _ _) hk)
    have hNg' : ∀ k, N ≤ k → g.coeff k = fK.zero := fun k hk => hNg k (Nat.le_trans (Nat.le_max_right _ _) hk)
    have hNfg : ∀ k, N ≤ k → (add f g).coeff k = fK.zero := fun k hk => by
      simp [add, hNf' k hk, hNg' k hk, fK.add_zero]
    change rightAction σ v (add f g) = fK.add (rightAction σ v f) (rightAction σ v g)
    rw [rightAction_eq_of_bound σ v (add f g) hNfg,
        rightAction_eq_of_bound σ v f hNf',
        rightAction_eq_of_bound σ v g hNg', ← fK.finSum_add]
    apply fK.finSum_congr
    intro j _
    simp [add, fK.left_distrib, σ.invIter_map_add]
  add_smul := fun u v f => by
    rcases f.bound with ⟨N, hN⟩
    rw [rightAction_eq_of_bound σ (fK.add u v) f hN,
        rightAction_eq_of_bound σ u f hN,
        rightAction_eq_of_bound σ v f hN, ← fK.finSum_add]
    apply fK.finSum_congr
    intro j _
    rw [fK.right_distrib, σ.invIter_map_add]
  smul_mul := fun v f g => by
    rcases f.bound with ⟨Nf, hNf⟩
    rcases g.bound with ⟨Ng, hNg⟩
    have hfg : ∀ k, Nf + Ng + 1 ≤ k → (mul σ f g).coeff k = fK.zero := by
      intro k hk
      simp only [mul]
      apply fK.finSum_eq_zero
      intro i _
      by_cases hfi : Nf ≤ i
      · rw [hNf i hfi, fK.zero_mul]
      · have hge : Ng ≤ k - i := by omega
        rw [hNg (k - i) hge, σ.iter_map_zero, fK.mul_zero]
    change rightAction σ v (mul σ f g) = rightAction σ (rightAction σ v f) g
    rw [rightAction_eq_of_bound σ v (mul σ f g) hfg,
        rightAction_eq_of_bound σ v f hNf,
        rightAction_eq_of_bound σ _ g hNg]
    -- Expand RHS: ∑_{j=0}^{Ng-1} σ^(-j)( (∑_{i=0}^{Nf-1} σ^(-i)(v * f_i)) * g_j )
    --           = ∑_{j=0}^{Ng-1} ∑_{i=0}^{Nf-1} σ^(-(i+j))(v * f_i * σ^i(g_j))
    have hRHS :
        fK.finSum (fun j => σ.invIter j (fK.mul (fK.finSum (fun i => σ.invIter i (fK.mul v (f.coeff i))) Nf) (g.coeff j))) Ng =
        fK.finSum (fun j => fK.finSum (fun i =>
          σ.invIter (i + j) (fK.mul v (fK.mul (f.coeff i) (σ.iter i (g.coeff j))))) Nf) Ng := by
      apply fK.finSum_congr
      intro j _
      rw [fK.finSum_mul_right, σ.invIter_map_finSum]
      apply fK.finSum_congr
      intro i _
      have hinv : σ.invIter (i + j) (σ.iter i (g.coeff j)) = σ.invIter j (g.coeff j) := by
        rw [Nat.add_comm i j, σ.invIter_add j i, σ.invIter_iter]
      rw [σ.invIter_map_mul, ← σ.invIter_add, Nat.add_comm j i]
      rw [σ.invIter_map_mul, σ.invIter_map_mul, σ.invIter_map_mul, hinv, fK.mul_assoc]
    -- Expand LHS: ∑_{s=0}^{Nf+Ng} ∑_{i=0}^{s} σ^(-s)(v * f_i * σ^i(g_{s-i}))
    --           = ∑_{i=0}^{Nf+Ng} ∑_{j=0}^{Nf+Ng-i} σ^(-(i+j))(v * f_i * σ^i(g_j))
    have hLHS :
        fK.finSum (fun s => σ.invIter s (fK.mul v ((mul σ f g).coeff s))) (Nf + Ng + 1) =
        fK.finSum (fun s => fK.finSum (fun i =>
          σ.invIter s (fK.mul v (fK.mul (f.coeff i) (σ.iter i (g.coeff (s - i)))))) (s + 1)) (Nf + Ng + 1) := by
      apply fK.finSum_congr
      intro s _
      simp only [mul]
      rw [fK.finSum_mul_left, σ.invIter_map_finSum]
    rw [hLHS, hRHS]
    -- Apply finSum_tri_swap on `Nf + Ng`
    have htri := fK.finSum_tri_swap (fun i j =>
      σ.invIter (i + j) (fK.mul v (fK.mul (f.coeff i) (σ.iter i (g.coeff j))))) (Nf + Ng)
    have hLHS2 :
        fK.finSum (fun s => fK.finSum (fun i =>
          σ.invIter s (fK.mul v (fK.mul (f.coeff i) (σ.iter i (g.coeff (s - i)))))) (s + 1)) (Nf + Ng + 1) =
        fK.finSum (fun s => fK.finSum (fun i =>
          σ.invIter (i + (s - i)) (fK.mul v (fK.mul (f.coeff i) (σ.iter i (g.coeff (s - i)))))) (s + 1)) (Nf + Ng + 1) := by
      apply fK.finSum_congr; intro s _
      apply fK.finSum_congr; intro i hi
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ hi)]
    rw [hLHS2, ← htri]
    -- Truncate outer sum from `Nf + Ng + 1` to `Nf`
    rw [fK.finSum_eq_of_zero_above (m := Nf) (by omega)]
    · -- For each `i < Nf`, truncate inner sum from `Nf + Ng + 1 - i` to `Ng`
      have hinner :
          fK.finSum (fun i => fK.finSum (fun j =>
            σ.invIter (i + j) (fK.mul v (fK.mul (f.coeff i) (σ.iter i (g.coeff j))))) (Nf + Ng + 1 - i)) Nf =
          fK.finSum (fun i => fK.finSum (fun j =>
            σ.invIter (i + j) (fK.mul v (fK.mul (f.coeff i) (σ.iter i (g.coeff j))))) Ng) Nf := by
        apply fK.finSum_congr
        intro i hi
        exact fK.finSum_eq_of_zero_above (by omega) (fun j hj _ => by
          rw [hNg j hj, σ.iter_map_zero, fK.mul_zero, fK.mul_zero, σ.invIter_map_zero])
      rw [hinner, fK.finSum_swap]
    · intro i hi _
      apply fK.finSum_eq_zero
      intro j _
      rw [hNf i hi, fK.zero_mul, fK.mul_zero, σ.invIter_map_zero]

theorem rightAction_const (v a : K) : rightAction σ v (const a) = fK.mul v a := by
  have hb : ∀ k, 1 ≤ k → (const (fK := fK) a).coeff k = fK.zero := fun k hk => by
    have hne : k ≠ 0 := Nat.ne_of_gt hk
    simp [const, hne]
  rw [rightAction_eq_of_bound σ v (const a) hb]
  simp [Field.finSum, fK.zero_add, const, FieldAut.invIter_zero]

theorem isRightPrimitive (hinf : σ.HasInfiniteOrder) : IsRightPrimitive (ring σ) := by
  refine ⟨K, rightMod σ, ?_, ?_⟩
  · constructor
    · refine ⟨fK.one, one, ?_⟩
      change rightAction σ fK.one (const fK.one) ≠ fK.zero
      rw [rightAction_const, fK.one_mul]
      exact fK.one_ne_zero
    · intro N
      by_cases hne : ∃ w : K, N.mem w ∧ w ≠ fK.zero
      · right
        rcases hne with ⟨w, hwN, hw0⟩
        intro u
        have hsmul := N.smul_mem (const (fK.mul (fK.inv w) u)) hwN
        change N.mem (rightAction σ w (const (fK.mul (fK.inv w) u))) at hsmul
        rw [rightAction_const, ← fK.mul_assoc, fK.mul_inv_cancel w hw0, fK.one_mul] at hsmul
        exact hsmul
      · left
        intro w hw
        exact Classical.byContradiction (fun hw0 => hne ⟨w, hw, hw0⟩)
  · intro f hf
    rcases f.bound with ⟨N, hN⟩
    have hrel : ∀ v : K, fK.finSum (fun j => fK.mul (σ.invIter j v) (σ.invIter j (f.coeff j))) N = fK.zero := by
      intro v
      have hv := hf v
      change rightAction σ v f = fK.zero at hv
      rw [rightAction_eq_of_bound σ v f hN] at hv
      rw [← hv]
      apply fK.finSum_congr
      intro j _
      rw [σ.invIter_map_mul]
    have hzero := σ.dedekind_invIter hinf N (fun j => σ.invIter j (f.coeff j)) hrel
    apply ext
    intro k
    by_cases hk : k < N
    · exact (σ.invIter_eq_zero_iff k (f.coeff k)).mp (hzero k hk)
    · exact hN k (Nat.le_of_not_lt hk)

/-- Left action of `K[x; σ]` on `K`: `(∑ c_j x^j) · v = ∑ c_j * σ^j(v)`. -/
noncomputable def leftAction (f : SkewPoly fK) (v : K) : K :=
  fK.finSum (fun j => fK.mul (f.coeff j) (σ.iter j v)) (Classical.choose f.bound)

theorem leftAction_eq_of_bound (f : SkewPoly fK) (v : K) {N : Nat}
    (hN : ∀ k, N ≤ k → f.coeff k = fK.zero) :
    leftAction σ f v = fK.finSum (fun j => fK.mul (f.coeff j) (σ.iter j v)) N := by
  unfold leftAction
  let M := Classical.choose f.bound
  have hM : ∀ k, M ≤ k → f.coeff k = fK.zero := Classical.choose_spec f.bound
  change fK.finSum (fun j => fK.mul (f.coeff j) (σ.iter j v)) M = _
  by_cases hMN : M ≤ N
  · symm
    exact fK.finSum_eq_of_zero_above hMN (fun i hi _ => by rw [hM i hi, fK.zero_mul])
  · exact fK.finSum_eq_of_zero_above (Nat.le_of_not_le hMN) (fun i hi _ => by rw [hN i hi, fK.zero_mul])

noncomputable def leftMod : LeftModule (ring σ) K where
  zero := fK.zero
  add := fK.add
  neg := fK.neg
  smul := leftAction σ
  add_assoc := fK.add_assoc
  zero_add := fK.zero_add
  add_zero := fK.add_zero
  add_left_neg := fK.add_left_neg
  add_comm := fK.add_comm
  add_smul := fun f g v => by
    rcases f.bound with ⟨Nf, hNf⟩
    rcases g.bound with ⟨Ng, hNg⟩
    let N := max Nf Ng
    have hNf' : ∀ k, N ≤ k → f.coeff k = fK.zero := fun k hk => hNf k (Nat.le_trans (Nat.le_max_left _ _) hk)
    have hNg' : ∀ k, N ≤ k → g.coeff k = fK.zero := fun k hk => hNg k (Nat.le_trans (Nat.le_max_right _ _) hk)
    have hNfg : ∀ k, N ≤ k → (add f g).coeff k = fK.zero := fun k hk => by
      simp [add, hNf' k hk, hNg' k hk, fK.add_zero]
    change leftAction σ (add f g) v = fK.add (leftAction σ f v) (leftAction σ g v)
    rw [leftAction_eq_of_bound σ (add f g) v hNfg,
        leftAction_eq_of_bound σ f v hNf',
        leftAction_eq_of_bound σ g v hNg', ← fK.finSum_add]
    apply fK.finSum_congr; intro j _
    simp [add, fK.right_distrib]
  smul_add := fun f u v => by
    rcases f.bound with ⟨N, hN⟩
    rw [leftAction_eq_of_bound σ f (fK.add u v) hN,
        leftAction_eq_of_bound σ f u hN,
        leftAction_eq_of_bound σ f v hN, ← fK.finSum_add]
    apply fK.finSum_congr; intro j _
    rw [σ.iter_map_add, fK.left_distrib]
  mul_smul := fun f g v => by
    rcases f.bound with ⟨Nf, hNf⟩
    rcases g.bound with ⟨Ng, hNg⟩
    have hfg : ∀ k, Nf + Ng + 1 ≤ k → (mul σ f g).coeff k = fK.zero := by
      intro k hk
      simp only [mul]
      apply fK.finSum_eq_zero; intro i _
      by_cases hfi : Nf ≤ i
      · rw [hNf i hfi, fK.zero_mul]
      · have hge : Ng ≤ k - i := by omega
        rw [hNg (k - i) hge, σ.iter_map_zero, fK.mul_zero]
    change leftAction σ (mul σ f g) v = leftAction σ f (leftAction σ g v)
    rw [leftAction_eq_of_bound σ (mul σ f g) v hfg,
        leftAction_eq_of_bound σ g v hNg,
        leftAction_eq_of_bound σ f _ hNf]
    have hRHS :
        fK.finSum (fun i => fK.mul (f.coeff i) (σ.iter i (fK.finSum (fun j => fK.mul (g.coeff j) (σ.iter j v)) Ng))) Nf =
        fK.finSum (fun i => fK.finSum (fun j =>
          fK.mul (f.coeff i) (fK.mul (σ.iter i (g.coeff j)) (σ.iter (i + j) v))) Ng) Nf := by
      apply fK.finSum_congr; intro i _
      rw [σ.iter_map_finSum, fK.finSum_mul_left]
      apply fK.finSum_congr; intro j _
      rw [σ.iter_map_mul, ← σ.iter_add]
    have hLHS :
        fK.finSum (fun s => fK.mul ((mul σ f g).coeff s) (σ.iter s v)) (Nf + Ng + 1) =
        fK.finSum (fun s => fK.finSum (fun i =>
          fK.mul (f.coeff i) (fK.mul (σ.iter i (g.coeff (s - i))) (σ.iter (i + (s - i)) v))) (s + 1)) (Nf + Ng + 1) := by
      apply fK.finSum_congr; intro s _
      simp only [mul]
      rw [fK.finSum_mul_right]
      apply fK.finSum_congr; intro i hi
      rw [fK.mul_assoc, Nat.add_sub_of_le (Nat.le_of_lt_succ hi)]
    rw [hLHS, hRHS]
    have htri := fK.finSum_tri_swap (fun i j =>
      fK.mul (f.coeff i) (fK.mul (σ.iter i (g.coeff j)) (σ.iter (i + j) v))) (Nf + Ng)
    rw [← htri]
    rw [fK.finSum_eq_of_zero_above (m := Nf) (by omega)]
    · apply fK.finSum_congr; intro i hi
      exact fK.finSum_eq_of_zero_above (by omega) (fun j hj _ => by
        rw [hNg j hj, σ.iter_map_zero, fK.zero_mul, fK.mul_zero])
    · intro i hi _
      apply fK.finSum_eq_zero; intro j _
      rw [hNf i hi, fK.zero_mul]

theorem leftAction_const (a v : K) : leftAction σ (const a) v = fK.mul a v := by
  have hb : ∀ k, 1 ≤ k → (const (fK := fK) a).coeff k = fK.zero := fun k hk => by
    have hne : k ≠ 0 := Nat.ne_of_gt hk
    simp [const, hne]
  rw [leftAction_eq_of_bound σ (const a) v hb]
  simp [Field.finSum, fK.zero_add, const, FieldAut.iter_zero]

theorem isLeftPrimitive (hinf : σ.HasInfiniteOrder) : IsLeftPrimitive (ring σ) := by
  refine ⟨K, leftMod σ, ?_, ?_⟩
  · constructor
    · refine ⟨one, fK.one, ?_⟩
      change leftAction σ (const fK.one) fK.one ≠ fK.zero
      rw [leftAction_const, fK.one_mul]
      exact fK.one_ne_zero
    · intro N
      by_cases hne : ∃ w : K, N.mem w ∧ w ≠ fK.zero
      · right
        rcases hne with ⟨w, hwN, hw0⟩
        intro u
        have hsmul := N.smul_mem (const (fK.mul u (fK.inv w))) hwN
        change N.mem (leftAction σ (const (fK.mul u (fK.inv w))) w) at hsmul
        rw [leftAction_const, fK.mul_assoc, fK.inv_mul_cancel w hw0, fK.mul_one] at hsmul
        exact hsmul
      · left
        intro w hw
        exact Classical.byContradiction (fun hw0 => hne ⟨w, hw, hw0⟩)
  · intro f hf
    rcases f.bound with ⟨N, hN⟩
    have hrel : ∀ v : K, fK.finSum (fun j => fK.mul (f.coeff j) (σ.iter j v)) N = fK.zero := by
      intro v
      have hv := hf v
      change leftAction σ f v = fK.zero at hv
      rw [leftAction_eq_of_bound σ f v hN] at hv
      exact hv
    have hzero := σ.dedekind_iter hinf N f.coeff hrel
    apply ext
    intro k
    by_cases hk : k < N
    · exact hzero k hk
    · exact hN k (Nat.le_of_not_lt hk)

-- ============================================================================
-- Section 4b: Complete Ideal Classification of K[x; sigma]
-- ============================================================================

/-- The two-sided ideal `(x^d)` consists of polynomials with `coeff k = 0` for `k < d`. -/
def xPowIdeal (d : Nat) : TwoSidedIdeal (ring σ) where
  mem f := ∀ k, k < d → f.coeff k = fK.zero
  zero_mem := fun _ _ => rfl
  add_mem := fun ha hb k hk => by simp [ring, add, ha k hk, hb k hk, fK.add_zero]
  neg_mem := fun ha k hk => by simp [ring, neg, ha k hk, fK.neg_zero]
  mul_left_mem := fun r _ ha k hk => by
    simp only [ring, mul]
    apply fK.finSum_eq_zero
    intro i _
    have hsub : k - i < d := Nat.lt_of_le_of_lt (Nat.sub_le k i) hk
    rw [ha (k - i) hsub, σ.iter_map_zero, fK.mul_zero]
  mul_right_mem := fun ha r k hk => by
    simp only [ring, mul]
    apply fK.finSum_eq_zero
    intro i hi
    have hik : i < d := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hi) hk
    rw [ha i hik, fK.zero_mul]

/-- Split a polynomial `f` at degree `d`: `f = (highPart f d) * x^d + lowPart f d`. -/
def highPart (f : SkewPoly fK) (d : Nat) : SkewPoly fK where
  coeff k := f.coeff (k + d)
  bound := by
    rcases f.bound with ⟨N, hN⟩
    refine ⟨N, fun k hk => hN (k + d) (Nat.le_trans hk (Nat.le_add_right k d))⟩

def lowPart (f : SkewPoly fK) (d : Nat) : SkewPoly fK where
  coeff k := if k < d then f.coeff k else fK.zero
  bound := ⟨d, fun k hk => by
    have hnot : ¬ (k < d) := Nat.not_lt_of_ge hk
    simp [hnot]⟩

theorem split_at (f : SkewPoly fK) (d : Nat) :
    f = add (mul σ (highPart f d) (xPow d)) (lowPart f d) := by
  apply ext; intro k
  simp only [add, mul_xPow_right, highPart, lowPart]
  by_cases hdk : d ≤ k
  · have hnot : ¬ (k < d) := Nat.not_lt_of_ge hdk
    simp only [hdk, hnot, ite_true, ite_false, Nat.sub_add_cancel hdk, fK.add_zero]
  · have hklt : k < d := Nat.lt_of_not_le hdk
    simp only [hdk, hklt, ite_true, ite_false, fK.zero_add]

theorem exists_exact_deg {f : SkewPoly fK} (hf : f ≠ zero) :
    ∃ d : Nat, f.coeff d ≠ fK.zero ∧ ∀ k, d < k → f.coeff k = fK.zero := by
  rcases f.bound with ⟨N, hN⟩
  have hex : ∃ m, m < N ∧ f.coeff m ≠ fK.zero := Classical.byContradiction (fun hall => by
    apply hf
    apply ext; intro k
    by_cases hk : k < N
    · exact Classical.byContradiction (fun hne => hall ⟨k, hk, hne⟩)
    · exact hN k (Nat.le_of_not_lt hk))
  -- Find the largest index `< N` with nonzero coeff
  have hmax : ∀ M : Nat, (∃ m, m < M ∧ f.coeff m ≠ fK.zero) →
      ∃ d, d < M ∧ f.coeff d ≠ fK.zero ∧ ∀ k, d < k → k < M → f.coeff k = fK.zero := by
    intro M
    induction M with
    | zero => rintro ⟨m, hm, _⟩; exact False.elim (Nat.not_lt_zero m hm)
    | succ M ih =>
      intro h
      by_cases hM : f.coeff M ≠ fK.zero
      · exact ⟨M, Nat.lt_succ_self M, hM, fun k hMk hkM => False.elim (Nat.not_lt_of_ge (Nat.le_of_lt_succ hkM) hMk)⟩
      · have hM0 : f.coeff M = fK.zero := Classical.byContradiction hM
        have h' : ∃ m, m < M ∧ f.coeff m ≠ fK.zero := by
          rcases h with ⟨m, hm, hm0⟩
          by_cases hmeq : m = M
          · subst hmeq; exact False.elim (hm0 hM0)
          · exact ⟨m, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) hmeq, hm0⟩
        rcases ih h' with ⟨d, hdM, hd0, hhi⟩
        refine ⟨d, Nat.lt_succ_of_lt hdM, hd0, fun k hdk hkM => ?_⟩
        by_cases hk : k = M
        · subst hk; exact hM0
        · exact hhi k hdk (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hkM) hk)
  rcases hmax N hex with ⟨d, hdN, hd0, hhi⟩
  refine ⟨d, hd0, fun k hdk => ?_⟩
  by_cases hkN : k < N
  · exact hhi k hdk hkN
  · exact hN k (Nat.le_of_not_lt hkN)

theorem exists_min_deg_in_ideal (I : TwoSidedIdeal (ring σ))
    (hIne : ∃ f, I.mem f ∧ f ≠ zero) :
    ∃ d : Nat, (∃ f, I.mem f ∧ f.coeff d ≠ fK.zero ∧ ∀ k, d < k → f.coeff k = fK.zero) ∧
      ∀ g, I.mem g → (∀ k, d ≤ k → g.coeff k = fK.zero) → g = zero := by
  have hex : ∃ d : Nat, ∃ f, I.mem f ∧ f.coeff d ≠ fK.zero ∧ ∀ k, d < k → f.coeff k = fK.zero := by
    rcases hIne with ⟨f, hfI, hf0⟩
    rcases exists_exact_deg hf0 with ⟨d, hd0, hhi⟩
    exact ⟨d, f, hfI, hd0, hhi⟩
  -- Well-ordering on Nat
  have hwo : ∀ P : Nat → Prop, (∃ n, P n) → ∃ d, P d ∧ ∀ m, m < d → ¬ P m := fun P hP =>
    Classical.byContradiction (fun hno => by
      have hnone : ∀ n, ∀ m, m < n → ¬ P m := by
        intro n
        induction n with
        | zero => intro m hm; exact False.elim (Nat.not_lt_zero m hm)
        | succ n ih =>
          intro m hm
          by_cases hmn : m < n
          · exact ih m hmn
          · have hmeq : m = n := Nat.le_antisymm (Nat.le_of_lt_succ hm) (Nat.le_of_not_lt hmn)
            rw [hmeq]
            intro hPn
            exact hno ⟨n, hPn, ih⟩
      rcases hP with ⟨n, hPn⟩
      exact hnone (n + 1) n (Nat.lt_succ_self n) hPn)
  rcases hwo (fun d => ∃ f, I.mem f ∧ f.coeff d ≠ fK.zero ∧ ∀ k, d < k → f.coeff k = fK.zero) hex with
    ⟨d, hd, hmin⟩
  refine ⟨d, hd, fun g hgI hglow => Classical.byContradiction (fun hg0 => by
    rcases exists_exact_deg hg0 with ⟨m, hm0, hmhi⟩
    have hmd : m < d := Classical.byContradiction (fun hnot => hm0 (hglow m (Nat.le_of_not_lt hnot)))
    exact hmin m hmd ⟨g, hgI, hm0, hmhi⟩)⟩

/-- Complete classification of nonzero two-sided ideals of `K[x; σ]`. -/
theorem ideal_classification (hinf : σ.HasInfiniteOrder) (I : TwoSidedIdeal (ring σ))
    (hIne : ∃ f, I.mem f ∧ f ≠ zero) :
    ∃ d : Nat, ∀ g : SkewPoly fK, I.mem g ↔ (xPowIdeal σ d).mem g := by
  rcases exists_min_deg_in_ideal σ I hIne with ⟨d, ⟨f, hfI, hfd, hfhi⟩, hmin⟩
  -- Normalize `f` to monic `f1 = c_d^(-1) * f`
  let f1 := mul σ (const (fK.inv (f.coeff d))) f
  have hf1I : I.mem f1 := I.mul_left_mem (const (fK.inv (f.coeff d))) hfI
  have hf1d : f1.coeff d = fK.one := by
    simp only [f1, mul_const_left]
    exact fK.inv_mul_cancel (f.coeff d) hfd
  have hf1hi : ∀ k, d < k → f1.coeff k = fK.zero := by
    intro k hk
    simp only [f1, mul_const_left, hfhi k hk, fK.mul_zero]
  -- Show `f1.coeff k = 0` for all `k < d`, hence `f1 = x^d`
  have hf1lo : ∀ k, k < d → f1.coeff k = fK.zero := by
    intro k hk
    rcases σ.iter_ne_of_lt hinf hk with ⟨a, ha⟩
    -- Consider `g = (σ^d a) * f1 - f1 * a ∈ I`
    let g := add (mul σ (const (σ.iter d a)) f1) (neg (mul σ f1 (const a)))
    have hgI : I.mem g := I.add_mem (I.mul_left_mem _ hf1I) (I.neg_mem (I.mul_right_mem hf1I _))
    have hglow : ∀ m, d ≤ m → g.coeff m = fK.zero := by
      intro m hm
      simp only [g, add, neg, mul_const_left, mul_const_right]
      by_cases hmd : m = d
      · subst hmd
        rw [hf1d, fK.mul_one, fK.one_mul, fK.add_right_neg]
      · have hgt : d < m := Nat.lt_of_le_of_ne hm (Ne.symm hmd)
        rw [hf1hi m hgt, fK.mul_zero, fK.zero_mul, fK.neg_zero, fK.add_zero]
    have hg0 : g = zero := hmin g hgI hglow
    have hgk := congrArg (fun p => p.coeff k) hg0
    simp only [g, add, neg, zero, mul_const_left, mul_const_right] at hgk
    have hfact : fK.mul (fK.sub (σ.iter d a) (σ.iter k a)) (f1.coeff k) = fK.zero := by
      unfold Field.sub
      rw [fK.right_distrib, fK.neg_mul, fK.mul_comm (σ.iter k a) (f1.coeff k)]
      exact hgk
    rcases fK.mul_eq_zero hfact with hdiff | hc
    · exfalso
      exact ha ((fK.sub_eq_zero_iff _ _).mp hdiff).symm
    · exact hc
  have hxd_eq : f1 = xPow d := by
    apply ext; intro k
    simp only [xPow]
    by_cases hkd : k = d
    · subst hkd; simp [hf1d]
    · simp only [hkd, ite_false]
      by_cases hlt : k < d
      · exact hf1lo k hlt
      · exact hf1hi k (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hkd))
  have hxdI : I.mem (xPow d) := hxd_eq ▸ hf1I
  refine ⟨d, fun g => ?_⟩
  constructor
  · intro hgI
    have hsplit := split_at σ g d
    have hhighI : I.mem (mul σ (highPart g d) (xPow d)) := I.mul_left_mem _ hxdI
    have hlowI : I.mem (lowPart g d) := by
      have heq : lowPart g d = add g (neg (mul σ (highPart g d) (xPow d))) := by
        apply ext; intro k
        have hs := congrArg (fun p => p.coeff k) hsplit
        simp only [add, neg] at hs ⊢
        rw [hs, fK.add_comm ((mul σ (highPart g d) (xPow d)).coeff k),
            fK.add_assoc, fK.add_right_neg, fK.add_zero]
      rw [heq]
      exact I.add_mem hgI (I.neg_mem hhighI)
    have hlow0 : lowPart g d = zero := hmin (lowPart g d) hlowI (fun k hk => by
      simp [lowPart, Nat.not_lt_of_ge hk])
    intro k hk
    have hk0 := congrArg (fun p => p.coeff k) hlow0
    simp [lowPart, zero, hk] at hk0
    exact hk0
  · intro hgx
    have hlow0 : lowPart g d = zero := by
      apply ext; intro k
      simp only [lowPart, zero]
      by_cases hk : k < d
      · simp [hk, hgx k hk]
      · simp [hk]
    have hsplit := split_at σ g d
    rw [hlow0, add_zero] at hsplit
    rw [hsplit]
    exact I.mul_left_mem _ hxdI

theorem not_subdirectlyIndecomposable : ¬ IsSubdirectlyIndecomposable (ring σ) := by
  rintro ⟨a, ha0, hall⟩
  rcases exists_exact_deg ha0 with ⟨d, hd0, _⟩
  have hne : ∃ f : SkewPoly fK, (xPowIdeal σ (d + 1)).mem f ∧ f ≠ zero := by
    refine ⟨xPow (d + 1), fun k hk => ?_, ?_⟩
    · simp [xPow, Nat.ne_of_lt hk]
    · intro h
      have h1 := congrArg (fun p => p.coeff (d + 1)) h
      simp [xPow, zero] at h1
      exact fK.one_ne_zero h1
  have ha_mem := hall (xPowIdeal σ (d + 1)) hne
  exact hd0 (ha_mem d (Nat.lt_succ_self d))

theorem xPowIdeal_prod_mem (k : Nat) (p : SkewPoly fK)
    (hp : IdealProdMem (rR := ring σ) (xPowIdeal σ 1) k p) :
    (xPowIdeal σ k).mem p := by
  induction hp with
  | one ha => exact ha
  | @step m a b ha hb iha =>
    intro r hr
    simp only [ring, mul]
    apply fK.finSum_eq_zero
    intro i hi
    by_cases him : i < m
    · rw [iha i him, fK.zero_mul]
    · have hsub : r - i < 1 := by omega
      rw [hb (r - i) hsub, σ.iter_map_zero, fK.mul_zero]

/-- Main abstract obstruction: for any field `K` and infinite-order automorphism `σ`,
    `K[x; σ]` is NOT a subdirect product of subdirectly indecomposable right primitive rings. -/
theorem not_subdirectProduct_rightPrimitive (hinf : σ.HasInfiniteOrder) :
    ¬ IsSubdirectProductOf (ring σ) (fun rS => IsSubdirectlyIndecomposable rS ∧ IsRightPrimitive rS) := by
  rintro ⟨ι, S, rS, φ, hsurj, hprop, hinj⟩
  -- Show `(φ i).toFun xVar = 0` for every `i : ι`
  have hkill : ∀ i : ι, (φ i).toFun xVar = (rS i).zero := by
    intro i
    rcases hprop i with ⟨hsi, hprim⟩
    by_cases hker0 : ∃ f : SkewPoly fK, (φ i).ker.mem f ∧ f ≠ zero
    · rcases ideal_classification σ hinf (φ i).ker hker0 with ⟨d, hd⟩
      cases d with
      | zero =>
        exact (hd xVar).mpr (fun k hk => False.elim (Nat.not_lt_zero k hk))
      | succ d' =>
        cases d' with
        | zero =>
          -- ker(φ i) = (x^1) = (x), so xVar ∈ ker(φ i)
          exact (hd xVar).mpr (fun k hk => by
            have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
            subst hk0
            simp [xVar, xPow])
        | succ d'' =>
          -- ker(φ i) = (x^(d''+2)) with d'' + 2 ≥ 2: image of (x) is a nonzero nilpotent ideal!
          exfalso
          let J : TwoSidedIdeal (rS i) := {
            mem := fun y => ∃ f, (xPowIdeal σ 1).mem f ∧ (φ i).toFun f = y
            zero_mem := ⟨zero, (xPowIdeal σ 1).zero_mem, (φ i).map_zero⟩
            add_mem := by
              rintro a b ⟨fa, hfa, rfl⟩ ⟨fb, hfb, rfl⟩
              exact ⟨add fa fb, (xPowIdeal σ 1).add_mem hfa hfb, (φ i).map_add fa fb⟩
            neg_mem := by
              rintro a ⟨fa, hfa, rfl⟩
              exact ⟨neg fa, (xPowIdeal σ 1).neg_mem hfa, (φ i).map_neg fa⟩
            mul_left_mem := by
              rintro r a ⟨fa, hfa, rfl⟩
              rcases hsurj i r with ⟨fr, rfl⟩
              exact ⟨mul σ fr fa, (xPowIdeal σ 1).mul_left_mem fr hfa, (φ i).map_mul fr fa⟩
            mul_right_mem := by
              rintro a ⟨fa, hfa, rfl⟩ r
              rcases hsurj i r with ⟨fr, rfl⟩
              exact ⟨mul σ fa fr, (xPowIdeal σ 1).mul_right_mem hfa fr, (φ i).map_mul fa fr⟩
          }
          have hJne : ∃ a, J.mem a ∧ a ≠ (rS i).zero := by
            refine ⟨(φ i).toFun xVar, ⟨xVar, fun k hk => ?_, rfl⟩, ?_⟩
            · have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
              subst hk0; simp [xVar, xPow]
            · intro h0
              have hxmem := (hd xVar).mp h0
              have h1 := hxmem 1 (Nat.succ_lt_succ (Nat.zero_lt_succ d''))
              simp [xVar, xPow] at h1
              exact fK.one_ne_zero h1
          have hlift : ∀ k p, IdealProdMem J k p →
              ∃ q, IdealProdMem (rR := ring σ) (xPowIdeal σ 1) k q ∧ (φ i).toFun q = p := by
            intro k p hp
            induction hp with
            | @one a ha =>
              rcases ha with ⟨fa, hfa, rfl⟩
              exact ⟨fa, IdealProdMem.one hfa, rfl⟩
            | @step m a b ha hb iha =>
              rcases iha with ⟨qa, hqa, rfl⟩
              rcases hb with ⟨fb, hfb, rfl⟩
              exact ⟨mul σ qa fb, IdealProdMem.step hqa hfb, (φ i).map_mul qa fb⟩
          have hnil : ∀ p, IdealProdMem J (d'' + 2) p → p = (rS i).zero := by
            intro p hp
            rcases hlift (d'' + 2) p hp with ⟨q, hq, rfl⟩
            exact (hd q).mpr (xPowIdeal_prod_mem σ (d'' + 2) q hq)
          exact not_rightPrimitive_of_nonzero_nilpotent_ideal J hJne (d'' + 2)
            (Nat.succ_le_succ (Nat.zero_le _)) hnil hprim
    · -- ker(φ i) = {0}: φ i is an isomorphism, contradicting ¬ IsSubdirectlyIndecomposable R
      exfalso
      apply not_subdirectlyIndecomposable σ
      rcases hsi with ⟨aS, haS0, hallS⟩
      rcases hsurj i aS with ⟨aR, haR⟩
      have haR0 : aR ≠ zero := by
        intro h0
        have h0' : (φ i).toFun zero = (rS i).zero := (φ i).map_zero
        rw [h0, h0'] at haR; exact haS0 haR.symm
      refine ⟨aR, haR0, fun I hIne => ?_⟩
      let IS : TwoSidedIdeal (rS i) := {
        mem := fun y => ∃ f, I.mem f ∧ (φ i).toFun f = y
        zero_mem := ⟨zero, I.zero_mem, (φ i).map_zero⟩
        add_mem := by
          rintro a b ⟨fa, hfa, rfl⟩ ⟨fb, hfb, rfl⟩
          exact ⟨add fa fb, I.add_mem hfa hfb, (φ i).map_add fa fb⟩
        neg_mem := by
          rintro a ⟨fa, hfa, rfl⟩
          exact ⟨neg fa, I.neg_mem hfa, (φ i).map_neg fa⟩
        mul_left_mem := by
          rintro r a ⟨fa, hfa, rfl⟩
          rcases hsurj i r with ⟨fr, rfl⟩
          exact ⟨mul σ fr fa, I.mul_left_mem fr hfa, (φ i).map_mul fr fa⟩
        mul_right_mem := by
          rintro a ⟨fa, hfa, rfl⟩ r
          rcases hsurj i r with ⟨fr, rfl⟩
          exact ⟨mul σ fa fr, I.mul_right_mem hfa fr, (φ i).map_mul fa fr⟩
      }
      have hISne : ∃ y, IS.mem y ∧ y ≠ (rS i).zero := by
        rcases hIne with ⟨x, hxI, hx0⟩
        refine ⟨(φ i).toFun x, ⟨x, hxI, rfl⟩, ?_⟩
        intro h0
        exact hker0 ⟨x, h0, hx0⟩
      rcases hallS IS hISne with ⟨f, hfI, hf_eq⟩
      have hdiff_ker : (φ i).ker.mem (add f (neg aR)) := by
        change (φ i).toFun ((ring σ).add f ((ring σ).neg aR)) = (rS i).zero
        rw [(φ i).map_add, (φ i).map_neg, hf_eq, haR, (rS i).add_right_neg]
      have hdiff0 : add f (neg aR) = zero := Classical.byContradiction (fun hne =>
        hker0 ⟨add f (neg aR), hdiff_ker, hne⟩)
      have hfa : f = aR := ((ring σ).sub_eq_zero_iff f aR).mp hdiff0
      exact hfa ▸ hfI
  have hx0 : (xVar (fK := fK)) = zero := hinj xVar zero (fun i => by
    rw [hkill i]
    exact ((φ i).map_zero).symm)
  exact xVar_ne_zero hx0

theorem not_subdirectProduct_leftPrimitive (hinf : σ.HasInfiniteOrder) :
    ¬ IsSubdirectProductOf (ring σ) (fun rS => IsSubdirectlyIndecomposable rS ∧ IsLeftPrimitive rS) := by
  rintro ⟨ι, S, rS, φ, hsurj, hprop, hinj⟩
  have hkill : ∀ i : ι, (φ i).toFun xVar = (rS i).zero := by
    intro i
    rcases hprop i with ⟨hsi, hprim⟩
    by_cases hker0 : ∃ f : SkewPoly fK, (φ i).ker.mem f ∧ f ≠ zero
    · rcases ideal_classification σ hinf (φ i).ker hker0 with ⟨d, hd⟩
      cases d with
      | zero =>
        exact (hd xVar).mpr (fun k hk => False.elim (Nat.not_lt_zero k hk))
      | succ d' =>
        cases d' with
        | zero =>
          exact (hd xVar).mpr (fun k hk => by
            have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
            subst hk0; simp [xVar, xPow])
        | succ d'' =>
          exfalso
          let J : TwoSidedIdeal (rS i) := {
            mem := fun y => ∃ f, (xPowIdeal σ 1).mem f ∧ (φ i).toFun f = y
            zero_mem := ⟨zero, (xPowIdeal σ 1).zero_mem, (φ i).map_zero⟩
            add_mem := by
              rintro a b ⟨fa, hfa, rfl⟩ ⟨fb, hfb, rfl⟩
              exact ⟨add fa fb, (xPowIdeal σ 1).add_mem hfa hfb, (φ i).map_add fa fb⟩
            neg_mem := by
              rintro a ⟨fa, hfa, rfl⟩
              exact ⟨neg fa, (xPowIdeal σ 1).neg_mem hfa, (φ i).map_neg fa⟩
            mul_left_mem := by
              rintro r a ⟨fa, hfa, rfl⟩
              rcases hsurj i r with ⟨fr, rfl⟩
              exact ⟨mul σ fr fa, (xPowIdeal σ 1).mul_left_mem fr hfa, (φ i).map_mul fr fa⟩
            mul_right_mem := by
              rintro a ⟨fa, hfa, rfl⟩ r
              rcases hsurj i r with ⟨fr, rfl⟩
              exact ⟨mul σ fa fr, (xPowIdeal σ 1).mul_right_mem hfa fr, (φ i).map_mul fa fr⟩
          }
          have hJne : ∃ a, J.mem a ∧ a ≠ (rS i).zero := by
            refine ⟨(φ i).toFun xVar, ⟨xVar, fun k hk => ?_, rfl⟩, ?_⟩
            · have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
              subst hk0; simp [xVar, xPow]
            · intro h0
              have hxmem := (hd xVar).mp h0
              have h1 := hxmem 1 (Nat.succ_lt_succ (Nat.zero_lt_succ d''))
              simp [xVar, xPow] at h1
              exact fK.one_ne_zero h1
          have hlift : ∀ k p, IdealProdMem J k p →
              ∃ q, IdealProdMem (rR := ring σ) (xPowIdeal σ 1) k q ∧ (φ i).toFun q = p := by
            intro k p hp
            induction hp with
            | @one a ha =>
              rcases ha with ⟨fa, hfa, rfl⟩
              exact ⟨fa, IdealProdMem.one hfa, rfl⟩
            | @step m a b ha hb iha =>
              rcases iha with ⟨qa, hqa, rfl⟩
              rcases hb with ⟨fb, hfb, rfl⟩
              exact ⟨mul σ qa fb, IdealProdMem.step hqa hfb, (φ i).map_mul qa fb⟩
          have hnil : ∀ p, IdealProdMem J (d'' + 2) p → p = (rS i).zero := by
            intro p hp
            rcases hlift (d'' + 2) p hp with ⟨q, hq, rfl⟩
            exact (hd q).mpr (xPowIdeal_prod_mem σ (d'' + 2) q hq)
          exact not_leftPrimitive_of_nonzero_nilpotent_ideal J hJne (d'' + 2)
            (Nat.succ_le_succ (Nat.zero_le _)) hnil hprim
    · exfalso
      apply not_subdirectlyIndecomposable σ
      rcases hsi with ⟨aS, haS0, hallS⟩
      rcases hsurj i aS with ⟨aR, haR⟩
      have haR0 : aR ≠ zero := by
        intro h0
        have h0' : (φ i).toFun zero = (rS i).zero := (φ i).map_zero
        rw [h0, h0'] at haR; exact haS0 haR.symm
      refine ⟨aR, haR0, fun I hIne => ?_⟩
      let IS : TwoSidedIdeal (rS i) := {
        mem := fun y => ∃ f, I.mem f ∧ (φ i).toFun f = y
        zero_mem := ⟨zero, I.zero_mem, (φ i).map_zero⟩
        add_mem := by
          rintro a b ⟨fa, hfa, rfl⟩ ⟨fb, hfb, rfl⟩
          exact ⟨add fa fb, I.add_mem hfa hfb, (φ i).map_add fa fb⟩
        neg_mem := by
          rintro a ⟨fa, hfa, rfl⟩
          exact ⟨neg fa, I.neg_mem hfa, (φ i).map_neg fa⟩
        mul_left_mem := by
          rintro r a ⟨fa, hfa, rfl⟩
          rcases hsurj i r with ⟨fr, rfl⟩
          exact ⟨mul σ fr fa, I.mul_left_mem fr hfa, (φ i).map_mul fr fa⟩
        mul_right_mem := by
          rintro a ⟨fa, hfa, rfl⟩ r
          rcases hsurj i r with ⟨fr, rfl⟩
          exact ⟨mul σ fa fr, I.mul_right_mem hfa fr, (φ i).map_mul fa fr⟩
      }
      have hISne : ∃ y, IS.mem y ∧ y ≠ (rS i).zero := by
        rcases hIne with ⟨x, hxI, hx0⟩
        refine ⟨(φ i).toFun x, ⟨x, hxI, rfl⟩, ?_⟩
        intro h0
        exact hker0 ⟨x, h0, hx0⟩
      rcases hallS IS hISne with ⟨f, hfI, hf_eq⟩
      have hdiff_ker : (φ i).ker.mem (add f (neg aR)) := by
        change (φ i).toFun ((ring σ).add f ((ring σ).neg aR)) = (rS i).zero
        rw [(φ i).map_add, (φ i).map_neg, hf_eq, haR, (rS i).add_right_neg]
      have hdiff0 : add f (neg aR) = zero := Classical.byContradiction (fun hne =>
        hker0 ⟨add f (neg aR), hdiff_ker, hne⟩)
      have hfa : f = aR := ((ring σ).sub_eq_zero_iff f aR).mp hdiff0
      exact hfa ▸ hfI
  have hx0 : (xVar (fK := fK)) = zero := hinj xVar zero (fun i => by
    rw [hkill i]
    exact ((φ i).map_zero).symm)
  exact xVar_ne_zero hx0

end SkewPoly

-- ============================================================================
-- Section 5: Concrete Field K = Frac(Z[t]) with Infinite-Order Automorphism
-- ============================================================================

def intSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSum f n + f n

theorem intSum_congr {f g : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    intSum f n = intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [intSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem intSum_eq_zero {f : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i = 0) :
    intSum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [intSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), Int.add_zero]

theorem intSum_add (f g : Nat → Int) (n : Nat) :
    intSum (fun i => f i + g i) n = intSum f n + intSum g n := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih]
    omega

theorem intSum_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    c * intSum f n = intSum (fun i => c * f i) n := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => simp only [intSum, Int.mul_add, ih]

theorem intSum_mul_right (f : Nat → Int) (c : Int) (n : Nat) :
    intSum f n * c = intSum (fun i => f i * c) n := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => simp only [intSum, Int.add_mul, ih]

theorem intSum_eq_single {f : Nat → Int} {n k : Nat} (hk : k < n)
    (hz : ∀ i, i < n → i ≠ k → f i = 0) :
    intSum f n = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    simp only [intSum]
    by_cases hkn : k = n
    · subst hkn
      rw [intSum_eq_zero (fun i hi => hz i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), Int.zero_add]
    · have hklt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
      rw [ih hklt (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne),
          hz n (Nat.lt_succ_self n) (Ne.symm hkn), Int.add_zero]

theorem intSum_eq_of_zero_above {f : Nat → Int} {m n : Nat} (hmn : m ≤ n)
    (hz : ∀ i, m ≤ i → i < n → f i = 0) :
    intSum f n = intSum f m := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hmn]
  | succ n ih =>
    by_cases hle : m ≤ n
    · simp only [intSum, hz n hle (Nat.lt_succ_self n), Int.add_zero]
      exact ih hle (fun i hmi hin => hz i hmi (Nat.lt_succ_of_lt hin))
    · rw [Nat.le_antisymm hmn (Nat.gt_of_not_le hle)]

theorem intSum_swap (f : Nat → Nat → Int) (m n : Nat) :
    intSum (fun i => intSum (fun j => f i j) n) m =
    intSum (fun j => intSum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [intSum]
    symm
    exact intSum_eq_zero (fun _ _ => rfl)
  | succ m ih =>
    simp only [intSum, ih, ← intSum_add]

theorem intSum_rev (n : Nat) : ∀ f : Nat → Int,
    intSum (fun i => f (n - i)) (n + 1) = intSum f (n + 1) := by
  have hshift : ∀ m : Nat, ∀ g : Nat → Int,
      intSum g (m + 1) = g 0 + intSum (fun j => g (j + 1)) m := by
    intro m g
    induction m with
    | zero => simp [intSum]
    | succ m ihm =>
      have h1 : intSum g (m + 1 + 1) = intSum g (m + 1) + g (m + 1) := rfl
      have h2 : intSum (fun j => g (j + 1)) (m + 1) = intSum (fun j => g (j + 1)) m + g (m + 1) := rfl
      rw [h1, h2, ihm]
      omega
  induction n with
  | zero => intro f; simp [intSum]
  | succ n ih =>
    intro f
    rw [intSum, Nat.sub_self, hshift (n + 1) f]
    have hsub : intSum (fun i => f (n + 1 - i)) (n + 1) = intSum (fun i => f (n - i + 1)) (n + 1) := by
      apply intSum_congr; intro i hi
      have : n + 1 - i = n - i + 1 := by omega
      rw [this]
    rw [hsub, ih (fun j => f (j + 1))]
    omega

theorem intSum_tri_swap (g : Nat → Nat → Int) (n : Nat) :
    intSum (fun i => intSum (fun j => g i j) (n + 1 - i)) (n + 1) =
    intSum (fun s => intSum (fun i => g i (s - i)) (s + 1)) (n + 1) := by
  have lhs_eq :
      intSum (fun i => intSum (fun j => g i j) (n + 1 - i)) (n + 1) =
      intSum (fun i => intSum (fun s => if i ≤ s then g i (s - i) else 0) (n + 1)) (n + 1) := by
    apply intSum_congr; intro i hi
    have hshift : ∀ m : Nat, i ≤ m →
        intSum (fun j => g i j) (m - i) =
        intSum (fun s => if i ≤ s then g i (s - i) else 0) m := by
      intro m him
      induction m with
      | zero =>
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero him
        subst hi0; rfl
      | succ m ihm =>
        by_cases hle : i ≤ m
        · have hsub : m + 1 - i = (m - i) + 1 := Nat.succ_sub hle
          rw [hsub, intSum, intSum, ihm hle]
          simp [hle]
        · have hmeq : i = m + 1 := Nat.le_antisymm him (Nat.gt_of_not_le hle)
          subst hmeq
          rw [Nat.sub_self, intSum]
          symm
          apply intSum_eq_zero; intro s hs
          simp [Nat.not_le_of_gt hs]
    exact hshift (n + 1) (Nat.le_of_lt hi)
  rw [lhs_eq, intSum_swap]
  apply intSum_congr; intro s hs
  rw [intSum_eq_of_zero_above (m := s + 1) (Nat.succ_le_of_lt hs)]
  · apply intSum_congr; intro i hi
    simp [Nat.le_of_lt_succ hi]
  · intro i hi _
    simp [Nat.not_le_of_gt hi]

/-- Polynomials over `Int`, represented by finitely supported functions `Nat → Int`. -/
structure IntPoly where
  coeff : Nat → Int
  bound : ∃ N : Nat, ∀ k, N ≤ k → coeff k = 0

namespace IntPoly

theorem ext {p q : IntPoly} (h : ∀ k, p.coeff k = q.coeff k) : p = q := by
  cases p; cases q
  congr; funext k; exact h k

def zero : IntPoly where
  coeff _ := 0
  bound := ⟨0, fun _ _ => rfl⟩

def one : IntPoly where
  coeff k := if k = 0 then 1 else 0
  bound := ⟨1, fun k hk => by simp [Nat.ne_of_gt hk]⟩

def tVar : IntPoly where
  coeff k := if k = 1 then 1 else 0
  bound := ⟨2, fun k hk => by simp [Nat.ne_of_gt hk]⟩

def const (c : Int) : IntPoly where
  coeff k := if k = 0 then c else 0
  bound := ⟨1, fun k hk => by simp [Nat.ne_of_gt hk]⟩

def add (p q : IntPoly) : IntPoly where
  coeff k := p.coeff k + q.coeff k
  bound := by
    rcases p.bound with ⟨Np, hNp⟩
    rcases q.bound with ⟨Nq, hNq⟩
    refine ⟨max Np Nq, fun k hk => ?_⟩
    rw [hNp k (Nat.le_trans (Nat.le_max_left _ _) hk),
        hNq k (Nat.le_trans (Nat.le_max_right _ _) hk), Int.add_zero]

def neg (p : IntPoly) : IntPoly where
  coeff k := - p.coeff k
  bound := by
    rcases p.bound with ⟨Np, hNp⟩
    refine ⟨Np, fun k hk => ?_⟩
    rw [hNp k hk]; rfl

def mul (p q : IntPoly) : IntPoly where
  coeff n := intSum (fun i => p.coeff i * q.coeff (n - i)) (n + 1)
  bound := by
    rcases p.bound with ⟨Np, hNp⟩
    rcases q.bound with ⟨Nq, hNq⟩
    refine ⟨Np + Nq, fun n hn => ?_⟩
    apply intSum_eq_zero; intro i _
    by_cases hpi : Np ≤ i
    · rw [hNp i hpi, Int.zero_mul]
    · have hge : Nq ≤ n - i := by omega
      rw [hNq (n - i) hge, Int.mul_zero]

theorem add_assoc (p q r : IntPoly) : add (add p q) r = add p (add q r) := by
  apply ext; intro k; exact Int.add_assoc _ _ _

theorem zero_add (p : IntPoly) : add zero p = p := by
  apply ext; intro k; exact Int.zero_add _

theorem add_zero (p : IntPoly) : add p zero = p := by
  apply ext; intro k; exact Int.add_zero _

theorem add_left_neg (p : IntPoly) : add (neg p) p = zero := by
  apply ext; intro k; exact Int.add_left_neg _

theorem add_comm (p q : IntPoly) : add p q = add q p := by
  apply ext; intro k; exact Int.add_comm _ _

theorem one_mul (p : IntPoly) : mul one p = p := by
  apply ext; intro n
  simp only [mul]
  rw [intSum_eq_single (k := 0) (Nat.zero_lt_succ n)]
  · simp [one]
  · intro i _ hi0; simp [one, hi0]

theorem mul_comm (p q : IntPoly) : mul p q = mul q p := by
  apply ext; intro n
  simp only [mul]
  rw [← intSum_rev n (fun i => q.coeff i * p.coeff (n - i))]
  apply intSum_congr; intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ hi
  rw [Nat.sub_sub_self hin, Int.mul_comm]

theorem mul_one (p : IntPoly) : mul p one = p := by
  rw [mul_comm, one_mul]

theorem zero_mul (p : IntPoly) : mul zero p = zero := by
  apply ext; intro n
  simp only [mul, zero]
  exact intSum_eq_zero (fun _ _ => Int.zero_mul _)

theorem mul_zero (p : IntPoly) : mul p zero = zero := by
  rw [mul_comm, zero_mul]

theorem left_distrib (p q r : IntPoly) : mul p (add q r) = add (mul p q) (mul p r) := by
  apply ext; intro n
  simp only [mul, add]
  rw [← intSum_add]
  apply intSum_congr; intro i _
  exact Int.mul_add _ _ _

theorem right_distrib (p q r : IntPoly) : mul (add p q) r = add (mul p r) (mul q r) := by
  rw [mul_comm, left_distrib, mul_comm r p, mul_comm r q]

theorem mul_assoc (p q r : IntPoly) : mul (mul p q) r = mul p (mul q r) := by
  apply ext; intro n
  simp only [mul]
  have hLHS :
      intSum (fun s => intSum (fun i => p.coeff i * q.coeff (s - i)) (s + 1) * r.coeff (n - s)) (n + 1) =
      intSum (fun s => intSum (fun i => p.coeff i * (q.coeff (s - i) * r.coeff (n - i - (s - i)))) (s + 1)) (n + 1) := by
    apply intSum_congr; intro s hs
    rw [intSum_mul_right]
    apply intSum_congr; intro i hi
    have his : i ≤ s := Nat.le_of_lt_succ hi
    have hns : n - i - (s - i) = n - s := by omega
    rw [hns, Int.mul_assoc]
  have hRHS :
      intSum (fun i => p.coeff i * intSum (fun j => q.coeff j * r.coeff (n - i - j)) (n - i + 1)) (n + 1) =
      intSum (fun i => intSum (fun j => p.coeff i * (q.coeff j * r.coeff (n - i - j))) (n + 1 - i)) (n + 1) := by
    apply intSum_congr; intro i hi
    have hsub : n - i + 1 = n + 1 - i := by omega
    rw [hsub, intSum_mul_left]
  rw [hLHS, hRHS, intSum_tri_swap]

theorem neg_mul (p q : IntPoly) : mul (neg p) q = neg (mul p q) := by
  have h : add (mul p q) (mul (neg p) q) = zero := by
    rw [← right_distrib, add_comm p (neg p), add_left_neg, zero_mul]
  apply ext; intro k
  have hk := congrArg (fun r => r.coeff k) h
  simp only [add, neg, zero] at hk ⊢
  omega

theorem one_ne_zero : one ≠ zero := by
  intro h
  have h0 := congrArg (fun p => p.coeff 0) h
  simp [one, zero] at h0

theorem exists_exact_deg {p : IntPoly} (hp : p ≠ zero) :
    ∃ d : Nat, p.coeff d ≠ 0 ∧ ∀ k, d < k → p.coeff k = 0 := by
  rcases p.bound with ⟨N, hN⟩
  have hex : ∃ m, m < N ∧ p.coeff m ≠ 0 := Classical.byContradiction (fun hall => by
    apply hp; apply ext; intro k
    by_cases hk : k < N
    · exact Classical.byContradiction (fun hne => hall ⟨k, hk, hne⟩)
    · exact hN k (Nat.le_of_not_lt hk))
  have hmax : ∀ M : Nat, (∃ m, m < M ∧ p.coeff m ≠ 0) →
      ∃ d, d < M ∧ p.coeff d ≠ 0 ∧ ∀ k, d < k → k < M → p.coeff k = 0 := by
    intro M
    induction M with
    | zero => rintro ⟨m, hm, _⟩; exact False.elim (Nat.not_lt_zero m hm)
    | succ M ih =>
      intro h
      by_cases hM : p.coeff M ≠ 0
      · exact ⟨M, Nat.lt_succ_self M, hM, fun k hMk hkM => False.elim (Nat.not_lt_of_ge (Nat.le_of_lt_succ hkM) hMk)⟩
      · have hM0 : p.coeff M = 0 := Classical.byContradiction hM
        have h' : ∃ m, m < M ∧ p.coeff m ≠ 0 := by
          rcases h with ⟨m, hm, hm0⟩
          by_cases hmeq : m = M
          · subst hmeq; exact False.elim (hm0 hM0)
          · exact ⟨m, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) hmeq, hm0⟩
        rcases ih h' with ⟨d, hdM, hd0, hhi⟩
        refine ⟨d, Nat.lt_succ_of_lt hdM, hd0, fun k hdk hkM => ?_⟩
        by_cases hk : k = M
        · subst hk; exact hM0
        · exact hhi k hdk (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hkM) hk)
  rcases hmax N hex with ⟨d, _, hd0, hhi⟩
  refine ⟨d, hd0, fun k hdk => ?_⟩
  by_cases hkN : k < N
  · exact hhi k hdk hkN
  · exact hN k (Nat.le_of_not_lt hkN)

theorem mul_ne_zero {p q : IntPoly} (hp : p ≠ zero) (hq : q ≠ zero) : mul p q ≠ zero := by
  rcases exists_exact_deg hp with ⟨dp, hdp, hphi⟩
  rcases exists_exact_deg hq with ⟨dq, hdq, hqhi⟩
  intro h0
  have hc := congrArg (fun r => r.coeff (dp + dq)) h0
  simp only [mul, zero] at hc
  rw [intSum_eq_single (k := dp) (by omega)] at hc
  · have hsub : dp + dq - dp = dq := by omega
    rw [hsub] at hc
    rcases Int.mul_eq_zero.mp hc with h1 | h2
    · exact hdp h1
    · exact hdq h2
  · intro i hi hne
    by_cases hgt : dp < i
    · rw [hphi i hgt, Int.zero_mul]
    · have hilt : i < dp := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hgt) hne
      have hgt2 : dq < dp + dq - i := by omega
      rw [hqhi (dp + dq - i) hgt2, Int.mul_zero]

theorem mul_left_cancel {a b c : IntPoly} (ha : a ≠ zero) (h : mul a b = mul a c) : b = c := by
  have hsub : mul a (add b (neg c)) = zero := by
    rw [left_distrib, mul_comm a (neg c), neg_mul, mul_comm c a, ← h, add_comm (mul a b), add_left_neg]
  exact Classical.byContradiction (fun hne => by
    have hbc : add b (neg c) ≠ zero := by
      intro h0
      apply hne; apply ext; intro k
      have hk := congrArg (fun r => r.coeff k) h0
      simp only [add, neg, zero] at hk
      omega
    exact mul_ne_zero ha hbc hsub)

/-- Powers of 2 in `Int`. -/
def pow2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [pow2]; omega

theorem pow2_ne_zero (n : Nat) : pow2 n ≠ 0 := by
  have := pow2_pos n; omega

theorem pow2_add (m n : Nat) : pow2 (m + n) = pow2 m * pow2 n := by
  induction m with
  | zero => simp [pow2]
  | succ m ih =>
    rw [Nat.succ_add, pow2, pow2, ih, Int.mul_assoc]

theorem pow2_gt_one {n : Nat} (hn : 1 ≤ n) : 1 < pow2 n := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ n' =>
    have := pow2_pos n'
    simp only [pow2]; omega

/-- Endomorphism `scale2 p` sends `t ↦ 2t`, i.e., `(scale2 p)_k = 2^k * p_k`. -/
def scale2 (p : IntPoly) : IntPoly where
  coeff k := pow2 k * p.coeff k
  bound := by
    rcases p.bound with ⟨N, hN⟩
    exact ⟨N, fun k hk => by rw [hN k hk, Int.mul_zero]⟩

theorem scale2_zero : scale2 zero = zero := by
  apply ext; intro k; simp [scale2, zero]

theorem scale2_one : scale2 one = one := by
  apply ext; intro k
  simp only [scale2, one]
  by_cases hk : k = 0
  · subst hk; simp [pow2]
  · simp [hk]

theorem scale2_add (p q : IntPoly) : scale2 (add p q) = add (scale2 p) (scale2 q) := by
  apply ext; intro k; simp only [scale2, add, Int.mul_add]

theorem scale2_mul (p q : IntPoly) : scale2 (mul p q) = mul (scale2 p) (scale2 q) := by
  apply ext; intro n
  simp only [scale2, mul]
  rw [intSum_mul_left]
  apply intSum_congr; intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ hi
  have hpow : pow2 n = pow2 i * pow2 (n - i) := by
    rw [← pow2_add, Nat.add_sub_of_le hin]
  rw [hpow]
  -- (a * b) * (c * d) = (a * c) * (b * d)
  have hring : ∀ a b c d : Int, a * b * (c * d) = a * c * (b * d) := by
    intro a b c d
    rw [Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc]
  exact hring _ _ _ _

theorem scale2_ne_zero {p : IntPoly} (hp : p ≠ zero) : scale2 p ≠ zero := by
  intro h0
  apply hp; apply ext; intro k
  have hk := congrArg (fun r => r.coeff k) h0
  simp only [scale2, zero] at hk
  rcases Int.mul_eq_zero.mp hk with h2 | hpk
  · exact False.elim (pow2_ne_zero k h2)
  · exact hpk

/-- Scaled inverse: `(invScale2 D p)_k = 2^(D - k) * p_k` for `k ≤ D` (and `0` for `k > D`). -/
def invScale2 (D : Nat) (p : IntPoly) : IntPoly where
  coeff k := if k ≤ D then pow2 (D - k) * p.coeff k else 0
  bound := ⟨D + 1, fun k hk => by simp [Nat.not_le_of_gt hk]⟩

theorem scale2_invScale2 (D : Nat) (p : IntPoly) (hp : ∀ k, D < k → p.coeff k = 0) :
    scale2 (invScale2 D p) = mul (const (pow2 D)) p := by
  apply ext; intro k
  simp only [scale2, invScale2, mul]
  rw [intSum_eq_single (k := 0) (Nat.zero_lt_succ k)]
  · simp only [const, ite_true, Nat.sub_zero]
    by_cases hkD : k ≤ D
    · simp only [hkD, ite_true]
      rw [← Int.mul_assoc, ← pow2_add, Nat.add_sub_of_le hkD]
    · have hgt : D < k := Nat.lt_of_not_le hkD
      simp only [hkD, ite_false, hp k hgt, Int.mul_zero]
  · intro i _ hi0; simp [const, hi0]

theorem invScale2_scale2 (D : Nat) (p : IntPoly) (hp : ∀ k, D < k → p.coeff k = 0) :
    invScale2 D (scale2 p) = mul (const (pow2 D)) p := by
  apply ext; intro k
  simp only [invScale2, scale2, mul]
  rw [intSum_eq_single (k := 0) (Nat.zero_lt_succ k)]
  · simp only [const, ite_true, Nat.sub_zero]
    by_cases hkD : k ≤ D
    · simp only [hkD, ite_true]
      rw [← Int.mul_assoc, ← pow2_add, Nat.sub_add_cancel hkD]
    · have hgt : D < k := Nat.lt_of_not_le hkD
      simp only [hkD, ite_false, hp k hgt, Int.mul_zero]
  · intro i _ hi0; simp [const, hi0]

theorem invScale2_ne_zero (D : Nat) (p : IntPoly) (hp : p ≠ zero)
    (hbd : ∀ k, D < k → p.coeff k = 0) : invScale2 D p ≠ zero := by
  intro h0
  have h1 := scale2_invScale2 D p hbd
  rw [h0, scale2_zero] at h1
  have hcne : const (pow2 D) ≠ zero := by
    intro hc0
    have := congrArg (fun r => r.coeff 0) hc0
    simp [const, zero] at this
    exact pow2_ne_zero D this
  exact mul_ne_zero hcne hp h1.symm

theorem const_mul_coeff (c : Int) (p : IntPoly) (k : Nat) :
    (mul (const c) p).coeff k = c * p.coeff k := by
  simp only [mul]
  rw [intSum_eq_single (k := 0) (Nat.zero_lt_succ k)]
  · simp [const]
  · intro i _ hi0; simp [const, hi0]

end IntPoly

-- ============================================================================
-- Section 5a: Field of Fractions RatFunc = Frac(Z[t]) = Q(t)
-- ============================================================================

structure RatPair where
  num : IntPoly
  den : IntPoly
  den_ne : den ≠ IntPoly.zero

def ratRel (a b : RatPair) : Prop :=
  IntPoly.mul a.num b.den = IntPoly.mul b.num a.den

theorem ratRel_refl (a : RatPair) : ratRel a a := rfl

theorem ratRel_symm {a b : RatPair} (h : ratRel a b) : ratRel b a := h.symm

theorem ratRel_trans {a b c : RatPair} (hab : ratRel a b) (hbc : ratRel b c) : ratRel a c := by
  unfold ratRel at hab hbc ⊢
  apply IntPoly.mul_left_cancel b.den_ne
  calc IntPoly.mul b.den (IntPoly.mul a.num c.den)
    _ = IntPoly.mul (IntPoly.mul a.num b.den) c.den := by
          rw [← IntPoly.mul_assoc, IntPoly.mul_comm b.den a.num]
    _ = IntPoly.mul (IntPoly.mul b.num a.den) c.den := by rw [hab]
    _ = IntPoly.mul (IntPoly.mul b.num c.den) a.den := by
          rw [IntPoly.mul_assoc, IntPoly.mul_comm a.den c.den, ← IntPoly.mul_assoc]
    _ = IntPoly.mul (IntPoly.mul c.num b.den) a.den := by rw [hbc]
    _ = IntPoly.mul b.den (IntPoly.mul c.num a.den) := by
          rw [IntPoly.mul_comm c.num b.den, IntPoly.mul_assoc]

instance ratSetoid : Setoid RatPair where
  r := ratRel
  iseqv := ⟨ratRel_refl, ratRel_symm, ratRel_trans⟩

def RatFunc : Type := Quotient ratSetoid

namespace RatFunc

def mk (n d : IntPoly) (hd : d ≠ IntPoly.zero) : RatFunc :=
  Quotient.mk ratSetoid ⟨n, d, hd⟩

theorem sound {a b : RatPair} (h : ratRel a b) :
    Quotient.mk ratSetoid a = Quotient.mk ratSetoid b :=
  Quotient.sound h

theorem exact {a b : RatPair} (h : Quotient.mk ratSetoid a = Quotient.mk ratSetoid b) :
    ratRel a b :=
  Quotient.exact h

def zero : RatFunc := mk IntPoly.zero IntPoly.one IntPoly.one_ne_zero
def one : RatFunc := mk IntPoly.one IntPoly.one IntPoly.one_ne_zero

def add : RatFunc → RatFunc → RatFunc :=
  Quotient.lift₂
    (fun a b => mk (IntPoly.add (IntPoly.mul a.num b.den) (IntPoly.mul b.num a.den))
                   (IntPoly.mul a.den b.den) (IntPoly.mul_ne_zero a.den_ne b.den_ne))
    (fun a1 b1 a2 b2 ha hb => by
      change ratRel a1 a2 at ha
      change ratRel b1 b2 at hb
      apply sound; unfold ratRel at ha hb ⊢
      simp only [IntPoly.right_distrib]
      have h1 : IntPoly.mul (IntPoly.mul a1.num b1.den) (IntPoly.mul a2.den b2.den) =
                IntPoly.mul (IntPoly.mul a2.num b2.den) (IntPoly.mul a1.den b1.den) := by
        calc IntPoly.mul (IntPoly.mul a1.num b1.den) (IntPoly.mul a2.den b2.den)
          _ = IntPoly.mul (IntPoly.mul a1.num a2.den) (IntPoly.mul b1.den b2.den) := by
                rw [IntPoly.mul_assoc, ← IntPoly.mul_assoc b1.den a2.den b2.den,
                    IntPoly.mul_comm b1.den a2.den, IntPoly.mul_assoc a2.den b1.den b2.den, ← IntPoly.mul_assoc]
          _ = IntPoly.mul (IntPoly.mul a2.num a1.den) (IntPoly.mul b1.den b2.den) := by rw [ha]
          _ = IntPoly.mul (IntPoly.mul a2.num b2.den) (IntPoly.mul a1.den b1.den) := by
                rw [IntPoly.mul_assoc, IntPoly.mul_comm b1.den b2.den,
                    ← IntPoly.mul_assoc a1.den b2.den b1.den, IntPoly.mul_comm a1.den b2.den,
                    IntPoly.mul_assoc b2.den a1.den b1.den, ← IntPoly.mul_assoc]
      have h2 : IntPoly.mul (IntPoly.mul b1.num a1.den) (IntPoly.mul a2.den b2.den) =
                IntPoly.mul (IntPoly.mul b2.num a2.den) (IntPoly.mul a1.den b1.den) := by
        calc IntPoly.mul (IntPoly.mul b1.num a1.den) (IntPoly.mul a2.den b2.den)
          _ = IntPoly.mul (IntPoly.mul b1.num b2.den) (IntPoly.mul a1.den a2.den) := by
                rw [IntPoly.mul_assoc, IntPoly.mul_comm a2.den b2.den,
                    ← IntPoly.mul_assoc a1.den b2.den a2.den, IntPoly.mul_comm a1.den b2.den,
                    IntPoly.mul_assoc b2.den a1.den a2.den, ← IntPoly.mul_assoc]
          _ = IntPoly.mul (IntPoly.mul b2.num b1.den) (IntPoly.mul a1.den a2.den) := by rw [hb]
          _ = IntPoly.mul (IntPoly.mul b2.num a2.den) (IntPoly.mul a1.den b1.den) := by
                rw [IntPoly.mul_assoc, IntPoly.mul_comm a1.den a2.den,
                    ← IntPoly.mul_assoc b1.den a2.den a1.den, IntPoly.mul_comm b1.den a2.den,
                    IntPoly.mul_assoc a2.den b1.den a1.den, ← IntPoly.mul_assoc,
                    IntPoly.mul_comm b1.den a1.den]
      rw [h1, h2])

def neg : RatFunc → RatFunc :=
  Quotient.lift
    (fun a => mk (IntPoly.neg a.num) a.den a.den_ne)
    (fun a b hab => by
      change ratRel a b at hab
      apply sound; unfold ratRel at hab ⊢
      simp only [IntPoly.neg_mul, hab])

def mul : RatFunc → RatFunc → RatFunc :=
  Quotient.lift₂
    (fun a b => mk (IntPoly.mul a.num b.num) (IntPoly.mul a.den b.den) (IntPoly.mul_ne_zero a.den_ne b.den_ne))
    (fun a1 b1 a2 b2 ha hb => by
      change ratRel a1 a2 at ha
      change ratRel b1 b2 at hb
      apply sound; unfold ratRel at ha hb ⊢
      calc IntPoly.mul (IntPoly.mul a1.num b1.num) (IntPoly.mul a2.den b2.den)
        _ = IntPoly.mul (IntPoly.mul a1.num a2.den) (IntPoly.mul b1.num b2.den) := by
              rw [IntPoly.mul_assoc, ← IntPoly.mul_assoc b1.num a2.den b2.den,
                  IntPoly.mul_comm b1.num a2.den, IntPoly.mul_assoc a2.den b1.num b2.den, ← IntPoly.mul_assoc]
        _ = IntPoly.mul (IntPoly.mul a2.num a1.den) (IntPoly.mul b2.num b1.den) := by rw [ha, hb]
        _ = IntPoly.mul (IntPoly.mul a2.num b2.num) (IntPoly.mul a1.den b1.den) := by
              rw [IntPoly.mul_assoc, ← IntPoly.mul_assoc a1.den b2.num b1.den,
                  IntPoly.mul_comm a1.den b2.num, IntPoly.mul_assoc b2.num a1.den b1.den, ← IntPoly.mul_assoc])

noncomputable def invPair (a : RatPair) : RatFunc :=
  @dite RatFunc (a.num = IntPoly.zero) (Classical.propDecidable _)
    (fun _ => zero) (fun h => mk a.den a.num h)

theorem invPair_eq_zero (a : RatPair) (h : a.num = IntPoly.zero) : invPair a = zero := by
  unfold invPair
  cases Classical.propDecidable (a.num = IntPoly.zero) with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

theorem invPair_eq_mk (a : RatPair) (h : a.num ≠ IntPoly.zero) : invPair a = mk a.den a.num h := by
  unfold invPair
  cases Classical.propDecidable (a.num = IntPoly.zero) with
  | isTrue ht => exact False.elim (h ht)
  | isFalse _ => rfl

noncomputable def inv : RatFunc → RatFunc :=
  Quotient.lift invPair
    (fun a b hab => by
      change ratRel a b at hab
      unfold ratRel at hab
      by_cases ha : a.num = IntPoly.zero
      · have hb : b.num = IntPoly.zero := Classical.byContradiction (fun hbn => by
          rw [ha, IntPoly.zero_mul] at hab
          exact IntPoly.mul_ne_zero hbn a.den_ne hab.symm)
        rw [invPair_eq_zero a ha, invPair_eq_zero b hb]
      · have hb : b.num ≠ IntPoly.zero := by
          intro hbn
          rw [hbn, IntPoly.zero_mul] at hab
          exact IntPoly.mul_ne_zero ha b.den_ne hab
        rw [invPair_eq_mk a ha, invPair_eq_mk b hb]
        apply sound; unfold ratRel
        rw [IntPoly.mul_comm a.den b.num, IntPoly.mul_comm b.den a.num]
        exact hab.symm)

noncomputable def field : Field RatFunc where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply sound; unfold ratRel
    simp only [IntPoly.right_distrib, IntPoly.mul_assoc, IntPoly.add_assoc]
    have h1 : IntPoly.mul a.num (IntPoly.mul b.den (IntPoly.mul c.den (IntPoly.mul a.den (IntPoly.mul b.den c.den)))) =
              IntPoly.mul a.num (IntPoly.mul b.den (IntPoly.mul c.den (IntPoly.mul a.den (IntPoly.mul b.den c.den)))) := rfl
    have h2 : IntPoly.mul b.num (IntPoly.mul a.den (IntPoly.mul c.den (IntPoly.mul a.den (IntPoly.mul b.den c.den)))) =
              IntPoly.mul b.num (IntPoly.mul c.den (IntPoly.mul a.den (IntPoly.mul a.den (IntPoly.mul b.den c.den)))) := by
      congr 1; rw [← IntPoly.mul_assoc a.den c.den, IntPoly.mul_comm a.den c.den, IntPoly.mul_assoc]
    have h3 : IntPoly.mul c.num (IntPoly.mul a.den (IntPoly.mul b.den (IntPoly.mul a.den (IntPoly.mul b.den c.den)))) =
              IntPoly.mul c.num (IntPoly.mul b.den (IntPoly.mul a.den (IntPoly.mul a.den (IntPoly.mul b.den c.den)))) := by
      congr 1; rw [← IntPoly.mul_assoc a.den b.den, IntPoly.mul_comm a.den b.den, IntPoly.mul_assoc]
    rw [h2, h3])
  zero_add := fun x => Quotient.inductionOn x (fun a => by
    apply sound; unfold ratRel
    simp [IntPoly.zero_mul, IntPoly.zero_add, IntPoly.mul_one, IntPoly.one_mul])
  add_zero := fun x => Quotient.inductionOn x (fun a => by
    apply sound; unfold ratRel
    simp [IntPoly.zero_mul, IntPoly.add_zero, IntPoly.mul_one])
  add_left_neg := fun x => Quotient.inductionOn x (fun a => by
    apply sound; unfold ratRel
    simp [IntPoly.neg_mul, IntPoly.add_left_neg, IntPoly.zero_mul])
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply sound
    change IntPoly.mul (IntPoly.add (IntPoly.mul a.num b.den) (IntPoly.mul b.num a.den)) (IntPoly.mul b.den a.den) =
           IntPoly.mul (IntPoly.add (IntPoly.mul b.num a.den) (IntPoly.mul a.num b.den)) (IntPoly.mul a.den b.den)
    rw [IntPoly.add_comm (IntPoly.mul a.num b.den), IntPoly.mul_comm a.den b.den])
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply sound; unfold ratRel
    simp [IntPoly.mul_assoc])
  one_mul := fun x => Quotient.inductionOn x (fun a => by
    apply sound; unfold ratRel
    simp [IntPoly.one_mul])
  mul_one := fun x => Quotient.inductionOn x (fun a => by
    apply sound; unfold ratRel
    simp [IntPoly.mul_one])
  mul_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply sound
    change IntPoly.mul (IntPoly.mul a.num b.num) (IntPoly.mul b.den a.den) =
           IntPoly.mul (IntPoly.mul b.num a.num) (IntPoly.mul a.den b.den)
    rw [IntPoly.mul_comm a.num b.num, IntPoly.mul_comm a.den b.den])
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply sound; unfold ratRel
    have mlc : ∀ u v w : IntPoly, IntPoly.mul u (IntPoly.mul v w) = IntPoly.mul v (IntPoly.mul u w) := by
      intro u v w; rw [← IntPoly.mul_assoc, IntPoly.mul_comm u v, IntPoly.mul_assoc]
    simp only [IntPoly.left_distrib, IntPoly.right_distrib, IntPoly.mul_assoc]
    have h1 : IntPoly.mul a.num (IntPoly.mul b.num (IntPoly.mul c.den (IntPoly.mul a.den (IntPoly.mul b.den (IntPoly.mul a.den c.den))))) =
              IntPoly.mul a.num (IntPoly.mul b.num (IntPoly.mul a.den (IntPoly.mul c.den (IntPoly.mul a.den (IntPoly.mul b.den c.den))))) := by
      congr 1; congr 1
      rw [mlc c.den a.den]
      congr 1; congr 1
      rw [mlc b.den a.den]
    have h2 : IntPoly.mul a.num (IntPoly.mul c.num (IntPoly.mul b.den (IntPoly.mul a.den (IntPoly.mul b.den (IntPoly.mul a.den c.den))))) =
              IntPoly.mul a.num (IntPoly.mul c.num (IntPoly.mul a.den (IntPoly.mul b.den (IntPoly.mul a.den (IntPoly.mul b.den c.den))))) := by
      congr 1; congr 1
      rw [mlc b.den a.den]
      congr 1; congr 1
      rw [mlc b.den a.den]
    rw [h1, h2])
  one_ne_zero := fun h => by
    have he := exact h
    unfold ratRel at he
    simp [IntPoly.one_mul, IntPoly.zero_mul] at he
    exact IntPoly.one_ne_zero he
  mul_inv_cancel := fun x => Quotient.inductionOn x (fun a hne => by
    have han : a.num ≠ IntPoly.zero := by
      intro h0
      apply hne
      apply sound; unfold ratRel
      simp [h0, IntPoly.zero_mul]
    have hinv : inv (Quotient.mk ratSetoid a) = mk a.den a.num han :=
      invPair_eq_mk a han
    rw [hinv]
    apply sound; unfold ratRel
    simp [IntPoly.one_mul, IntPoly.mul_comm])

-- ============================================================================
-- Section 5b: Infinite-Order Field Automorphism sigma2 : t |-> 2t on Q(t)
-- ============================================================================

def sigma2Fun : RatFunc → RatFunc :=
  Quotient.lift
    (fun a => mk (IntPoly.scale2 a.num) (IntPoly.scale2 a.den) (IntPoly.scale2_ne_zero a.den_ne))
    (fun a b hab => by
      change ratRel a b at hab
      apply sound; unfold ratRel at hab ⊢
      rw [← IntPoly.scale2_mul, ← IntPoly.scale2_mul, hab])

noncomputable def pairBound (a : RatPair) : Nat :=
  max (Classical.choose a.num.bound) (Classical.choose a.den.bound)

theorem pairBound_num (a : RatPair) : ∀ k, pairBound a < k → a.num.coeff k = 0 := by
  intro k hk
  exact Classical.choose_spec a.num.bound k (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_lt hk))

theorem pairBound_den (a : RatPair) : ∀ k, pairBound a < k → a.den.coeff k = 0 := by
  intro k hk
  exact Classical.choose_spec a.den.bound k (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_lt hk))

noncomputable def sigma2InvFun : RatFunc → RatFunc :=
  Quotient.lift
    (fun a =>
      let D := pairBound a
      mk (IntPoly.invScale2 D a.num) (IntPoly.invScale2 D a.den)
         (IntPoly.invScale2_ne_zero D a.den a.den_ne (pairBound_den a)))
    (fun a b hab => by
      change ratRel a b at hab
      apply sound; unfold ratRel at hab ⊢
      -- Suffices to show scale2 of both sides are equal (since scale2 is injective!)
      have hsc : IntPoly.scale2 (IntPoly.mul (IntPoly.invScale2 (pairBound a) a.num) (IntPoly.invScale2 (pairBound b) b.den)) =
                 IntPoly.scale2 (IntPoly.mul (IntPoly.invScale2 (pairBound b) b.num) (IntPoly.invScale2 (pairBound a) a.den)) := by
        rw [IntPoly.scale2_mul, IntPoly.scale2_mul,
            IntPoly.scale2_invScale2 (pairBound a) a.num (pairBound_num a),
            IntPoly.scale2_invScale2 (pairBound b) b.den (pairBound_den b),
            IntPoly.scale2_invScale2 (pairBound b) b.num (pairBound_num b),
            IntPoly.scale2_invScale2 (pairBound a) a.den (pairBound_den a)]
        calc IntPoly.mul (IntPoly.mul (IntPoly.const (IntPoly.pow2 (pairBound a))) a.num)
                         (IntPoly.mul (IntPoly.const (IntPoly.pow2 (pairBound b))) b.den)
          _ = IntPoly.mul (IntPoly.mul (IntPoly.const (IntPoly.pow2 (pairBound a)))
                                       (IntPoly.const (IntPoly.pow2 (pairBound b))))
                          (IntPoly.mul a.num b.den) := by
                rw [IntPoly.mul_assoc, ← IntPoly.mul_assoc a.num _ b.den,
                    IntPoly.mul_comm a.num _, IntPoly.mul_assoc _ a.num b.den, ← IntPoly.mul_assoc]
          _ = IntPoly.mul (IntPoly.mul (IntPoly.const (IntPoly.pow2 (pairBound b)))
                                       (IntPoly.const (IntPoly.pow2 (pairBound a))))
                          (IntPoly.mul b.num a.den) := by
                rw [hab, IntPoly.mul_comm (IntPoly.const (IntPoly.pow2 (pairBound a)))]
          _ = IntPoly.mul (IntPoly.mul (IntPoly.const (IntPoly.pow2 (pairBound b))) b.num)
                          (IntPoly.mul (IntPoly.const (IntPoly.pow2 (pairBound a))) a.den) := by
                rw [IntPoly.mul_assoc, ← IntPoly.mul_assoc (IntPoly.const (IntPoly.pow2 (pairBound a))) b.num a.den,
                    IntPoly.mul_comm (IntPoly.const (IntPoly.pow2 (pairBound a))) b.num,
                    IntPoly.mul_assoc b.num _ a.den, ← IntPoly.mul_assoc]
      apply IntPoly.ext; intro k
      have hk := congrArg (fun r => r.coeff k) hsc
      simp only [IntPoly.scale2] at hk
      have hdiff : IntPoly.pow2 k *
          ((IntPoly.mul (IntPoly.invScale2 (pairBound a) a.num) (IntPoly.invScale2 (pairBound b) b.den)).coeff k -
           (IntPoly.mul (IntPoly.invScale2 (pairBound b) b.num) (IntPoly.invScale2 (pairBound a) a.den)).coeff k) = 0 := by
        rw [Int.mul_sub, hk, Int.sub_self]
      rcases Int.mul_eq_zero.mp hdiff with h2 | hsub
      · exact False.elim (IntPoly.pow2_ne_zero k h2)
      · exact Int.sub_eq_zero.mp hsub)

noncomputable def sigma2 : FieldAut RatFunc.field where
  toFun := sigma2Fun
  invFun := sigma2InvFun
  left_inv := fun x => Quotient.inductionOn x (fun a => by
    apply sound
    let a' : RatPair := ⟨IntPoly.scale2 a.num, IntPoly.scale2 a.den, IntPoly.scale2_ne_zero a.den_ne⟩
    let D := pairBound a'
    change IntPoly.mul (IntPoly.invScale2 D (IntPoly.scale2 a.num)) a.den =
           IntPoly.mul a.num (IntPoly.invScale2 D (IntPoly.scale2 a.den))
    have hbn : ∀ k, D < k → a.num.coeff k = 0 := by
      intro k hk
      have h := pairBound_num a' k hk
      simp only [a', IntPoly.scale2] at h
      rcases Int.mul_eq_zero.mp h with h2 | hc
      · exact False.elim (IntPoly.pow2_ne_zero k h2)
      · exact hc
    have hbd : ∀ k, D < k → a.den.coeff k = 0 := by
      intro k hk
      have h := pairBound_den a' k hk
      simp only [a', IntPoly.scale2] at h
      rcases Int.mul_eq_zero.mp h with h2 | hc
      · exact False.elim (IntPoly.pow2_ne_zero k h2)
      · exact hc
    rw [IntPoly.invScale2_scale2 D a.num hbn, IntPoly.invScale2_scale2 D a.den hbd]
    rw [IntPoly.mul_assoc, IntPoly.mul_comm a.num (IntPoly.mul (IntPoly.const (IntPoly.pow2 D)) a.den),
        IntPoly.mul_assoc, IntPoly.mul_comm a.den a.num])
  right_inv := fun x => Quotient.inductionOn x (fun a => by
    apply sound
    change IntPoly.mul (IntPoly.scale2 (IntPoly.invScale2 (pairBound a) a.num)) a.den =
           IntPoly.mul a.num (IntPoly.scale2 (IntPoly.invScale2 (pairBound a) a.den))
    rw [IntPoly.scale2_invScale2 (pairBound a) a.num (pairBound_num a),
        IntPoly.scale2_invScale2 (pairBound a) a.den (pairBound_den a)]
    rw [IntPoly.mul_assoc, IntPoly.mul_comm a.num (IntPoly.mul (IntPoly.const (IntPoly.pow2 (pairBound a))) a.den),
        IntPoly.mul_assoc, IntPoly.mul_comm a.den a.num])
  map_zero := by
    apply sound; unfold ratRel
    simp [IntPoly.scale2_zero, IntPoly.zero_mul]
  map_one := by
    apply sound; unfold ratRel
    simp [IntPoly.scale2_one]
  map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply sound; unfold ratRel
    simp only [IntPoly.scale2_add, IntPoly.scale2_mul])
  map_mul := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply sound; unfold ratRel
    simp only [IntPoly.scale2_mul])

theorem sigma2_iter_t (n : Nat) :
    sigma2.iter n (mk IntPoly.tVar IntPoly.one IntPoly.one_ne_zero) =
    mk (IntPoly.mul (IntPoly.const (IntPoly.pow2 n)) IntPoly.tVar) IntPoly.one IntPoly.one_ne_zero := by
  induction n with
  | zero =>
    apply sound; unfold ratRel
    simp [IntPoly.pow2, IntPoly.mul_one]
    apply IntPoly.ext; intro k
    rw [IntPoly.const_mul_coeff, Int.one_mul]
  | succ n ih =>
    change sigma2Fun (sigma2.iter n (mk IntPoly.tVar IntPoly.one IntPoly.one_ne_zero)) = _
    rw [ih]
    apply sound; unfold ratRel
    simp only [IntPoly.scale2_one, IntPoly.mul_one]
    apply IntPoly.ext; intro k
    simp only [IntPoly.scale2, IntPoly.const_mul_coeff, IntPoly.tVar]
    by_cases hk : k = 1
    · subst hk
      simp only [ite_true, Int.mul_one, IntPoly.pow2]
    · simp [hk]

theorem sigma2_hasInfiniteOrder : sigma2.HasInfiniteOrder := by
  intro n hn
  refine ⟨mk IntPoly.tVar IntPoly.one IntPoly.one_ne_zero, ?_⟩
  rw [sigma2_iter_t]
  intro heq
  have hrel := exact heq
  unfold ratRel at hrel
  simp only [IntPoly.mul_one] at hrel
  have h1 := congrArg (fun p => p.coeff 1) hrel
  simp only [IntPoly.const_mul_coeff, IntPoly.tVar, ite_true, Int.mul_one] at h1
  have hgt := IntPoly.pow2_gt_one hn
  omega

end RatFunc

-- ============================================================================
-- Section 6: Main Theorem — Disproof of Dniester Notebook Problem 2.70
-- ============================================================================

/-- Complete negative resolution of Problem 2.70 (I. V. Lvov) from The Dniester
    Notebook (4th edition, 1993):

    There exists an associative ring `R` (explicitly `R = Q(t)[x; σ]` with
    `σ(t) = 2t`) which is BOTH right primitive and left primitive, yet is
    NEITHER a subdirect product of subdirectly indecomposable right primitive
    rings NOR a subdirect product of subdirectly indecomposable left primitive
    rings. -/
theorem dniester_2_70_disproof :
    ∃ (R : Type) (rR : AssocRing R),
      IsRightPrimitive rR ∧
      IsLeftPrimitive rR ∧
      ¬ IsSubdirectProductOf rR (fun rS => IsSubdirectlyIndecomposable rS ∧ IsRightPrimitive rS) ∧
      ¬ IsSubdirectProductOf rR (fun rS => IsSubdirectlyIndecomposable rS ∧ IsLeftPrimitive rS) :=
  ⟨SkewPoly RatFunc.field,
   SkewPoly.ring RatFunc.sigma2,
   SkewPoly.isRightPrimitive RatFunc.sigma2 RatFunc.sigma2_hasInfiniteOrder,
   SkewPoly.isLeftPrimitive RatFunc.sigma2 RatFunc.sigma2_hasInfiniteOrder,
   SkewPoly.not_subdirectProduct_rightPrimitive RatFunc.sigma2 RatFunc.sigma2_hasInfiniteOrder,
   SkewPoly.not_subdirectProduct_leftPrimitive RatFunc.sigma2 RatFunc.sigma2_hasInfiniteOrder⟩

end Dniester270

#print axioms Dniester270.dniester_2_70_disproof


