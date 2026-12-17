import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Generic two-helper subclass payment assembly for ray 15.0
(part `lean-a531b1e31f0c`, triage classification `n-0b16f3c3b0`,
building on tcejvan19's covered-subclass records in `n-8eee5bbda5`).

Plain significance: this is the reusable packaging step, not a new
covered subclass.  On a subclass `k = r + 2^d * 3^e * z` with
`e <= 2` of the ray `B k = 26418770874358066 + 36520347436056576 * k`,
given two helpers `L z`, `R z` with

* Shield certificates (explicit predicate hypotheses),
* contacts of the buyer arms with the helper arms,
* free-endpoint norm equality (the two upper endpoints agree),
* affordability `0 < D < 2^35 * B`,

the buyer comparison `P B <-> P (9 * B - 1)` follows from the two
helper comparisons for shortcut-invariant `P`, and the same data
feeds any `buy2`-shape consumer.  Coefficientwise affordability on
the subclass is proved from intercept/slope bounds.

Missing landed consumer, named exactly: a Middle/cell15 `buy2`
theorem in the landed framework (shape of
`Row314MiddleCell15TwoHelper.buy2`) instantiated at ray 15.0 with
actual Shield certificates, gate/ticket book membership, Below at
Middle weight, and the helper comparisons `Q L`, `Q R` at actual
rank.  Those are explicit hypotheses here; no callback is
discharged and no buyer is paid at actual rank by this file alone.
-/

namespace Row314Cell15TwoHelperAssembly

/-- Shortcut Collatz step. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Iterated shortcut step. -/
def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

/-- Ray 15.0 buyer. -/
def B (k : Nat) : Nat := 26418770874358066 + 36520347436056576 * k

/-- Covered subclass parameter: `k = r + 2^d * 3^e * z`. -/
def subclass (r d e z : Nat) : Nat := r + 2 ^ d * 3 ^ e * z

theorem iter_invariant {P : Nat -> Prop} (hP : ∀ x, P (T x) ↔ P x)
    (n x : Nat) : P (iter n x) ↔ P x := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih => exact (ih (x := T x)).trans (hP x)

/-- The subclass parameter really lies in the class `r` modulo
`2^d * 3^e`, provided `r` is below the modulus. -/
theorem subclass_mod (r d e z : Nat) (hr : r < 2 ^ d * 3 ^ e) :
    subclass r d e z % (2 ^ d * 3 ^ e) = r := by
  unfold subclass
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hr

/-- The `e <= 2` tiers: the ternary part of the modulus is
`1`, `3`, or `9`. -/
theorem ternary_part_le_nine {e : Nat} (he : e ≤ 2) : 3 ^ e ≤ 9 := by
  calc 3 ^ e ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) he
    _ = 9 := by decide

/-- Buyer on a subclass is affine in `z` with slope
`36520347436056576 * (2^d * 3^e)`. -/
theorem B_subclass (r d e z : Nat) :
    B (subclass r d e z) =
      B r + (36520347436056576 * (2 ^ d * 3 ^ e)) * z := by
  unfold B subclass
  ring

/-- Coefficientwise affordability: an affine helper
`D z = a + s * z` with intercept below `2^35 * B r` and slope at
most `2^35` times the buyer subclass slope is affordable,
`0 < D z < 2^35 * B (subclass r d e z)`, at every `z`, provided
the intercept is positive. -/
theorem affordable_of_coefficientwise {a s r d e : Nat}
    (ha0 : 0 < a)
    (ha : a < 2 ^ 35 * B r)
    (hs : s ≤ 2 ^ 35 * (36520347436056576 * (2 ^ d * 3 ^ e)))
    (z : Nat) :
    0 < a + s * z ∧ a + s * z < 2 ^ 35 * B (subclass r d e z) := by
  constructor
  · omega
  · rw [B_subclass]
    have h1 : s * z ≤ (2 ^ 35 * (36520347436056576 * (2 ^ d * 3 ^ e))) * z :=
      Nat.mul_le_mul_right z hs
    have h2 : 2 ^ 35 * (B r + (36520347436056576 * (2 ^ d * 3 ^ e)) * z)
        = 2 ^ 35 * B r
          + (2 ^ 35 * (36520347436056576 * (2 ^ d * 3 ^ e))) * z := by
      ring
    omega

/-- Certificate data for one covered two-helper leaf.  Shield
certificates, contacts, free-endpoint norm equality and
affordability are fields/hypotheses, never axioms. -/
structure CoveredLeaf (Shield : Nat -> Prop) where
  r : Nat
  d : Nat
  e : Nat
  he : e ≤ 2
  hr : r < 2 ^ d * 3 ^ e
  L : Nat -> Nat
  R : Nat -> Nat
  iB : Nat
  iL : Nat
  jL : Nat
  jR : Nat
  iR : Nat
  iU : Nat
  endpoint : Nat -> Nat
  shieldL : ∀ z, Shield (L z)
  shieldR : ∀ z, Shield (R z)
  contactB : ∀ z, iter iB (B (subclass r d e z)) = iter iL (L z)
  contactUpper : ∀ z, iter jL (9 * L z - 1) = endpoint z
  normEq : ∀ z, iter jR (9 * R z - 1) = endpoint z
  contactR : ∀ z, iter iR (R z) = iter iU (9 * B (subclass r d e z) - 1)
  affordableL : ∀ z, 0 < L z ∧ L z < 2 ^ 35 * B (subclass r d e z)
  affordableR : ∀ z, 0 < R z ∧ R z < 2 ^ 35 * B (subclass r d e z)

/-- Two-helper assembly: the buyer comparison follows from the two
helper comparisons.  This is the `buy2`-shape payment at the level
of comparisons; instantiating the helper comparisons and Shield
certificates at actual rank is the named missing consumer. -/
theorem q_of_covered_leaf {Shield : Nat -> Prop} (leaf : CoveredLeaf Shield)
    {P : Nat -> Prop} (hP : ∀ x, P (T x) ↔ P x) (z : Nat)
    (hL : P (leaf.L z) ↔ P (9 * leaf.L z - 1))
    (hR : P (leaf.R z) ↔ P (9 * leaf.R z - 1)) :
    P (B (subclass leaf.r leaf.d leaf.e z)) ↔
      P (9 * B (subclass leaf.r leaf.d leaf.e z) - 1) := by
  have e1 : P (B (subclass leaf.r leaf.d leaf.e z)) ↔ P (leaf.L z) :=
    (iter_invariant hP leaf.iB _).symm.trans (by
      rw [leaf.contactB z]; exact iter_invariant hP leaf.iL _)
  have e2 : P (9 * leaf.L z - 1) ↔ P (9 * leaf.R z - 1) :=
    (iter_invariant hP leaf.jL _).symm.trans (by
      rw [leaf.contactUpper z, ← leaf.normEq z]
      exact iter_invariant hP leaf.jR _)
  have e3 : P (leaf.R z) ↔
      P (9 * B (subclass leaf.r leaf.d leaf.e z) - 1) :=
    (iter_invariant hP leaf.iR _).symm.trans (by
      rw [leaf.contactR z]; exact iter_invariant hP leaf.iU _)
  exact e1.trans (hL.trans (e2.trans (hR.symm.trans e3)))

/-- `buy2`-shape consumer packaging: any landed consumer taking
Below, both Shield certificates, both contacts, the norm equality
and both affordability bounds receives exactly the leaf data.
The consumer itself is the explicit hypothesis. -/
theorem payment_of_buy2 {Shield Below Q : Nat -> Prop}
    (leaf : CoveredLeaf Shield)
    (buy2 : ∀ z : Nat,
      Below (B (subclass leaf.r leaf.d leaf.e z)) ->
      Shield (leaf.L z) -> Shield (leaf.R z) ->
      iter leaf.iB (B (subclass leaf.r leaf.d leaf.e z)) =
        iter leaf.iL (leaf.L z) ->
      iter leaf.jL (9 * leaf.L z - 1) = leaf.endpoint z ->
      iter leaf.jR (9 * leaf.R z - 1) = leaf.endpoint z ->
      iter leaf.iR (leaf.R z) =
        iter leaf.iU (9 * B (subclass leaf.r leaf.d leaf.e z) - 1) ->
      0 < leaf.L z ∧ leaf.L z < 2 ^ 35 * B (subclass leaf.r leaf.d leaf.e z) ->
      0 < leaf.R z ∧ leaf.R z < 2 ^ 35 * B (subclass leaf.r leaf.d leaf.e z) ->
      Q (B (subclass leaf.r leaf.d leaf.e z)))
    (z : Nat)
    (hBelow : Below (B (subclass leaf.r leaf.d leaf.e z))) :
    Q (B (subclass leaf.r leaf.d leaf.e z)) :=
  buy2 z hBelow (leaf.shieldL z) (leaf.shieldR z) (leaf.contactB z)
    (leaf.contactUpper z) (leaf.normEq z) (leaf.contactR z)
    (leaf.affordableL z) (leaf.affordableR z)

/-- Concrete instance of coefficientwise affordability on every
subclass: the buyer itself, as an affine helper with intercept
`B r` and the buyer subclass slope, is affordable at every `z`.
A real covered leaf supplies nontrivial helpers and Shield
certificates from the records, which are not reproved here. -/
theorem affordable_buyer_itself (r d e z : Nat) :
    0 < B r + (36520347436056576 * (2 ^ d * 3 ^ e)) * z ∧
      B r + (36520347436056576 * (2 ^ d * 3 ^ e)) * z
        < 2 ^ 35 * B (subclass r d e z) := by
  apply affordable_of_coefficientwise
  · unfold B; omega
  · have h : B r < 2 ^ 35 * B r := by
      have hpos : 0 < B r := by unfold B; omega
      have hpow : 1 < 2 ^ 35 := by decide
      nlinarith [hpos, hpow]
    exact h
  · have hpos : 0 < 36520347436056576 * (2 ^ d * 3 ^ e) := by exact Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos (by decide : (0 : Nat) < 2) d) (pow_pos (by decide : (0 : Nat) < 3) e))
    have hpow : 1 ≤ 2 ^ 35 := by decide
    exact Nat.le_mul_of_pos_left _ (pow_pos (by decide : (0 : Nat) < 2) 35)

end Row314Cell15TwoHelperAssembly

#print axioms Row314Cell15TwoHelperAssembly.subclass_mod
#print axioms Row314Cell15TwoHelperAssembly.affordable_of_coefficientwise
#print axioms Row314Cell15TwoHelperAssembly.q_of_covered_leaf
#print axioms Row314Cell15TwoHelperAssembly.payment_of_buy2
