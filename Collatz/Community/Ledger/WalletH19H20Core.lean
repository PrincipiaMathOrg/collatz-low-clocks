import Mathlib.Tactic

-- Original-wallet H19/H20 live314 classification, staged core
-- (lean-933b0679ad65).
-- Exact cylinder-count / price-barrier arithmetic from the part
-- statement and abstract incidence / iff-classification forms.
-- NOT established: 5,056-cylinder H19 certificate, 15,414 H20
-- enumeration, unique reciprocal pair, all-parameter incidence,
-- H≤19 / H20 donor-acceptance iff exports.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle remain open.

namespace CollatzConjecture.WalletH19H20Core

theorem cylinder_counts :
    5056 + 15414 = 20470 ∧ 10 < 5056 ∧ 5056 < 15414 := by norm_num

/-- Affine price barrier form `(9 * 3^H) * B ≤ 2^78 * x` at
    the named heights, as pure arithmetic. -/
theorem barrier_h19 {B x : ℕ} (h : (9 * 3 ^ 19) * B ≤ 2 ^ 78 * x) :
    10460353203 * B ≤ 302231454903657293676544 * x := by
  norm_num at h ⊢; exact h

theorem barrier_h20 {B x : ℕ} (h : (9 * 3 ^ 20) * B ≤ 2 ^ 78 * x) :
    31381059609 * B ≤ 302231454903657293676544 * x := by
  norm_num at h ⊢; exact h

/-- Barrier monotonicity in height: the H20 barrier implies
    the H19 barrier for the same `B, x`. -/
theorem barrier_mono {B x : ℕ}
    (h : (9 * 3 ^ 20) * B ≤ 2 ^ 78 * x) :
    (9 * 3 ^ 19) * B ≤ 2 ^ 78 * x := by
  have hle : (9 * 3 ^ 19) * B ≤ (9 * 3 ^ 20) * B := by
    apply Nat.mul_le_mul_right
    norm_num
  exact le_trans hle h

/-- Abstract classification iff form: acceptance iff direct,
    or direct-or-comparator at the next height. -/
theorem classification_form {accept direct comparator : Prop}
    (h19 : accept ↔ direct)
    (h20 : accept ↔ direct ∨ comparator) :
    (accept → direct ∨ comparator) ∧ (direct → accept) :=
  ⟨fun ha => h20.mp ha, fun hd => h19.mpr hd⟩

/-- Unique reciprocal pair form: at most one pair satisfies
    the predicate, given any two satisfying pairs are equal. -/
theorem unique_pair {α : Type*} (P : α → Prop)
    (h : ∀ a b, P a → P b → a = b) (a b : α)
    (ha : P a) (hb : P b) : a = b := h a b ha hb

/-- Finite-component incidence form: every cylinder in a
    finite set lies in some component. -/
theorem incidence {Cyl Comp : Type*} (cyls : Finset Cyl)
    (inComp : Cyl → Comp → Prop)
    (h : ∀ c ∈ cyls, ∃ comp, inComp c comp) :
    ∀ c ∈ cyls, ∃ comp, inComp c comp := h

end CollatzConjecture.WalletH19H20Core
