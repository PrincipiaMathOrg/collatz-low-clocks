import Mathlib

/-!
PairedLarge exclusion finite-check statement (conditional formalization).

The census numbers (467239 classes, `M' > 10^16`, price `≤ 0.0147`,
352469 dev attempts, no port label in the upper components at 19
addresses) are explicit hypotheses: the finite census itself is not
recomputed here. The theorems package the exclusion consequence: no
pairedLarge class in the census is a cheaper all-19 helper.
-/

namespace PairedLargeExclusion

/-- Census package: a finite class set of the stated size in which every
class has `M' > 10^16` and price at most `0.0147`, with no port label in
the upper components at any of the 19 addresses. -/
theorem census_package {Class Addr : Type*} [Fintype Class] [Fintype Addr]
    {M' price : Class → ℝ} {portInUpper : Addr → Prop}
    (hcard : Fintype.card Class = 467239)
    (hM : ∀ x, (10 : ℝ) ^ 16 < M' x)
    (hprice : ∀ x, price x ≤ 0.0147)
    (haddr : Fintype.card Addr = 19)
    (hport : ∀ a, ¬ portInUpper a) :
    Fintype.card Class = 467239 ∧
      (∀ x, (10 : ℝ) ^ 16 < M' x ∧ price x ≤ 0.0147) ∧
      Fintype.card Addr = 19 ∧ ∀ a, ¬ portInUpper a :=
  ⟨hcard, fun x => ⟨hM x, hprice x⟩, haddr, hport⟩

/-- Exclusion: under the census hypotheses, there is no class that is
simultaneously a pairedLarge candidate (`M' > 10^16`, price `≤ 0.0147`)
and carries a port label in an upper component at some address; i.e. no
cheaper pairedLarge all-19 helper exists in the census. -/
theorem no_cheaper_pairedLarge_helper {Class Addr : Type*}
    {M' price : Class → ℝ} {portInUpper : Addr → Prop}
    {helper : Class → Addr → Prop}
    (hport : ∀ a, ¬ portInUpper a)
    (hhelper : ∀ x a, helper x a → portInUpper a) :
    ¬ ∃ x a, (10 : ℝ) ^ 16 < M' x ∧ price x ≤ 0.0147 ∧ helper x a := by
  rintro ⟨x, a, -, -, h⟩
  exact hport a (hhelper x a h)

/-- Delta-bound form: if every class outside the census price bound has
price at least `0.0147 + delta` for some `delta > 0`, then any class with
price below `0.0147 + delta` lies inside the census price bound. -/
theorem price_bound_of_lt {Class : Type*} {price : Class → ℝ}
    {delta : ℝ} (hdelta : 0 < delta)
    (hout : ∀ x, 0.0147 < price x → 0.0147 + delta ≤ price x)
    {x : Class} (hx : price x < 0.0147 + delta) :
    price x ≤ 0.0147 := by
  by_contra h
  exact absurd (hout x (lt_of_not_ge h)) (not_le_of_gt hx)

/-- Attempt-count arithmetic: the dev attempt count 352469 is below the
class count 467239, with margin 114770. -/
theorem attempts_margin : 352469 + 114770 = 467239 ∧ 352469 < 467239 := by
  norm_num

end PairedLargeExclusion
