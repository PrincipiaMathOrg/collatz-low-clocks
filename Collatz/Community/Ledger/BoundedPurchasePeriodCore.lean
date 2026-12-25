import Mathlib

namespace BoundedPurchasePeriod

/-- Period scale: `2^37 * 3^15` exact value, and both factors
divide it. -/
theorem period_scale :
    (2 : ℕ) ^ 37 * 3 ^ 15 = 1972098761547055104 ∧
    2 ^ 37 ∣ 2 ^ 37 * 3 ^ 15 ∧ 3 ^ 15 ∣ 2 ^ 37 * 3 ^ 15 := by
  refine ⟨by norm_num, Dvd.intro _ rfl, ?_⟩
  exact ⟨2 ^ 37, by ring⟩

/-- Periodicity transport form: if a property is periodic with
period `L` (hypothesis), it holds at `x + L` iff at `x`. -/
theorem periodic_transport {P : ℕ → Prop} {L : ℕ}
    (hper : ∀ x, P (x + L) ↔ P x) (x : ℕ) :
    P (x + L) ↔ P x :=
  hper x

/-- Stock-union equivalence form: membership in a union of stock
families is the disjunction of memberships, for two families; the
49-stock identification is an explicit unproved input. -/
theorem stock_union_iff {α : Type*} {A B : Set α} {x : α} :
    x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B :=
  Set.mem_union x A B

/-- Modulus reduction form: `L / gcd(L, s)` divides `L` when
`gcd(L, s)` is positive, via exact division arithmetic. -/
theorem reduced_modulus_dvd {L s : ℕ} (hL : 0 < L) :
    L / Nat.gcd L s ∣ L := by
  exact ⟨Nat.gcd L s, (Nat.div_mul_cancel (Nat.gcd_dvd_left L s)).symm⟩

/-- Finite stock form: a property checked at each of 49 stocks
(hypothesis) holds at a selected stock index below 49. -/
theorem forty_nine_stocks {P : ℕ → Prop}
    (h : ∀ i, i < 49 → P i) {i : ℕ} (hi : i < 49) : P i :=
  h i hi

/-- Conditional package: periodicity plus union equivalence. -/
theorem period_package {P : ℕ → Prop} {L : ℕ} {α : Type*}
    {A B : Set α} {x : α}
    (hper : ∀ y, P (y + L) ↔ P y) (y : ℕ) :
    (P (y + L) ↔ P y) ∧ (x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B) :=
  ⟨hper y, Set.mem_union x A B⟩

end BoundedPurchasePeriod
