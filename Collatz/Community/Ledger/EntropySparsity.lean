import Mathlib

/-! Entropy-cap support sparsity (lean-bd8fbaabb625).

Abstract finite interface: entropy cap `E ≤ 1.511`, phase parameter
`sigma = 5/2`, and finite-support pigeonhole arithmetic (a support
whose atoms each carry mass at least `a` and total mass at most `1`
has cardinality at most `1/a`).  Concrete phase-set identification
and any sparse-reverse/Collatz conclusion remain unproved. -/

namespace EntropySparsity

open Finset

/-- Entropy cap constant from the part, as an exact rational. -/
def cap : ℚ := 1511 / 1000

/-- Phase parameter `sigma = 5/2`. -/
def sigma : ℚ := 5 / 2

theorem cap_lt_sigma : cap < sigma := by norm_num [cap, sigma]

theorem cap_pos : 0 < cap := by norm_num [cap]

/-- Gap between cap and sigma, exact. -/
theorem sigma_sub_cap : sigma - cap = 989 / 1000 := by
  norm_num [cap, sigma]

/-- An entropy below the cap is below sigma with the full gap
    to spare: no pigeonhole forcing at `sigma = 5/2` from the
    cap alone. -/
theorem lt_sigma_of_le_cap {E : ℚ} (hE : E ≤ cap) :
    E + 989 / 1000 ≤ sigma := by
  have h := sigma_sub_cap
  linarith

/-- Support sparsity pigeonhole: if every support atom carries
    mass at least `a > 0` and total mass is at most `1`, then
    `card * a ≤ 1`. -/
theorem card_mul_le_one {ι : Type*} (s : Finset ι) (mass : ι → ℚ)
    {a : ℚ} (ha : ∀ i ∈ s, a ≤ mass i)
    (htotal : ∑ i ∈ s, mass i ≤ 1) :
    s.card * a ≤ 1 := by
  calc s.card * a = ∑ _i ∈ s, a := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, mass i := Finset.sum_le_sum ha
    _ ≤ 1 := htotal

/-- Cardinality form: support size is at most `1 / a`. -/
theorem card_le_inv {ι : Type*} (s : Finset ι) (mass : ι → ℚ)
    {a : ℚ} (ha0 : 0 < a) (ha : ∀ i ∈ s, a ≤ mass i)
    (htotal : ∑ i ∈ s, mass i ≤ 1) :
    s.card ≤ 1 / a := by
  have h := card_mul_le_one s mass ha htotal
  rw [le_div_iff₀ ha0]
  calc (s.card : ℚ) * a ≤ 1 := h
    _ = 1 := by ring

/-- Contrapositive pigeonhole: a support larger than `1/a`
    cannot have all atoms of mass at least `a` within total `1`;
    some atom is light. -/
theorem exists_light_atom {ι : Type*} (s : Finset ι) (mass : ι → ℚ)
    {a : ℚ} (ha0 : 0 < a) (htotal : ∑ i ∈ s, mass i ≤ 1)
    (hcard : 1 / a < s.card) :
    ∃ i ∈ s, mass i < a := by
  by_contra h
  push_neg at h
  exact not_lt_of_ge (card_le_inv s mass ha0 h htotal) hcard

/-- Threshold arithmetic at the cap: `1 / cap` lies strictly
    between `0.66` and `0.67` (exact rational bounds). -/
theorem inv_cap_bounds : 66 / 100 < 1 / cap ∧ 1 / cap < 67 / 100 := by
  norm_num [cap]

theorem sanity : cap = 1511 / 1000 ∧ sigma = 5 / 2
    ∧ cap + 989 / 1000 = sigma := by
  norm_num [cap, sigma]

end EntropySparsity
