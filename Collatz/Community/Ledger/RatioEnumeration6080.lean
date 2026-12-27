import Mathlib

namespace CollatzConjecture.RatioEnumeration6080

/-- `9/2 ≤ 3^o / 2^c ≤ 28/5` in cleared-denominator Nat form. -/
def InBand (c o : ℕ) : Prop := 9 * 2 ^ c ≤ 2 * 3 ^ o ∧ 5 * 3 ^ o ≤ 28 * 2 ^ c

instance (c o : ℕ) : Decidable (InBand c o) := by
  unfold InBand; infer_instance

/-- Exactly four pairs with `60 ≤ c ≤ 80`, `o ≤ 60` lie in the band. -/
theorem enumeration_finite :
    ∀ c ∈ Finset.Icc 60 80, ∀ o ∈ Finset.Icc 0 60, InBand c o →
      (c, o) = (61, 40) ∨ (c, o) = (69, 45) ∨
      (c, o) = (77, 50) ∨ (c, o) = (80, 52) := by
  decide

/-- For `o ≥ 61` and `c ≤ 80` the ratio already exceeds the band:
`5 * 3^61 > 28 * 2^80`, and both sides are monotone. -/
theorem no_large_o {c o : ℕ} (hc : c ≤ 80) (ho : 61 ≤ o) : ¬ InBand c o := by
  intro h
  obtain ⟨-, hband⟩ := h
  have h1 : 5 * 3 ^ 61 ≤ 5 * 3 ^ o :=
    Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) ho)
  have h2 : 28 * 2 ^ c ≤ 28 * 2 ^ 80 :=
    Nat.mul_le_mul_left 28 (Nat.pow_le_pow_right (by norm_num) hc)
  have h3 : 28 * 2 ^ 80 < 5 * 3 ^ 61 := by norm_num
  omega

/-- Full enumeration for `60 ≤ c ≤ 80`, any `o`. -/
theorem enumeration {c o : ℕ} (hc1 : 60 ≤ c) (hc2 : c ≤ 80) (h : InBand c o) :
    (c, o) = (61, 40) ∨ (c, o) = (69, 45) ∨
    (c, o) = (77, 50) ∨ (c, o) = (80, 52) := by
  by_cases ho : o ≤ 60
  · exact enumeration_finite c (Finset.mem_Icc.mpr ⟨hc1, hc2⟩) o
      (Finset.mem_Icc.mpr ⟨Nat.zero_le o, ho⟩) h
  · exact absurd h (no_large_o hc2 (by omega))

/-- The four listed pairs indeed lie in the band; `(61,40)` ratio
`3^40 / 2^61 ≈ 5.272547` is between `5272546/10^6` and `5272547/10^6`. -/
theorem listed_in_band : InBand 61 40 ∧ InBand 69 45 ∧
    InBand 77 50 ∧ InBand 80 52 ∧
    (5272546 : ℚ) / 1000000 < 3 ^ 40 / 2 ^ 61 ∧
    (3 : ℚ) ^ 40 / 2 ^ 61 < 5272547 / 1000000 := by
  refine ⟨⟨by norm_num [InBand], by norm_num [InBand]⟩,
    ⟨by norm_num [InBand], by norm_num [InBand]⟩,
    ⟨by norm_num [InBand], by norm_num [InBand]⟩,
    ⟨by norm_num [InBand], by norm_num [InBand]⟩, by norm_num, by norm_num⟩

/-- Tariff threshold: `f < R / 5` (factor five) implies strict `f < R`
for positive `R`; the converse is false in general. -/
theorem tariff_factor_five {f R : ℚ} (hR : 0 < R) (h : f < R / 5) :
    f < R ∧ R / 5 < R := by
  constructor <;> linarith

end CollatzConjecture.RatioEnumeration6080
