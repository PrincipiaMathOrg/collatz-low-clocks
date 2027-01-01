import Mathlib

/-!
# Signed seed margin quantification, slice 3

Part `lean-3df49b84d0fd`, staged remainder after
`SignedSeedCrtCore` and `SignedSeedMarginCore` landed
(note `n-68146dbcab`).

Exact quantification of the donor margin: the per-step ratio
`3/2` satisfies `(3/2)^10 > 2^5`, hence at the stated horizon
`s = 3000`, `(3/2)^3000 > 2^1500`, which in particular exceeds
the claimed `617`-bit margin; equivalently the donor ratio
`(2/3)^3000 < 2^(-1500)`.  Also the donor ratio decays
cofinally: for every positive rational bound some horizon
beats it, and the margin is monotone in the horizon.

Explicit remaining, not proved here: the signed seed
instantiation, verification that the physical donor ratio is
`(2/3)^s` at `s = 3000`, and the Source guard, toward the
H1 cofinal purchase exact statement and hence
`noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not
proved.
-/

namespace SignedSeedMarginQuantCore

/-- Ten donor steps gain more than five bits. -/
theorem ten_step_gain : (2 : ℚ) ^ 5 < (3 / 2) ^ 10 := by norm_num

/-- At horizon `3000` the gain exceeds `2^1500`. -/
theorem margin_3000 : (2 : ℚ) ^ 1500 < (3 / 2) ^ 3000 := by
  have h : ((2 : ℚ) ^ 5) ^ 300 < ((3 / 2) ^ 10) ^ 300 :=
    pow_lt_pow_left₀ ten_step_gain (by positivity) (by norm_num)
  have e1 : ((2 : ℚ) ^ 5) ^ 300 = (2 : ℚ) ^ 1500 := by
    rw [← pow_mul]
  have e2 : ((3 / 2 : ℚ) ^ 10) ^ 300 = (3 / 2) ^ 3000 := by
    rw [← pow_mul]
  rwa [e1, e2] at h

/-- In particular the gain exceeds the claimed 617-bit margin. -/
theorem margin_617 : (2 : ℚ) ^ 617 < (3 / 2) ^ 3000 := by
  have h : (2 : ℚ) ^ 617 ≤ (2 : ℚ) ^ 1500 := by
    apply pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
    norm_num
  exact lt_of_le_of_lt h margin_3000

/-- Donor-ratio form: `(2/3)^3000 < 2^(-1500)`. -/
theorem donor_3000 : (2 / 3 : ℚ) ^ 3000 < ((2 : ℚ) ^ 1500)⁻¹ := by
  have h := margin_3000
  have hpos : (0 : ℚ) < (2 : ℚ) ^ 1500 := by positivity
  have hpos2 : (0 : ℚ) < (3 / 2 : ℚ) ^ 3000 := by positivity
  have e : (2 / 3 : ℚ) ^ 3000 = ((3 / 2) ^ 3000)⁻¹ := by
    rw [← inv_pow]; norm_num
  rw [e]
  exact inv_strictAnti₀ hpos h

/-- Margin is monotone in the horizon. -/
theorem margin_mono {s t : ℕ} (h : s ≤ t) :
    (3 / 2 : ℚ) ^ s ≤ (3 / 2) ^ t :=
  pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) h

/-- Donor ratio decays cofinally below any positive bound. -/
theorem donor_cofinal (ε : ℚ) (hε : 0 < ε) :
    ∃ s : ℕ, (2 / 3 : ℚ) ^ s < ε := by
  have hlim : Filter.Tendsto (fun s : ℕ => (2 / 3 : ℚ) ^ s)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have := hlim.eventually (gt_mem_nhds hε)
  obtain ⟨s, hs⟩ := Filter.Eventually.exists this
  exact ⟨s, hs⟩

/-- Wallet form: a donor price below `2^(-1500)` of the buyer
scale is paid by any wallet covering the buyer scale, at the
quantified horizon. -/
theorem wallet_pays_quantified {donor buyer wallet : ℚ}
    (hbuyer : 0 < buyer)
    (hdonor : donor ≤ (2 / 3 : ℚ) ^ 3000 * buyer)
    (hwallet : buyer ≤ wallet) :
    donor < wallet := by
  have h1 : (2 / 3 : ℚ) ^ 3000 * buyer
      < ((2 : ℚ) ^ 1500)⁻¹ * buyer :=
    mul_lt_mul_of_pos_right donor_3000 hbuyer
  have h2 : ((2 : ℚ) ^ 1500)⁻¹ * buyer ≤ buyer := by
    have hi : ((2 : ℚ) ^ 1500)⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      exact one_le_pow₀ (by norm_num)
    nlinarith [hbuyer.le, hi]
  linarith

end SignedSeedMarginQuantCore
