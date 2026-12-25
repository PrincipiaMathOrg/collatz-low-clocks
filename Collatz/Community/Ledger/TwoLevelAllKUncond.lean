import Mathlib
import Collatz.Community.Ledger.TwoLevelAllK
import Collatz.Community.Ledger.TwoLevelSparse136
import Collatz.Community.Ledger.ErichouMeasure136T2

/-!
# Two-level cycles for every `K ≥ 10^10`: the `TwoLevelAllK` headline without its hypothesis

`TwoLevelAllK.two_level_all_K` (Dingus201 / Pandoro438 for @mali) assumes the Rhin-type measure
`3^(-14)/q^14 ≤ |q log₂ 3 - p|`. With the proved two-sided measure
`ErichouMeasure136T2.two_sided_136` (`c = 10^(-68)`, `μ = 68/5`, every `q ≥ 1`) the same engines give,
for a two-level `3x+1` cycle with `K ≥ 10^10` and no hypothesis:
(b) more than `K / (4 (68/5 + 5)^2 (log K)^2) = K / (1383.84 (log K)^2)` states on each level
    (`TwoLevelSparse136` for `K > 10^2000`, `TwoLevelUpTo2000` below);
(a) more than `K / 7200` rank-order level switches once `K > 10^3700`
    (`SwitchDensityAllK.no_two_level_cycle_switch_measure`: `⌈68/5⌉₊ = 14` keeps `tauDen = 7200`;
    the onset at `c = 10^(-68)` is below `10^3700`).
Between `10^2000` and `10^3700` only (b) is claimed. This does **not** prove `noNontrivialCycle`.
-/

namespace CollatzConjecture.TwoLevelAllKUncond

open Finset

set_option maxRecDepth 100000

theorem big1 : 5832 * 720 ^ (4 * (14 + 1)) * (2 * 10 ^ 68) ^ 3 < 10 ^ 3700 := by decide +kernel

theorem big2 : 189 * 1020 ^ (2 * (14 + 1) * (14 + 1 + 2)) * (2 * 10 ^ 68) ^ (2 * (14 + 1) + 1) <
    10 ^ 3700 := by decide +kernel

theorem tauDen136 : SwitchDensityAllK.tauDen ((68 : ℝ) / 5) = 7200 := by
  unfold SwitchDensityAllK.tauDen
  rw [TwoLevelSparse136.ceil_mu]
  norm_num

set_option maxRecDepth 100000 in
/-- The onset of `SwitchDensityAllK` at `c = 10^(-68)`, `μ = 68/5` is below `10^3700`. -/
theorem onset_lt {K : ℕ} (hK : 10 ^ 3700 ≤ K) :
    SwitchDensityAllK.onset ((10 : ℝ) ^ (-68 : ℤ)) ((68 : ℝ) / 5) < K := by
  unfold SwitchDensityAllK.onset
  rw [TwoLevelSparse136.ceil_mu]
  have hc : (10 : ℝ) ^ (-68 : ℤ) = 1 / 10 ^ 68 := by norm_num
  have hmin : min ((10 : ℝ) ^ (-68 : ℤ)) 1 = 1 / 10 ^ 68 := by
    rw [hc]; exact min_eq_left (by norm_num)
  rw [hmin]
  have hl2 := Real.log_two_gt_d9
  have hx : (0 : ℝ) < 1 / 10 ^ 68 * Real.log 2 := by positivity
  have hw : (1 : ℝ) ≤ ((2 * 10 ^ 68 : ℕ) : ℝ) * (1 / 10 ^ 68 * Real.log 2) := by
    have e : ((2 * 10 ^ 68 : ℕ) : ℝ) * (1 / 10 ^ 68 * Real.log 2) = 2 * Real.log 2 := by
      push_cast; field_simp; norm_num
    rw [e]; linarith
  rw [max_lt_iff]
  constructor
  · have hb := lt_of_lt_of_le big1 hK
    have hu : (5832 : ℝ) = ((5832 : ℕ) : ℝ) := by norm_num
    have hv : (48 * ((14 + 1 : ℕ) : ℝ)) = ((720 : ℕ) : ℝ) := by norm_num
    exact TwoLevelAllK.div_bound (n := 4 * (14 + 1)) (m := 3) hu hv hx hw hb
  · have hb := lt_of_lt_of_le big2 hK
    have hu : (189 : ℝ) = ((189 : ℕ) : ℝ) := by norm_num
    have hv : (4 * ((14 + 1 : ℕ) : ℝ) * (((14 + 1 : ℕ) : ℝ) + 2)) = ((1020 : ℕ) : ℝ) := by
      norm_num
    exact TwoLevelAllK.div_bound (n := 2 * (14 + 1) * (14 + 1 + 2)) (m := 2 * (14 + 1) + 1)
      hu hv hx hw hb

/-- **Two-level cycles for all `K ≥ 10^10`, unconditional.** (b) more than
`K / (4 (68/5+5)^2 (log K)^2)` states on each level; (a) more than `K / 7200` level switches in rank
order when `K > 10^3700`. -/
theorem two_level_all_K_uncond {K S : ℕ} {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hK : 10 ^ 10 ≤ K) :
    (10 ^ 3700 < K → ∀ Tsw : ℕ, ((range K).filter (fun b => b + 1 < K ∧
        h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw →
        7200 * Tsw ≤ K → False) ∧
    (∀ c' N : ℕ, c' ≤ 1 → ((range K).filter (fun i => h i = c')).card ≤ N →
        (N : ℝ) ≤ K / (4 * ((68 : ℝ) / 5 + 5) ^ 2 * Real.log K ^ 2) → False) := by
  rcases le_or_gt K (10 ^ 2000) with hsmall | hbig
  · exact (TwoLevelUpTo2000.no_two_level_cycle hx hodd hinj hstep hh hhp he hK hsmall).elim
  have hbig' : 10 ^ 2000 ≤ K := hbig.le
  have hK20n : 10 ^ 20 ≤ K := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hbig'
  have hK20' : 100000000000000000000 ≤ K := by
    have := hK20n
    norm_num at this
    exact this
  have hK0 : 0 < K := by omega
  have hK6 : 6 ≤ K := by omega
  have hK20 : (100000000000000000000 : ℝ) ≤ K := by exact_mod_cast hK20'
  rcases Nat.eq_or_lt_of_le (Nat.gcd_pos_of_pos_right S hK0) with hg | hg
  swap
  · exact (TwoLevelGcdCycle.no_gcd_cycle hK0 hg hx hodd hinj hstep
      (fun i => le_trans (hh i) (by norm_num)) hhp he).elim
  have hcop : Nat.Coprime S K := hg.symm
  have hup := TwoLevelSpacingMeasure.lam_le_log hK0 hcop hx hodd hinj hstep hh hhp he
  have hS6 := TwoLevelF1AllK.S_upper hK20 hup
  have h32 := TwoLevelUncond.three_lt_two hK0 hx hodd hstep hhp he
  obtain ⟨hKS, hS2⟩ := TwoLevelF1AllK.S_bounds hK6 (TwoLevelF1AllK.two_lt h32) hS6
  constructor
  · intro hK37 Tsw hsw hτ
    have hτ' : SwitchDensityAllK.tauDen ((68 : ℝ) / 5) * Tsw ≤ K := by rw [tauDen136]; exact hτ
    exact SwitchDensityAllK.no_two_level_cycle_switch_measure hKS hS2 hcop hx hodd hinj hstep hh
      hhp he (c := (10 : ℝ) ^ (-68 : ℤ)) (μ := (68 : ℝ) / 5) (by positivity) (by norm_num)
      (fun q hq p => ErichouMeasure136T2.two_sided_136 q hq p) hsw hτ' (onset_lt hK37.le)
  · intro c' N hc' hN hNK
    have h2000 : ((10 ^ 2000 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hbig'
    rw [Nat.cast_pow, Nat.cast_ofNat] at h2000
    have hlt : (10 : ℝ) ^ 226 < 10 ^ 2000 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    have hK226 : (10 : ℝ) ^ 226 < K := lt_of_lt_of_le hlt h2000
    exact TwoLevelSparse136.no_two_level_cycle_sparse_136 hKS hS2 hcop hx hodd hinj hstep hh hhp he
      hc' hN hK226 hNK

end CollatzConjecture.TwoLevelAllKUncond
