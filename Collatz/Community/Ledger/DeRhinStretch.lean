import Collatz.Community.Ledger.StretchDefectLeastPeriod
import Collatz.Community.Ledger.MerleFiniteBridge

/-!
# Rhin-free repeated-stretch cycle exclusion below `qBr' ≈ 6.3·10^100`

`RhinStretchExclusion.twoLog_of_rhin` derives the hypothesis `hlog` of
`CycleMinimumSite.cycle_min_site_bound` / `no_cycle_of_strong_cover_twoLog`,
`3^k < 2^A, 1 ≤ k ≤ A ⇒ 2^A < 485·A^14·(2^A − 3^k)`, from the named outside hypothesis
`PeriodicRank.RhinTwoLogBound`. Here `hlog` is proved with no outside hypothesis whenever
`k < Logs23.qBr'`, from landed material only:

* `A ≤ 3`: directly (`2^A − 3^k ≥ 1`).
* `k < 6586818670`: `Logs23.gap_of_unimodular` at the consecutive convergents
  `9809721694/6189245291 < log₂3 < 10439860591/6586818670` (signs certified with
  `Logs23.log_two_bounds`/`log_three_bounds`), giving `Λ ≥ 9·10^-11`.
* `6586818670 ≤ k < qBr'`: `Logs23.bridge_gap_thm` + `bridge_value_thm` (`Λ ≥ 10^-101`),
  with `A ≥ k ≥ 6586818670` making `485·A^14 > 10^101 + 1`.

Consequences (no Rhin): `cycle_min_site_bound_bridge`, `no_cycle_of_strong_cover_bridge`,
`no_cycle_of_strong_cover_bridge_minimal`, for cycles with `oddCount A a < qBr'`.
Above `qBr'` nothing landed is strong enough (Merle's bound is not polynomial).
-/
set_option maxRecDepth 16384
set_option exponentiation.threshold 500

namespace CollatzConjecture.RepeatedStretchSites.DeRhin

open Function CollatzConjecture.SignedPrefixGate

/-- Consecutive convergents of `log₂ 3` (negative form first). -/
def pM : ℕ := 9809721694
def qM : ℕ := 6189245291
def pM' : ℕ := 10439860591
def qM' : ℕ := 6586818670

theorem unimod_mid : (pM' : ℤ) * qM - pM * qM' = 1 := by decide +kernel

theorem e1_mid_rat :
    (pM : ℚ) * Logs23.L2hi - qM * (Logs23.L2lo + Logs23.L32lo) ≤ -(9 / 10 ^ 11) := by
  decide +kernel

theorem e2_mid_rat :
    0 < (pM' : ℚ) * Logs23.L2lo - qM' * (Logs23.L2hi + Logs23.L32hi) := by
  decide +kernel

theorem e1_mid_le : (pM : ℝ) * Real.log 2 - (qM : ℝ) * Real.log 3 ≤ -(9 / 10 ^ 11) := by
  obtain ⟨-, h2⟩ := Logs23.log_two_bounds
  obtain ⟨h3, -⟩ := Logs23.log_three_bounds
  have hr : ((pM : ℚ) * Logs23.L2hi - qM * (Logs23.L2lo + Logs23.L32lo) : ℝ) ≤
      ((-(9 / 10 ^ 11) : ℚ) : ℝ) := by
    exact_mod_cast e1_mid_rat
  push_cast at hr h3
  have hp : (0 : ℝ) ≤ pM := by positivity
  have hq : (0 : ℝ) ≤ qM := by positivity
  nlinarith

theorem e2_mid_pos : 0 < (pM' : ℝ) * Real.log 2 - (qM' : ℝ) * Real.log 3 := by
  obtain ⟨h1, -⟩ := Logs23.log_two_bounds
  obtain ⟨-, h4⟩ := Logs23.log_three_bounds
  have hr : ((0 : ℚ) : ℝ) < ((pM' : ℚ) * Logs23.L2lo - qM' * (Logs23.L2hi + Logs23.L32hi) : ℝ) := by
    exact_mod_cast e2_mid_rat
  push_cast at hr h4
  have hp : (0 : ℝ) ≤ pM' := by positivity
  have hq : (0 : ℝ) ≤ qM' := by positivity
  nlinarith

/-- `|L log 2 − k log 3| ≥ 9·10^-11` for `0 < k < 6586818670`. -/
theorem mid_gap (k : ℕ) (L : ℤ) (hk : 0 < k) (hk' : k < qM') :
    (9 : ℝ) / 10 ^ 11 ≤ |(L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  have he := e1_mid_le
  have h₁ : (pM : ℝ) * Real.log 2 - (qM : ℝ) * Real.log 3 < 0 := by
    have : (0 : ℝ) < 9 / 10 ^ 11 := by positivity
    linarith
  have hg := Logs23.gap_of_unimodular unimod_mid h₁ e2_mid_pos k L hk hk'
  rw [abs_of_neg h₁] at hg
  linarith

/-- Generic: any positive lower bound `δ ≤ Λ` with `1 + 1/δ < 485 A^14` gives `hlog`. -/
theorem twoLog_of_lower {A k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hk : 3 ^ k < 2 ^ A)
    (hΛ : δ ≤ (A : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hbig : 1 + 1 / δ < 485 * (A : ℝ) ^ 14) :
    2 ^ A < 485 * A ^ 14 * (2 ^ A - 3 ^ k) := by
  have hkZ : (3 : ℝ) ^ k < 2 ^ A := by exact_mod_cast hk
  generalize hL : (A : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 = Λ at hΛ
  have hΛpos : 0 < Λ := lt_of_lt_of_le hδ hΛ
  have hne : Λ ≠ 0 := hΛpos.ne'
  have hexpΛ : Real.exp Λ = (2 : ℝ) ^ A / 3 ^ k := by
    rw [← hL, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have h3pos : (0 : ℝ) < 3 ^ k := by positivity
  have hexp : (1 + Λ) * (3 : ℝ) ^ k ≤ 2 ^ A := by
    have := Real.add_one_le_exp Λ
    rw [hexpΛ, le_div_iff₀ h3pos] at this
    linarith
  set D : ℝ := (2 : ℝ) ^ A - 3 ^ k with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have h1 : Λ * (2 : ℝ) ^ A ≤ (1 + Λ) * D := by rw [hD]; nlinarith
  have h2 : (2 : ℝ) ^ A ≤ D * (1 / Λ) + D := by
    have hm : (2 : ℝ) ^ A * Λ ≤ (D * (1 / Λ) + D) * Λ := by
      rw [add_mul, mul_assoc, one_div_mul_cancel hne]
      linarith
    exact le_of_mul_le_mul_right hm hΛpos
  have h3 : 1 / Λ ≤ 1 / δ := one_div_le_one_div_of_le hδ hΛ
  have h4 : D * (1 / Λ) ≤ D * (1 / δ) := mul_le_mul_of_nonneg_left h3 hDpos.le
  have h5 : (1 + 1 / δ) * D < 485 * (A : ℝ) ^ 14 * D := mul_lt_mul_of_pos_right hbig hDpos
  have h6 : (2 : ℝ) ^ A < 485 * (A : ℝ) ^ 14 * D := by
    have he : (1 + 1 / δ) * D = D * (1 / δ) + D := by ring
    linarith
  have : ((2 ^ A : ℕ) : ℝ) < ((485 * A ^ 14 * (2 ^ A - 3 ^ k) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hk.le]
    rw [hD] at h6
    linarith
  exact_mod_cast this

/-- The hypothesis of `cycle_min_site_bound`, unconditionally, for `k < qBr'`. -/
theorem twoLog_below_qBr' (A k : ℕ) (hk1 : 1 ≤ k) (hkA : k ≤ A) (hk : 3 ^ k < 2 ^ A)
    (hkq : k < Logs23.qBr') :
    2 ^ A < 485 * A ^ 14 * (2 ^ A - 3 ^ k) := by
  have hΛpos : 0 < (A : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have hkZ : (3 : ℝ) ^ k < 2 ^ A := by exact_mod_cast hk
    have := Real.log_lt_log (by positivity) hkZ
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  by_cases hA3 : A ≤ 3
  · have hD : 1 ≤ 2 ^ A - 3 ^ k := Nat.sub_pos_of_lt hk
    have h8 : 2 ^ A ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hA3
    have hA1 : 1 ≤ A := le_trans hk1 hkA
    have hA14 : 1 ≤ A ^ 14 := Nat.one_le_pow _ _ hA1
    have h485 : 485 * 1 * 1 ≤ 485 * A ^ 14 * (2 ^ A - 3 ^ k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 485 hA14) hD
    have : (2 : ℕ) ^ 3 = 8 := by norm_num
    omega
  · push_neg at hA3
    have hA4 : (4 : ℝ) ≤ A := by exact_mod_cast hA3
    by_cases hkm : k < qM'
    · refine twoLog_of_lower (δ := 9 / 10 ^ 11) (by positivity) hk ?_ ?_
      · have h := mid_gap k (A : ℤ) (by omega) hkm
        simp only [Int.cast_natCast] at h
        rwa [abs_of_pos hΛpos] at h
      · have hp : (4 : ℝ) ^ 14 ≤ (A : ℝ) ^ 14 := pow_le_pow_left₀ (by norm_num) hA4 14
        have hn : (1 : ℝ) + 1 / (9 / 10 ^ 11) < 485 * 4 ^ 14 := by norm_num
        linarith
    · push_neg at hkm
      refine twoLog_of_lower (δ := 1 / 10 ^ 101) (by positivity) hk ?_ ?_
      · have h := Logs23.bridge_gap_thm k (A : ℤ) (by omega) hkq
        simp only [Int.cast_natCast] at h
        rw [abs_of_pos hΛpos] at h
        exact Logs23.bridge_value_thm.trans h
      · have hAq : qM' ≤ A := le_trans hkm hkA
        have hN : 10 ^ 101 + 1 < 485 * qM' ^ 14 := by decide +kernel
        have hN2 : 485 * qM' ^ 14 ≤ 485 * A ^ 14 :=
          Nat.mul_le_mul_left 485 (Nat.pow_le_pow_left hAq 14)
        have hR : ((10 ^ 101 + 1 : ℕ) : ℝ) < ((485 * A ^ 14 : ℕ) : ℝ) := by
          exact_mod_cast lt_of_lt_of_le hN hN2
        push_cast at hR
        have he : (1 : ℝ) + 1 / (1 / 10 ^ 101) = 10 ^ 101 + 1 := by norm_num
        rw [he]
        linarith

theorem oddCount_pos_of_cycle (a A : ℕ) (hA : 1 ≤ A) (ha : 0 < a)
    (hcyc : shortcutStep^[A] a = a) (hk : 3 ^ oddCount A a < 2 ^ A) : 1 ≤ oddCount A a := by
  by_contra h0
  have h0' : oddCount A a = 0 := by omega
  have hz := cycle_min_ineq a A 0 ha hcyc (fun n _ => Nat.zero_le _)
  simp only [h0', pow_zero, mul_one] at hz
  have h2 : 2 ≤ 2 ^ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hA
  omega

/-- Rhin-free: every positive shortcut cycle with `3^k < 2^A`, `k = oddCount A a < qBr'`,
has an element `x` with `x + 1 ≤ 162 A^15`. -/
theorem cycle_min_site_bound_bridge (a A : ℕ) (hA : 1 ≤ A) (ha : 0 < a)
    (hcyc : shortcutStep^[A] a = a) (hk : 3 ^ oddCount A a < 2 ^ A)
    (hkq : oddCount A a < Logs23.qBr') :
    ∃ n < A, shortcutStep^[n] a + 1 ≤ 162 * A ^ 15 :=
  cycle_min_site_bound a A hA ha hcyc hk
    (twoLog_below_qBr' A _ (oddCount_pos_of_cycle a A hA ha hcyc hk) (oddCount_le A a) hk hkq)

/-- Rhin-free form of `no_cycle_of_strong_cover_rhin`, for `oddCount A a < qBr'`. -/
theorem no_cycle_of_strong_cover_bridge
    (a A G : ℕ) (hA : 1 ≤ A) (ha : 0 < a) (hcyc : shortcutStep^[A] a = a)
    (hk : 3 ^ oddCount A a < 2 ^ A) (hkq : oddCount A a < Logs23.qBr')
    (hcover : ∀ n < A, ∃ p B r m C, Stretch (shortcutStep^[p] a) B r m C ∧ 1 ≤ m ∧
      ((2 : ℤ) ^ B - 3 ^ r) * ((shortcutStep^[p] a : ℕ) : ℤ) - C ≠ 0 ∧
      StrongStretch B r m (162 * A ^ 15) G ∧ p ≤ n ∧ n ≤ p + m * B + G) : False :=
  no_cycle_of_strong_cover_twoLog a A G hA ha hcyc hk
    (twoLog_below_qBr' A _ (oddCount_pos_of_cycle a A hA ha hcyc hk) (oddCount_le A a) hk hkq)
    hcover

/-- Rhin-free form of `no_cycle_of_strong_cover_rhin_minimal`, for `oddCount A a < qBr'`. -/
theorem no_cycle_of_strong_cover_bridge_minimal
    (a A G : ℕ) (hA : 1 ≤ A) (ha : 0 < a) (hcyc : shortcutStep^[A] a = a)
    (hmin : ∀ j, 0 < j → j < A → shortcutStep^[j] a ≠ a)
    (hk : 3 ^ oddCount A a < 2 ^ A) (hkq : oddCount A a < Logs23.qBr')
    (hcover : ∀ n < A, ∃ p B r m C, Stretch (shortcutStep^[p] a) B r m C ∧ 1 ≤ m ∧
      B < A ∧ StrongStretch B r m (162 * A ^ 15) G ∧ p ≤ n ∧ n ≤ p + m * B + G) : False := by
  refine no_cycle_of_strong_cover_bridge a A G hA ha hcyc hk hkq ?_
  intro n hn
  obtain ⟨p, B, r, m, C, hst, hm, hBA, hs, hpn, hnp⟩ := hcover n hn
  exact ⟨p, B, r, m, C, hst, hm,
    defect_ne_zero_of_minimal hst hm (period_shift a A hA hcyc hmin p) hBA, hs, hpn, hnp⟩

#print axioms twoLog_below_qBr'
#print axioms cycle_min_site_bound_bridge
#print axioms no_cycle_of_strong_cover_bridge
#print axioms no_cycle_of_strong_cover_bridge_minimal

end CollatzConjecture.RepeatedStretchSites.DeRhin
