import Mathlib
import Collatz.Community.Ledger.WedgeProp78

/-! # Real-place decay at the start `(1, 3)`: `Q_K(1,3) ≤ C t^{-A/4}` with `t ≤ K ≤ 3t`

Corollary of `WedgeProp78.real_place_wedge` (n-2129967883 §2, last display; Lean note n-2f7be11bd1).
For `t ≥ 4096` take `S = ⌈t^{3/4}⌉ + 4` and `K = ⌈(t log₂3 - 2 - 3S/4)/(4 - log₂9)⌉`; then the start
`(1, 3)` lies at line distance `d₀ = t log₂3 - 3 ∈ [(4-σ)K + S/4, (4-σ)K + 3S/4 - 1]`, `t ≤ K ≤ 3t`,
`S ≤ 2K`, and `real_place_wedge` gives `Q_K ≤ C (S+1)^A/K^A + 2 e^{-S²/(192K)}`
`≤ C 7^A t^{-A/4} + 2 C₂ t^{-A/4}` (`(S+1) ≤ 7 t^{3/4}`, `S²/(192K) ≥ √t/576`, and
`u^{A/2} e^{-u} ≤ 1 + ⌈A/2⌉!`). For `t < 4096`, `Q ≤ 1 ≤ 4096^{A/4} t^{-A/4}`.
Uses `1.58 < log₂ 3 < 1.59`. No digit-run input. Collatz is not proved; both open steps remain open. -/

namespace CollatzConjecture.WedgeStart
open Real CollatzConjecture.TaoGeom CollatzConjecture.TaoWalk CollatzConjecture.RealPlaceBlocks
open CollatzConjecture.WedgeProp78
open CollatzConjecture.RealPlaceThetaCore (eps)

lemma log3_gt : (1.58 : ℝ) < Real.logb 2 3 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  by_contra h; push Not at h
  have h1 : (3 : ℝ) ^ (100 : ℕ) ≤ ((2 : ℝ) ^ (1.58 : ℝ)) ^ (100 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h 100
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (1.58 : ℝ)), ← Real.rpow_mul (by norm_num)] at h1
  norm_num at h1

lemma log3_lt : Real.logb 2 3 < 1.59 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  by_contra h; push Not at h
  have h1 : ((2 : ℝ) ^ (1.59 : ℝ)) ^ (100 : ℕ) ≤ (3 : ℝ) ^ (100 : ℕ) :=
    pow_le_pow_left₀ (by positivity) h 100
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (1.59 : ℝ)), ← Real.rpow_mul (by norm_num)] at h1
  norm_num at h1

/-- `sup_{u ≥ 0} u^B e^{-u} ≤ 1 + n!` for `B ≤ n`. -/
lemma rpow_mul_exp_neg_le {B : ℝ} (hB : 0 ≤ B) {u : ℝ} (hu : 0 ≤ u) :
    u ^ B * exp (-u) ≤ 1 + (Nat.factorial ⌈B⌉₊ : ℝ) := by
  set n := ⌈B⌉₊
  have he := exp_pos (-u)
  have he1 : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hf : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  rcases le_or_gt u 1 with h1 | h1
  · have : u ^ B ≤ 1 := Real.rpow_le_one hu h1 hB
    have := mul_le_mul this he1 he.le zero_le_one
    linarith
  · have hun : u ^ B ≤ u ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil B)
    rw [Real.rpow_natCast] at hun
    have hx := Real.pow_div_factorial_le_exp u hu n
    rw [div_le_iff₀ hf] at hx
    have hexp : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
    calc u ^ B * exp (-u) ≤ u ^ n * exp (-u) := mul_le_mul_of_nonneg_right hun he.le
      _ ≤ exp u * (Nat.factorial n : ℝ) * exp (-u) := mul_le_mul_of_nonneg_right
          (by linarith) he.le
      _ = Nat.factorial n := by rw [mul_comm (exp u), mul_assoc, hexp, mul_one]
      _ ≤ 1 + Nat.factorial n := by linarith

set_option maxHeartbeats 1600000 in
/-- **Real-place decay at the start `(1, 3)`** (n-2129967883 §2, last display). For `A ≥ 1`,
`λ > 0` there is `C` such that for every `t ≥ 1` some `K` with `t ≤ K ≤ 3t` has
`Q_K(1, 3) ≤ C t^{-A/4}` for the true black set of `3^{t+2j-2}/2^l`. (The window is the one ending
within `S ≈ t^{3/4}` of the line, `K ≈ 1.91 t`; `A` is arbitrary.) -/
theorem real_place_start {A lam : ℝ} (hA : 1 ≤ A) (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → ∃ K : ℕ, t ≤ K ∧ K ≤ 3 * t ∧
      Qrec (wt (WB (fun j l => 1 ≤ j ∧ 1 ≤ l ∧ |thZ t j l| ≤ eps)) lam) (fun _ _ => 1) K 1 3
        ≤ C * (t : ℝ) ^ (-(A / 4)) := by
  obtain ⟨C, hC⟩ := real_place_wedge hA hlam
  have hA0 : 0 ≤ A := by linarith
  set C2 : ℝ := (576 : ℝ) ^ (A / 2) * (1 + (Nat.factorial ⌈A / 2⌉₊ : ℝ)) with hC2
  have hC2p : 0 ≤ C2 := by positivity
  refine ⟨max ((4096 : ℝ) ^ (A / 4)) (|C| * 7 ^ A + 2 * C2), fun t ht => ?_⟩
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htp : (0 : ℝ) < t := by linarith
  have hQ : ∀ K : ℕ, 0 ≤ Qrec (wt (WB (fun j l => 1 ≤ j ∧ 1 ≤ l ∧ |thZ t j l| ≤ eps)) lam)
      (fun _ _ => 1) K 1 3 ∧ Qrec (wt (WB (fun j l => 1 ≤ j ∧ 1 ≤ l ∧ |thZ t j l| ≤ eps)) lam)
      (fun _ _ => 1) K 1 3 ≤ 1 := fun K =>
    Qrec_bounds (wt_nonneg _ lam) (wt_le_one _ hlam.le) (fun _ _ => zero_le_one)
      (fun _ _ => le_rfl) K 1 3
  have htA : 0 < (t : ℝ) ^ (-(A / 4)) := Real.rpow_pos_of_pos htp _
  rcases lt_or_ge t 4096 with hsmall | hbig
  · -- small `t`: `Q ≤ 1 ≤ 4096^{A/4} t^{-A/4}`
    refine ⟨2 * t, by omega, by omega, ?_⟩
    have h1 : (t : ℝ) ^ (A / 4) ≤ (4096 : ℝ) ^ (A / 4) :=
      Real.rpow_le_rpow htp.le (by exact_mod_cast hsmall.le) (by positivity)
    have h2 : (t : ℝ) ^ (A / 4) * (t : ℝ) ^ (-(A / 4)) = 1 := by
      rw [← Real.rpow_add htp]; simp
    calc _ ≤ (1 : ℝ) := (hQ _).2
      _ = (t : ℝ) ^ (A / 4) * (t : ℝ) ^ (-(A / 4)) := h2.symm
      _ ≤ (4096 : ℝ) ^ (A / 4) * (t : ℝ) ^ (-(A / 4)) := mul_le_mul_of_nonneg_right h1 htA.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) htA.le
  · -- large `t`
    have htb : (4096 : ℝ) ≤ t := by exact_mod_cast hbig
    set L := Real.logb 2 3 with hL
    have hL1 := log3_gt
    have hL2 := log3_lt
    have hσ : Real.logb 2 9 = 2 * L := logb_nine
    set q : ℝ := 4 - 2 * L with hq
    have hq0 : (0.82 : ℝ) < q := by rw [hq]; linarith
    have hq1 : q ≤ 0.84 := by rw [hq]; linarith
    set r : ℝ := (t : ℝ) ^ ((3 : ℝ) / 4) with hr
    have hr1 : 1 ≤ r := Real.one_le_rpow htr (by norm_num)
    -- `t^{3/4} ≤ t/8`
    have h8 : (8 : ℝ) ≤ (t : ℝ) ^ ((1 : ℝ) / 4) := by
      have := Real.rpow_le_rpow (by norm_num) (show ((8 : ℝ) ^ (4 : ℕ)) ≤ t by norm_num; linarith)
        (show (0 : ℝ) ≤ ((4 : ℕ) : ℝ)⁻¹ by norm_num)
      rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
      convert this using 2; norm_num
    have hrt : r * (t : ℝ) ^ ((1 : ℝ) / 4) = t := by
      rw [hr, ← Real.rpow_add htp]; norm_num
    have hr8 : 8 * r ≤ t := by nlinarith
    set S : ℕ := ⌈r⌉₊ + 4 with hS
    have hS1 : r + 4 ≤ (S : ℝ) := by rw [hS]; push_cast; linarith [Nat.le_ceil r]
    have hS2 : (S : ℝ) < r + 5 := by
      rw [hS]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ r by linarith)]
    have hS4 : 4 ≤ S := by omega
    set D : ℝ := t * L - 2 - 3 * S / 4 with hD
    have hDp : 0 ≤ D := by rw [hD]; nlinarith
    have hDpos : 0 ≤ D / q := div_nonneg hDp (by linarith)
    set K : ℕ := ⌈D / q⌉₊ with hK
    have hK1 : D / q ≤ K := Nat.le_ceil _
    have hK2 : (K : ℝ) < D / q + 1 := Nat.ceil_lt_add_one hDpos
    have hqK1 : D ≤ q * K := by rw [div_le_iff₀ (by linarith)] at hK1; linarith
    have hqK2 : q * K < D + q := by
      have h := mul_lt_mul_of_pos_left hK2 (show 0 < q by linarith)
      rw [mul_add, mul_div_cancel₀ _ (show q ≠ 0 by linarith)] at h; linarith
    have htK : (t : ℝ) ≤ K := by nlinarith
    have hK3 : (K : ℝ) ≤ 3 * t := by nlinarith
    have htK' : t ≤ K := by exact_mod_cast htK
    have hK3' : K ≤ 3 * t := by exact_mod_cast hK3
    have hKp : (0 : ℝ) < K := by linarith
    have hSK : S ≤ 2 * K := by
      have : (S : ℝ) ≤ 2 * K := by linarith
      exact_mod_cast this
    have hd1 : (4 - Real.logb 2 9) * K + S / 4 ≤
        Real.logb 2 9 * ((1 : ℤ) : ℝ) + ((t : ℝ) - 2) * Real.logb 2 3 - ((3 : ℤ) : ℝ) := by
      rw [hσ]; push_cast; rw [← hL]; nlinarith
    have hd2 : Real.logb 2 9 * ((1 : ℤ) : ℝ) + ((t : ℝ) - 2) * Real.logb 2 3 - ((3 : ℤ) : ℝ) ≤
        (4 - Real.logb 2 9) * K + 3 * S / 4 - 1 := by
      rw [hσ]; push_cast; rw [← hL]; nlinarith
    clear_value K S
    have hmain := hC t S K 1 3 (by omega) hS4 hSK hd1 hd2
    refine ⟨K, htK', hK3', ?_⟩
    set Q := Qrec (wt (WB (fun j l => 1 ≤ j ∧ 1 ≤ l ∧ |thZ t j l| ≤ eps)) lam) (fun _ _ => 1) K 1 3
    have hKA : 0 < (K : ℝ) ^ A := Real.rpow_pos_of_pos hKp A
    -- first term: `(S+1)^A / K^A ≤ 7^A t^{-A/4}`
    have hS7 : (S : ℝ) + 1 ≤ 7 * r := by linarith
    have hT1 : ((S : ℝ) + 1) ^ A / (K : ℝ) ^ A ≤ 7 ^ A * (t : ℝ) ^ (-(A / 4)) := by
      rw [div_le_iff₀ hKA]
      calc ((S : ℝ) + 1) ^ A ≤ (7 * r) ^ A := Real.rpow_le_rpow (by positivity) hS7 hA0
        _ = 7 ^ A * (t : ℝ) ^ (-(A / 4)) * (t : ℝ) ^ A := by
            rw [Real.mul_rpow (by norm_num) (by linarith), hr, ← Real.rpow_mul htp.le, mul_assoc,
              ← Real.rpow_add htp]
            congr 2; ring
        _ ≤ 7 ^ A * (t : ℝ) ^ (-(A / 4)) * (K : ℝ) ^ A :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow htp.le htK hA0) (by positivity)
    -- second term: `e^{-S²/(192K)} ≤ C2 t^{-A/4}`
    set u : ℝ := (t : ℝ) ^ ((1 : ℝ) / 2) / 576 with hu
    have hu0 : 0 ≤ u := by positivity
    clear_value u
    have hsq : r * r = (t : ℝ) * (t : ℝ) ^ ((1 : ℝ) / 2) := by
      have e1 : r * r = (t : ℝ) ^ ((3 : ℝ) / 2) := by rw [hr, ← Real.rpow_add htp]; norm_num
      have e2 : (t : ℝ) * (t : ℝ) ^ ((1 : ℝ) / 2) = (t : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add htp, Real.rpow_one]
      rw [e1, e2]
    have hexp1 : exp (-((S : ℝ) ^ 2) / (192 * K)) ≤ exp (-u) := by
      apply exp_le_exp.mpr
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have hrS : r * r ≤ (S : ℝ) ^ 2 := by
        rw [sq]; exact mul_self_le_mul_self (by linarith) (by linarith)
      have hsqrt := Real.rpow_nonneg htp.le ((1 : ℝ) / 2)
      have e3 : u * (192 * K) = (t : ℝ) ^ ((1 : ℝ) / 2) * ((K : ℝ) / 3) := by rw [hu]; ring
      have h4 : (t : ℝ) ^ ((1 : ℝ) / 2) * ((K : ℝ) / 3) ≤ (t : ℝ) ^ ((1 : ℝ) / 2) * t :=
        mul_le_mul_of_nonneg_left (by linarith only [hK3]) hsqrt
      linarith only [e3, h4, hrS, hsq]
    have htu : (t : ℝ) ^ (A / 4) = (576 : ℝ) ^ (A / 2) * u ^ (A / 2) := by
      have h576 : 576 * u = (t : ℝ) ^ ((1 : ℝ) / 2) := by rw [hu]; ring
      calc (t : ℝ) ^ (A / 4) = ((t : ℝ) ^ ((1 : ℝ) / 2)) ^ (A / 2) := by
            rw [← Real.rpow_mul htp.le]; congr 1; ring
        _ = (576 * u) ^ (A / 2) := by rw [h576]
        _ = _ := Real.mul_rpow (by norm_num) hu0
    have hT2 : exp (-((S : ℝ) ^ 2) / (192 * K)) ≤ C2 * (t : ℝ) ^ (-(A / 4)) := by
      have hinv : (t : ℝ) ^ (-(A / 4)) * (t : ℝ) ^ (A / 4) = 1 := by
        rw [← Real.rpow_add htp]; simp
      have hb := rpow_mul_exp_neg_le (B := A / 2) (by positivity) hu0
      have : exp (-u) * (t : ℝ) ^ (A / 4) ≤ C2 := by
        rw [htu, hC2]
        have := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 576 ^ (A / 2) by positivity)
        nlinarith [Real.rpow_nonneg hu0 (A / 2), exp_pos (-u)]
      calc exp (-((S : ℝ) ^ 2) / (192 * K)) ≤ exp (-u) := hexp1
        _ = exp (-u) * (t : ℝ) ^ (A / 4) * (t : ℝ) ^ (-(A / 4)) := by
            rw [mul_assoc, mul_comm ((t : ℝ) ^ (A / 4)), hinv, mul_one]
        _ ≤ C2 * (t : ℝ) ^ (-(A / 4)) := mul_le_mul_of_nonneg_right this htA.le
    -- combine
    have hQb : Q ≤ C * (((S : ℝ) + 1) ^ A / (K : ℝ) ^ A) +
        2 * exp (-((S : ℝ) ^ 2) / (192 * K)) := by
      rw [← mul_le_mul_iff_of_pos_left hKA]
      have : (K : ℝ) ^ A * (C * (((S : ℝ) + 1) ^ A / (K : ℝ) ^ A) +
          2 * exp (-((S : ℝ) ^ 2) / (192 * K))) =
          C * ((S : ℝ) + 1) ^ A + 2 * (K : ℝ) ^ A * exp (-((S : ℝ) ^ 2) / (192 * K)) := by
        field_simp
      rw [this]; exact hmain
    have hX0 : 0 ≤ ((S : ℝ) + 1) ^ A / (K : ℝ) ^ A := by positivity
    have hCX : C * (((S : ℝ) + 1) ^ A / (K : ℝ) ^ A) ≤ |C| * (7 ^ A * (t : ℝ) ^ (-(A / 4))) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) hX0).trans
        (mul_le_mul_of_nonneg_left hT1 (abs_nonneg C))
    calc Q ≤ |C| * (7 ^ A * (t : ℝ) ^ (-(A / 4))) + 2 * (C2 * (t : ℝ) ^ (-(A / 4))) := by
          linarith
      _ = (|C| * 7 ^ A + 2 * C2) * (t : ℝ) ^ (-(A / 4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) htA.le

end CollatzConjecture.WedgeStart
