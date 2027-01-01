import Collatz.Community.Ledger.DyadicShellVisits
import Collatz.Community.Ledger.WeakCoefficientOccupation

/-!
# Sharpened dyadic shell stopping, `6 M^(19/20)` sparsity, and 11-bit coefficient certificates

Formalizes the sharpened shell certificate and weak-clock occupation bounds from
Principia note `n-d9a4cefad5`, turning `DyadicShellVisits.unbounded_shell_time_set_card_le`
and a kernel-checked finite descent floor through `2 ^ 16 = 65536` into:

1. Exact geometric upper bounds on the binomial shell tail `shellTailCount h` for `h ≥ 9`
   and `h ≥ 17`, with `q = 96593 / 100000 > (1 + √3) / (2 √2)` and `2 * q < 2 ^ (19 / 20)`.
2. A kernel-checked descent floor `2 ≤ n ≤ 2 ^ 16 → ∃ j > 0, shortcutStep^[j] n < n`,
   implying `2 ^ 16 < shortcutStep^[t] n` at every clock of any positive unbounded orbit.
3. `unbounded_time_set_card_le_sharpened`: for every `M : ℕ` and every finite set `S` of
   clocks with `shortcutStep^[t] n ≤ M`, `S.card ≤ 6 * M ^ (19 / 20)` (improving
   `QuantitativeOrbitSparsity.unbounded_time_set_card_le`'s `4096 * M ^ (21 / 22)`).
4. `height_mul_two_pow_lt_of_unbounded_16` (`2 ^ k * T^[k] n < 2 ^ 5 * n * 3 ^ o_k(n)`)
   and `hasBoundedOrbit_of_sharpened_coefficient` (`n * 3 ^ o_k(n) ≤ 2 ^ (k + 11) →
   HasBoundedOrbit n`, improving `FixedCoefficientStopping`'s `2 ^ 62` factor by 73 bits),
   connected to `ProgressionDecoupling.noDivergentOrbit_iff_progression_admissible`.
5. `weighted_clock_sum_le_of_unbounded_sharpened` and
   `hasBoundedOrbit_of_weighted_clock_sum_sharpened`, strengthening
   `WeakCoefficientOccupation` to constant `6`, exponent `19 / 20`, and height factor `2 ^ 5`.
-/

namespace CollatzConjecture.SharpenedShellStopping

open Function Finset

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-! ## Section 1: Exact binomial shell tail and geometric bounds -/

/-- Exact binomial shell count from `DyadicShellVisits.unbounded_shell_time_set_card_le`. -/
def shellTailCount (h : ℕ) : ℕ :=
  ∑ o ∈ range (h + 1), if 2 ^ (2 * h - 1) < 2 ^ h * 3 ^ o + 3 ^ h then Nat.choose h o else 0

private lemma q_val_pos : (0 : ℝ) < 96593 / 100000 := by norm_num

private lemma one_add_sqrt3_le : 1 + Real.sqrt 3 ≤ 2 * Real.sqrt 2 * (96593 / 100000 : ℝ) := by
  let q : ℝ := 96593 / 100000
  have hq2 : (0 : ℝ) ≤ 4 * q ^ 2 - 2 := by norm_num [q]
  have h3le : Real.sqrt 3 ≤ 4 * q ^ 2 - 2 := by
    rw [← Real.sqrt_sq hq2]
    exact Real.sqrt_le_sqrt (by norm_num [q])
  have hsq : (1 + Real.sqrt 3) ^ 2 ≤ (2 * Real.sqrt 2 * q) ^ 2 := by
    have h1 : (1 + Real.sqrt 3) ^ 2 = 4 + 2 * Real.sqrt 3 := by
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    have h2 : (2 * Real.sqrt 2 * q) ^ 2 = 8 * q ^ 2 := by
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    linarith only [h1, h2, h3le]
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hsq

private lemma two_mul_q_le_rpow :
    (2 * (96593 / 100000 : ℝ)) ≤ (2 : ℝ) ^ (19 / 20 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (20 : ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (19 / 20 : ℝ)) 20,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [show (19 / 20 * (20 : ℝ)) = (19 : ℕ) by norm_num, Real.rpow_natCast]

private lemma shellTailCount_le_of_lower {h : ℕ} (_hh : 1 ≤ h) {c : ℝ} (hc : 0 < c)
    (hcut : ∀ o ≤ h, 2 ^ (2 * h - 1) < 2 ^ h * 3 ^ o + 3 ^ h → c * (2 : ℝ) ^ h < (3 : ℝ) ^ o) :
    (shellTailCount h : ℝ) ≤ (1 / Real.sqrt c) * (2 * (96593 / 100000 : ℝ)) ^ h := by
  let q : ℝ := 96593 / 100000
  let P (o : ℕ) : Prop := 2 ^ (2 * h - 1) < 2 ^ h * 3 ^ o + 3 ^ h
  let : DecidablePred P := fun _ => Nat.decLt _ _
  have hterm (o : ℕ) (ho : o ∈ range (h + 1)) :
      (if P o then (Nat.choose h o : ℝ) * (Real.sqrt c * (Real.sqrt 2) ^ h) else 0) ≤
        (Nat.choose h o : ℝ) * (Real.sqrt 3) ^ o := by
    split_ifs with hP
    · have hlt := hcut o (Nat.lt_succ_iff.mp (mem_range.mp ho)) hP
      have hsq : (Real.sqrt c * (Real.sqrt 2) ^ h) ^ 2 ≤ ((Real.sqrt 3) ^ o) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm h 2, Nat.mul_comm o 2,
          pow_mul (Real.sqrt 2) 2 h, pow_mul (Real.sqrt 3) 2 o, Real.sq_sqrt hc.le,
          Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        exact hlt.le
      have hle : Real.sqrt c * (Real.sqrt 2) ^ h ≤ (Real.sqrt 3) ^ o :=
        le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hsq
      exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    · positivity
  have hsum : (shellTailCount h : ℝ) * (Real.sqrt c * (Real.sqrt 2) ^ h) ≤
      (1 + Real.sqrt 3) ^ h := by
    calc
      (shellTailCount h : ℝ) * (Real.sqrt c * (Real.sqrt 2) ^ h)
          = ∑ o ∈ range (h + 1),
              (if P o then (Nat.choose h o : ℝ) * (Real.sqrt c * (Real.sqrt 2) ^ h) else 0) := by
            unfold shellTailCount
            push_cast [Finset.sum_mul]
            apply sum_congr rfl
            intro o _
            split_ifs <;> simp
      _ ≤ ∑ o ∈ range (h + 1), (Nat.choose h o : ℝ) * (Real.sqrt 3) ^ o :=
        Finset.sum_le_sum hterm
      _ = (1 + Real.sqrt 3) ^ h := by
        rw [add_comm (1 : ℝ) (Real.sqrt 3), add_pow]
        apply sum_congr rfl
        intro o _
        simp [mul_comm]
  have hpow : (1 + Real.sqrt 3) ^ h ≤ (2 * q) ^ h * (Real.sqrt 2) ^ h := by
    rw [← mul_pow]
    have h1 := one_add_sqrt3_le
    exact pow_le_pow_left₀ (by positivity) (by dsimp [q]; linarith only [h1]) h
  have hpos1 : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hpos2 : 0 < (Real.sqrt 2) ^ h := by positivity
  have hmain : (shellTailCount h : ℝ) * Real.sqrt c ≤ (2 * q) ^ h := by
    apply le_of_mul_le_mul_right _ hpos2
    calc
      (shellTailCount h : ℝ) * Real.sqrt c * (Real.sqrt 2) ^ h
          = (shellTailCount h : ℝ) * (Real.sqrt c * (Real.sqrt 2) ^ h) := by ring
      _ ≤ (1 + Real.sqrt 3) ^ h := hsum
      _ ≤ (2 * q) ^ h * (Real.sqrt 2) ^ h := hpow
  exact ((le_div_iff₀ hpos1).mpr hmain).trans_eq (by ring)

private lemma three_pow_lt_quarter_four_pow {h : ℕ} (hh : 9 ≤ h) : 4 * 3 ^ h < 4 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h _ ih =>
    rw [pow_succ', pow_succ']
    omega

private lemma three_pow_lt_hundredth_four_pow {h : ℕ} (hh : 17 ≤ h) : 100 * 3 ^ h < 4 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h _ ih =>
    rw [pow_succ', pow_succ']
    omega

/-- For `h ≥ 9`, the exact binomial shell bound satisfies `shellTailCount h ≤ 2 * (2 * q) ^ h`. -/
theorem shellTailCount_le_nine {h : ℕ} (hh : 9 ≤ h) :
    (shellTailCount h : ℝ) ≤ 2 * (2 * (96593 / 100000 : ℝ)) ^ h := by
  have h1 : 1 ≤ h := by omega
  have hbound := shellTailCount_le_of_lower h1 (c := 1 / 4) (by norm_num) (fun o _ hP => by
    have h3 : 4 * 3 ^ h < 4 ^ h := three_pow_lt_quarter_four_pow hh
    have h4 : 4 ^ h = 2 ^ (2 * h) := by rw [show 4 = 2 ^ 2 by decide, ← pow_mul]
    have h2 : 2 ^ (2 * h) = 2 * 2 ^ (2 * h - 1) := by
      conv_lhs => rw [show 2 * h = (2 * h - 1) + 1 by omega, pow_succ']
    have h5 : 2 ^ (2 * h - 1) < 2 * (2 ^ h * 3 ^ o) := by
      have h3' : 4 * 3 ^ h < 2 * 2 ^ (2 * h - 1) := by rw [← h2, ← h4]; exact h3
      omega
    have h5R : (2 : ℝ) ^ (2 * h - 1) < 2 * ((2 : ℝ) ^ h * (3 : ℝ) ^ o) := by exact_mod_cast h5
    have h2R : (2 : ℝ) ^ (2 * h - 1) = (1 / 2 : ℝ) * ((2 : ℝ) ^ h) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm h 2]
      have h2' : (2 : ℝ) ^ (2 * h) = 2 * (2 : ℝ) ^ (2 * h - 1) := by exact_mod_cast h2
      linarith only [h2']
    have hpos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
    have hmul : 2 * ((2 : ℝ) ^ h * (3 : ℝ) ^ o) = 2 * (2 : ℝ) ^ h * (3 : ℝ) ^ o := by ring
    by_contra! hle
    have hle' : 2 * (2 : ℝ) ^ h * (3 : ℝ) ^ o ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ h) ^ 2 := by
      nlinarith only [hle, hpos]
    linarith only [h5R, h2R, hmul, hle'])
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hbound
  linarith only [hbound]

/-- For `h ≥ 17`, the exact binomial shell bound satisfies `shellTailCount h ≤ (10 / 7) * (2 * q) ^ h`. -/
theorem shellTailCount_le_seventeen {h : ℕ} (hh : 17 ≤ h) :
    (shellTailCount h : ℝ) ≤ (10 / 7 : ℝ) * (2 * (96593 / 100000 : ℝ)) ^ h := by
  have h1 : 1 ≤ h := by omega
  have hbound := shellTailCount_le_of_lower h1 (c := 49 / 100) (by norm_num) (fun o _ hP => by
    have h3 : 100 * 3 ^ h < 4 ^ h := three_pow_lt_hundredth_four_pow hh
    have h4 : 4 ^ h = 2 ^ (2 * h) := by rw [show 4 = 2 ^ 2 by decide, ← pow_mul]
    have h2 : 2 ^ (2 * h) = 2 * 2 ^ (2 * h - 1) := by
      conv_lhs => rw [show 2 * h = (2 * h - 1) + 1 by omega, pow_succ']
    have h5 : 49 * 2 ^ (2 * h - 1) < 50 * (2 ^ h * 3 ^ o) := by
      have h3' : 100 * 3 ^ h < 2 * 2 ^ (2 * h - 1) := by rw [← h2, ← h4]; exact h3
      omega
    have h5R : (49 : ℝ) * (2 : ℝ) ^ (2 * h - 1) < 50 * ((2 : ℝ) ^ h * (3 : ℝ) ^ o) := by
      exact_mod_cast h5
    have h2R : (2 : ℝ) ^ (2 * h - 1) = (1 / 2 : ℝ) * ((2 : ℝ) ^ h) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm h 2]
      have h2' : (2 : ℝ) ^ (2 * h) = 2 * (2 : ℝ) ^ (2 * h - 1) := by exact_mod_cast h2
      linarith only [h2']
    have hpos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
    by_contra! hle
    nlinarith only [h5R, h2R, hpos, hle])
  have hsqrt : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
    rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hbound
  linarith only [hbound]

/-- On an unbounded orbit, visits to `(2 ^ (h - 1), 2 ^ h]` for `h ≥ 9` are bounded by `2 * (2 * q) ^ h`. -/
theorem unbounded_shell_card_le_nine {n h : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (hh : 9 ≤ h) (S : Finset ℕ)
    (hS : ∀ t ∈ S, 2 ^ (h - 1) < shortcutStep^[t] n ∧ shortcutStep^[t] n ≤ 2 ^ h) :
    (S.card : ℝ) ≤ 2 * (2 * (96593 / 100000 : ℝ)) ^ h :=
  (Nat.cast_le.mpr (DyadicShellVisits.unbounded_shell_time_set_card_le hn hu (by omega) S hS)).trans
    (shellTailCount_le_nine hh)

/-- On an unbounded orbit, visits to `(2 ^ (h - 1), 2 ^ h]` for `h ≥ 17` are bounded by `(10 / 7) * (2 * q) ^ h`. -/
theorem unbounded_shell_card_le_seventeen {n h : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (hh : 17 ≤ h) (S : Finset ℕ)
    (hS : ∀ t ∈ S, 2 ^ (h - 1) < shortcutStep^[t] n ∧ shortcutStep^[t] n ≤ 2 ^ h) :
    (S.card : ℝ) ≤ (10 / 7 : ℝ) * (2 * (96593 / 100000 : ℝ)) ^ h :=
  (Nat.cast_le.mpr (DyadicShellVisits.unbounded_shell_time_set_card_le hn hu (by omega) S hS)).trans
    (shellTailCount_le_seventeen hh)

/-! ## Section 2: Kernel-checked finite descent floor through `2 ^ 16 = 65536` -/

private def fastStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private lemma fastStep_eq (n : ℕ) : fastStep n = shortcutStep n := by
  simp only [fastStep, shortcutStep, Nat.even_iff]

private def dropsWithin (x target : ℕ) : ℕ → Bool
  | 0 => x < target
  | fuel + 1 => if x < target then true else dropsWithin (fastStep x) target fuel

private lemma dropsWithin_sound {x target fuel : ℕ} (h : dropsWithin x target fuel = true) :
    ∃ s ≤ fuel, shortcutStep^[s] x < target := by
  induction fuel generalizing x with
  | zero =>
    simp only [dropsWithin, decide_eq_true_eq] at h
    exact ⟨0, le_rfl, h⟩
  | succ fuel ih =>
    unfold dropsWithin at h
    split_ifs at h with hlt
    · exact ⟨0, Nat.zero_le _, hlt⟩
    · obtain ⟨s, hs, hdrop⟩ := ih h
      refine ⟨s + 1, Nat.succ_le_succ hs, ?_⟩
      rw [iterate_succ_apply, ← fastStep_eq]
      exact hdrop

private def checkTree (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, r, v, _ => r < 2 || dropsWithin v r fuel
  | rem + 1, pow2, r, v, slope =>
    if 1 < pow2 && slope < pow2 && v + slope < r + pow2 then
      r < 2 || dropsWithin v r fuel
    else
      let v0 := fastStep v
      let s0 := if v % 2 = 0 then slope else 3 * slope
      let v1 := v + slope
      let v1' := fastStep v1
      let s1 := if v1 % 2 = 0 then slope else 3 * slope
      checkTree fuel rem (2 * pow2) r v0 s0 &&
      checkTree fuel rem (2 * pow2) (r + pow2) v1' s1

private lemma shortcutSlope_succ_right (j r : ℕ) :
    shortcutSlope (j + 1) r =
      if shortcutStep^[j] r % 2 = 0 then shortcutSlope j r else 3 * shortcutSlope j r := by
  rw [shortcutSlope_add j 1 r]
  have h1 : shortcutSlope 1 (shortcutStep^[j] r) =
      if shortcutStep^[j] r % 2 = 0 then 1 else 3 := by
    simp [shortcutSlope, Nat.even_iff]
  rw [h1]
  split_ifs <;> ring

private lemma checkTree_sound (fuel rem j r v slope : ℕ)
    (hj : 1 ≤ j + rem)
    (hr : r < 2 ^ j)
    (hv : v = shortcutStep^[j] r)
    (hs : slope = shortcutSlope j r)
    (hchk : checkTree fuel rem (2 ^ j) r v slope = true) :
    ∀ n : ℕ, 2 ≤ n → n ≤ 2 ^ (j + rem) → n % 2 ^ j = r →
      ∃ k : ℕ, 0 < k ∧ shortcutStep^[k] n < n := by
  induction rem generalizing j r v slope with
  | zero =>
    intro n hn2 hnle hmod
    have hp : 0 < (2 : ℕ) ^ j := by positivity
    rw [Nat.add_zero] at hnle hj
    unfold checkTree at hchk
    by_cases hr0 : r = 0
    · have hdvd : 2 ^ j ∣ n := Nat.dvd_of_mod_eq_zero (hmod.trans hr0)
      have hge : 2 ^ j ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hneq : n = 2 ^ j := le_antisymm hnle hge
      have hev : Even n := by
        rw [hneq, show j = (j - 1) + 1 by omega, pow_succ']
        exact ⟨2 ^ (j - 1), by ring⟩
      refine ⟨1, by decide, ?_⟩
      simp only [iterate_one, shortcutStep, ite_eq_left hev]
      omega
    · by_cases hr1 : r = 1
      · have hq0 : n / 2 ^ j = 0 := by
          by_contra hnz
          have h1 : 1 ≤ n / 2 ^ j := Nat.pos_of_ne_zero hnz
          have hq : n = 1 + 2 ^ j * (n / 2 ^ j) := by
            have := (Nat.mod_add_div n (2 ^ j)).symm
            rw [hmod, hr1] at this
            exact this
          nlinarith only [hq, hnle, h1]
        have hq : n = 1 + 2 ^ j * (n / 2 ^ j) := by
          have := (Nat.mod_add_div n (2 ^ j)).symm
          rw [hmod, hr1] at this
          exact this
        rw [hq0, mul_zero, add_zero] at hq
        omega
      · have hr2 : 2 ≤ r := by omega
        have hq0 : n / 2 ^ j = 0 := by
          by_contra hnz
          have h1 : 1 ≤ n / 2 ^ j := Nat.pos_of_ne_zero hnz
          have hq : n = r + 2 ^ j * (n / 2 ^ j) := by
            have := (Nat.mod_add_div n (2 ^ j)).symm
            rw [hmod] at this
            exact this
          nlinarith only [hq, hnle, h1, hr2]
        have hq : n = r + 2 ^ j * (n / 2 ^ j) := by
          have := (Nat.mod_add_div n (2 ^ j)).symm
          rw [hmod] at this
          exact this
        have hnr : n = r := by rw [hq, hq0]; ring
        subst hnr
        have hnot : ¬(n < 2) := by omega
        simp only [decide_eq_true_eq, Bool.or_eq_true, hnot, false_or] at hchk
        obtain ⟨s, _, hsdrop⟩ := dropsWithin_sound hchk
        refine ⟨j + s, by omega, ?_⟩
        rw [Nat.add_comm j s, iterate_add_apply, ← hv]
        exact hsdrop
  | succ rem ih =>
    intro n hn2 hnle hmod
    unfold checkTree at hchk
    by_cases hprune : (decide (1 < 2 ^ j) && decide (slope < 2 ^ j) && decide (v + slope < r + 2 ^ j)) = true
    · rw [ite_eq_left hprune] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hprune
      rcases hprune with ⟨⟨hp2, hsl⟩, hvsum⟩
      have hjpos : 0 < j := by
        by_contra! hj0
        have : j = 0 := by omega
        subst this
        norm_num at hp2
      let t := n / 2 ^ j
      have hnt : n = r + 2 ^ j * t := by
        have := (Nat.mod_add_div n (2 ^ j)).symm
        rw [hmod] at this
        exact this
      by_cases ht0 : t = 0
      · have hnr : n = r := by rw [hnt, ht0]; ring
        subst hnr
        have hnot : ¬(n < 2) := by omega
        simp only [Bool.or_eq_true, decide_eq_true_eq, hnot, false_or] at hchk
        obtain ⟨s, _, hsdrop⟩ := dropsWithin_sound hchk
        refine ⟨j + s, by omega, ?_⟩
        rw [Nat.add_comm j s, iterate_add_apply, ← hv]
        exact hsdrop
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        refine ⟨j, hjpos, ?_⟩
        rw [hnt, shortcutIterate_add_pow, ← hv, ← hs]
        nlinarith only [hsl, hvsum, ht1]
    · rw [ite_eq_right hprune] at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hleft, hright⟩ := hchk
      have hpow : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
      have hrexp : j + 1 + rem = j + (rem + 1) := by omega
      have hslope_eq : shortcutSlope j (r + 2 ^ j) = slope := by
        rw [hs, shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow,
          show r + 2 ^ j = r + 2 ^ j * 1 by ring, shortcutOddCount_add_pow]
      have hv1_eq : shortcutStep^[j] (r + 2 ^ j) = v + slope := by
        rw [show r + 2 ^ j = r + 2 ^ j * 1 by ring, shortcutIterate_add_pow, hv, hs, mul_one]
      let t := n / 2 ^ j
      have hnt : n = r + 2 ^ j * t := by
        have := (Nat.mod_add_div n (2 ^ j)).symm
        rw [hmod] at this
        exact this
      by_cases ht2 : t % 2 = 0
      · have htd0 : t = 2 * (t / 2) := by omega
        have hmod' : n % 2 ^ (j + 1) = r := by
          let q := t / 2
          have htd0' : t = 2 * q := htd0
          have hn' : n = r + (2 * 2 ^ j) * q := by
            calc
              n = r + 2 ^ j * t := hnt
              _ = r + 2 ^ j * (2 * q) := by rw [htd0']
              _ = r + (2 * 2 ^ j) * q := by ring
          rw [hn', hpow, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega)))]
        refine ih (j + 1) r (fastStep v) (if v % 2 = 0 then slope else 3 * slope)
          (by omega) (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega)))
          (by rw [iterate_succ_apply', hv, fastStep_eq])
          (by rw [shortcutSlope_succ_right, ← hv, ← hs])
          (by simpa only [hpow] using hleft) n hn2 (by rwa [hrexp]) hmod'
      · have htd1 : t = 2 * (t / 2) + 1 := by omega
        have hmod' : n % 2 ^ (j + 1) = r + 2 ^ j := by
          let q := t / 2
          have htd1' : t = 2 * q + 1 := htd1
          have hn' : n = (r + 2 ^ j) + (2 * 2 ^ j) * q := by
            calc
              n = r + 2 ^ j * t := hnt
              _ = r + 2 ^ j * (2 * q + 1) := by rw [htd1']
              _ = (r + 2 ^ j) + (2 * 2 ^ j) * q := by ring
          have hlt : r + 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ']; omega
          rw [hn', hpow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        refine ih (j + 1) (r + 2 ^ j) (fastStep (v + slope))
          (if (v + slope) % 2 = 0 then slope else 3 * slope)
          (by omega) (by rw [pow_succ']; omega)
          (by rw [iterate_succ_apply', hv1_eq, fastStep_eq])
          (by rw [shortcutSlope_succ_right, hv1_eq, hslope_eq])
          (by simpa only [hpow] using hright) n hn2 (by rwa [hrexp]) hmod'

private theorem checkTree_16_ok : checkTree 125 16 1 0 0 1 = true := by decide +kernel

/-- Verified finite descent floor: every `2 ≤ n ≤ 2 ^ 16` strictly descends in positive shortcut time. -/
theorem descent_floor_16 {n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ 2 ^ 16) :
    ∃ k : ℕ, 0 < k ∧ shortcutStep^[k] n < n :=
  checkTree_sound 125 16 0 0 0 1 (by decide) (by decide) rfl rfl checkTree_16_ok n hn2 hn (Nat.mod_one n)

private lemma hasUnboundedOrbit_shortcutIterate {m : ℕ} (hu : HasUnboundedOrbit m) (j : ℕ) :
    HasUnboundedOrbit (shortcutStep^[j] m) := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    rw [iterate_succ_apply']
    exact (DivergenceTailFiltration.hasUnboundedOrbit_shortcutStep _).mp ih

/-- Parametric height floor: any verified descent floor up to `2 ^ H` forces every iterate of a
positive unbounded orbit to stay strictly above `2 ^ H`. -/
theorem two_pow_lt_shortcutIterate_of_descent_floor {H : ℕ}
    (hfloor : ∀ m, 2 ≤ m → m ≤ 2 ^ H → ∃ j, 0 < j ∧ shortcutStep^[j] m < m)
    {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) (t : ℕ) :
    2 ^ H < shortcutStep^[t] n := by
  have hnone : ∀ m : ℕ, 0 < m → HasUnboundedOrbit m → 2 ^ H < m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmpos hmu
      by_contra! hmle
      by_cases hm1 : m = 1
      · subst hm1
        exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit 1).mp hmu
          DivergenceTailFiltration.hasBoundedOrbit_one
      · have hm2 : 2 ≤ m := by omega
        obtain ⟨j, _, hjlt⟩ := hfloor m hm2 hmle
        exact (not_lt_of_ge (le_trans hjlt.le hmle))
          (ih (shortcutStep^[j] m) hjlt
            (QuantitativeOrbitSparsity.shortcut_iterate_pos hmpos j)
            (hasUnboundedOrbit_shortcutIterate hmu j))
  exact hnone (shortcutStep^[t] n)
    (QuantitativeOrbitSparsity.shortcut_iterate_pos hn t)
    (hasUnboundedOrbit_shortcutIterate hu t)

/-- Every shortcut iterate of a positive unbounded orbit strictly exceeds `2 ^ 16 = 65536`. -/
theorem two_pow_16_lt_of_unbounded {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) (t : ℕ) :
    2 ^ 16 < shortcutStep^[t] n :=
  two_pow_lt_shortcutIterate_of_descent_floor (fun _ => descent_floor_16) hn hu t

/-! ## Section 3: Sharpened `6 * M ^ (19 / 20)` sparsity bound -/

/-- For every cutoff `M : ℕ` and every finite set of clocks `S` on an unbounded positive orbit with
`shortcutStep^[t] n ≤ M`, `S.card ≤ 6 * M ^ (19 / 20)` (improving `4096 * M ^ (21 / 22)`). -/
theorem unbounded_time_set_card_le_sharpened {n M : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) (S : Finset ℕ)
    (hle : ∀ t ∈ S, shortcutStep^[t] n ≤ M) :
    (S.card : ℝ) ≤ 6 * (M : ℝ) ^ (19 / 20 : ℝ) := by
  by_cases hM : M ≤ 2 ^ 16
  · have hSempty : S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro t ht
      have hgt := two_pow_16_lt_of_unbounded hn hu t
      have hle' := hle t ht
      omega
    rw [hSempty, card_empty, Nat.cast_zero]
    positivity
  · have hM16 : 2 ^ 16 < M := by omega
    let H := Nat.log 2 (M - 1) + 1
    have hM1ne : M - 1 ≠ 0 := by omega
    have hH17 : 17 ≤ H := by
      have h16 : 16 ≤ Nat.log 2 (M - 1) :=
        (Nat.le_log_iff_pow_le (by decide) hM1ne).mpr (by omega)
      dsimp [H]
      omega
    have hlowM : 2 ^ (H - 1) < M := by
      have := Nat.pow_log_le_self 2 hM1ne
      dsimp [H]
      omega
    let shell := fun t : ℕ => Nat.log 2 (shortcutStep^[t] n - 1) + 1
    have hshell (t : ℕ) (ht : t ∈ S) :
        17 ≤ shell t ∧ shell t ≤ H ∧
          2 ^ (shell t - 1) < shortcutStep^[t] n ∧ shortcutStep^[t] n ≤ 2 ^ shell t := by
      have hgt16 := two_pow_16_lt_of_unbounded hn hu t
      have hne : shortcutStep^[t] n - 1 ≠ 0 := by omega
      have h16 : 16 ≤ Nat.log 2 (shortcutStep^[t] n - 1) :=
        (Nat.le_log_iff_pow_le (by decide) hne).mpr (by omega)
      have hlogle : Nat.log 2 (shortcutStep^[t] n - 1) ≤ Nat.log 2 (M - 1) :=
        Nat.log_mono_right (Nat.sub_le_sub_right (hle t ht) 1)
      have hp1 := Nat.pow_log_le_self 2 hne
      have hp2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (shortcutStep^[t] n - 1)
      dsimp [shell, H] at *
      refine ⟨by omega, by omega, by omega, by omega⟩
    let q : ℝ := 96593 / 100000
    have hq0 : 0 < q := q_val_pos
    have h2q1 : 1 < 2 * q := by norm_num [q]
    have hconst : (10 / 7 : ℝ) * (2 * q) ^ 2 / (2 * q - 1) ≤ 6 := by norm_num [q]
    have hrpow : (2 * q) ^ (H - 1) ≤ (M : ℝ) ^ (19 / 20 : ℝ) := by
      calc
        (2 * q) ^ (H - 1) ≤ ((2 : ℝ) ^ (19 / 20 : ℝ)) ^ (H - 1) :=
          pow_le_pow_left₀ (by positivity) two_mul_q_le_rpow _
        _ = ((2 ^ (H - 1) : ℕ) : ℝ) ^ (19 / 20 : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        _ ≤ (M : ℝ) ^ (19 / 20 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlowM.le) (by norm_num)
    calc
      (S.card : ℝ) = ∑ k ∈ Icc 17 H, ((S.filter fun t => shell t = k).card : ℝ) := by
        have hpart : S.card = ∑ k ∈ Icc 17 H, (S.filter fun t => shell t = k).card := by
          rw [← card_biUnion]
          · congr 1
            ext t
            simp only [mem_biUnion, mem_Icc, mem_filter]
            constructor
            · intro ht
              obtain ⟨h1, h2, _⟩ := hshell t ht
              exact ⟨shell t, ⟨h1, h2⟩, ht, rfl⟩
            · rintro ⟨_, _, ht, _⟩
              exact ht
          · intro a _ b _ hab
            rw [Function.onFun, Finset.disjoint_left]
            intro t hta htb
            exact hab ((mem_filter.mp hta).2.symm.trans (mem_filter.mp htb).2)
        exact_mod_cast hpart
      _ ≤ ∑ k ∈ Icc 17 H, (10 / 7 : ℝ) * (2 * q) ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        have hk17 : 17 ≤ k := (mem_Icc.mp hk).1
        refine unbounded_shell_card_le_seventeen hn hu hk17 _ (fun t ht => ?_)
        obtain ⟨htS, htk⟩ := mem_filter.mp ht
        obtain ⟨_, _, hl, hr⟩ := hshell t htS
        rw [← htk]
        exact ⟨hl, hr⟩
      _ ≤ ∑ k ∈ range (H + 1), (10 / 7 : ℝ) * (2 * q) ^ k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [mem_Icc] at hk
          exact mem_range.mpr (by omega)
        · intro _ _ _; positivity
      _ = (10 / 7 : ℝ) * (((2 * q) ^ (H + 1) - 1) / (2 * q - 1)) := by
        rw [← Finset.mul_sum, geom_sum_eq (by linarith : 2 * q ≠ 1)]
      _ ≤ (10 / 7 : ℝ) * ((2 * q) ^ (H + 1) / (2 * q - 1)) := by
        have hpos : 0 < 2 * q - 1 := sub_pos.mpr h2q1
        gcongr
        linarith
      _ = ((10 / 7 : ℝ) * (2 * q) ^ 2 / (2 * q - 1)) * (2 * q) ^ (H - 1) := by
        have hH1 : H + 1 = (H - 1) + 2 := by omega
        rw [hH1, pow_add]
        ring
      _ ≤ 6 * (M : ℝ) ^ (19 / 20 : ℝ) :=
        mul_le_mul hconst hrpow (by positivity) (by norm_num)

/-- Crossing-time bound sharpened to `6 * X ^ (19 / 20)`. -/
theorem exists_first_crossing_le_sharpened {n X : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) :
    ∃ j : ℕ, (j : ℝ) ≤ 6 * (X : ℝ) ^ (19 / 20 : ℝ) ∧
      X < shortcutStep^[j] n ∧ ∀ i < j, shortcutStep^[i] n ≤ X := by
  have hshort : ∀ B, ∃ k, B < shortcutStep^[k] n := by
    by_contra! hB
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mp hu
      ((hasBoundedOrbit_iff_shortcutBound n).mpr hB)
  let j := Nat.find (hshort X)
  have hp : ∀ i < j, shortcutStep^[i] n ≤ X := fun i hi =>
    Nat.le_of_not_gt (Nat.find_min (hshort X) hi)
  have hc := unbounded_time_set_card_le_sharpened hn hu (range j)
    (fun i hi => hp i (mem_range.mp hi))
  exact ⟨j, by simpa only [card_range] using hc, Nat.find_spec (hshort X), hp⟩

/-! ## Section 4: Fast Pascal shell sum and the 11-bit (`Z_k ≤ 2048`) coefficient certificate -/

private def pascalStep : List ℕ → List ℕ
  | [] => [1]
  | x :: xs => x :: go x xs
where
  go (prev : ℕ) : List ℕ → List ℕ
    | [] => [prev]
    | y :: ys => (prev + y) :: go y ys

private lemma pascalStep_go_length (prev : ℕ) (l : List ℕ) :
    (pascalStep.go prev l).length = l.length + 1 := by
  induction l generalizing prev with
  | nil => rfl
  | cons y ys ih => simp [pascalStep.go, ih]

private lemma pascalStep_length (l : List ℕ) : (pascalStep l).length = l.length + 1 := by
  cases l with
  | nil => rfl
  | cons x xs => simp [pascalStep, pascalStep_go_length]

private lemma pascalStep_go_getElem (prev : ℕ) (l : List ℕ) (i : ℕ)
    (hi : i < (pascalStep.go prev l).length) :
    (pascalStep.go prev l)[i] =
      (if i = 0 then prev else l[i - 1]!) + (if i < l.length then l[i]! else 0) := by
  induction l generalizing prev i with
  | nil =>
    have hi0 : i = 0 := by simp [pascalStep.go] at hi; omega
    subst hi0
    simp [pascalStep.go]
  | cons y ys ih =>
    cases i with
    | zero => simp [pascalStep.go]
    | succ i =>
      simp only [pascalStep.go, List.getElem_cons_succ, List.length_cons] at hi ⊢
      rw [ih y i (by simpa [pascalStep_go_length] using hi)]
      cases i with
      | zero => simp
      | succ i => simp

private lemma pascalStep_range_choose_succ (h' : ℕ) :
    pascalStep ((List.range (h' + 2)).map (Nat.choose (h' + 1))) =
      (List.range (h' + 3)).map (Nat.choose (h' + 2)) := by
  let xs := (List.range (h' + 1)).map (fun k => Nat.choose (h' + 1) (k + 1))
  have hrow : (List.range (h' + 2)).map (Nat.choose (h' + 1)) = 1 :: xs := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.choose_zero_right]
    rfl
  rw [hrow, pascalStep]
  apply List.ext_getElem
  · simp [pascalStep_go_length, xs]
  · intro i hi1 hi2
    have hi : i < h' + 3 := by simpa using hi2
    rw [List.getElem_map, List.getElem_range]
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ]
      rw [pascalStep_go_getElem 1 xs i (by simpa using hi1)]
      have hxs_len : xs.length = h' + 1 := by simp [xs]
      have hxs_get (j : ℕ) (hj : j < h' + 1) : xs[j]! = Nat.choose (h' + 1) (j + 1) := by
        simp [xs, hj]
      by_cases hil : i < xs.length
      · have hil' : i < h' + 1 := by simpa [hxs_len] using hil
        rw [ite_eq_left hil, hxs_get i hil']
        cases i with
        | zero => simp [Nat.choose_succ_succ' (h' + 1) 0]
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [ite_eq_right (by omega), hxs_get k (by omega), Nat.choose_succ_succ' (h' + 1) (k + 1)]
      · have hil_eq : i = h' + 1 := by rw [hxs_len] at hil; omega
        subst hil_eq
        rw [ite_eq_right hil, ite_eq_right (by omega), show h' + 1 - 1 = h' by omega,
          hxs_get h' (by omega), Nat.add_zero]
        simp [Nat.choose_self]

private lemma pascalStep_range_choose (h : ℕ) :
    pascalStep ((List.range (h + 1)).map (Nat.choose h)) =
      (List.range (h + 2)).map (Nat.choose (h + 1)) := by
  cases h with
  | zero => decide
  | succ h' => exact pascalStep_range_choose_succ h'

private def shellB (pow2h thresh p3h : ℕ) (row : List ℕ) : ℕ :=
  go 1 row
where
  go (p3 : ℕ) : List ℕ → ℕ
    | [] => 0
    | c :: cs => (if thresh < pow2h * p3 + p3h then c else 0) + go (3 * p3) cs

private lemma shellB_go_eq (h o₀ len : ℕ) :
    shellB.go (2 ^ h) (2 ^ (2 * h - 1)) (3 ^ h) (3 ^ o₀)
      ((List.range len).map (fun d => Nat.choose h (o₀ + d))) =
      ∑ d ∈ range len,
        if 2 ^ (2 * h - 1) < 2 ^ h * 3 ^ (o₀ + d) + 3 ^ h then Nat.choose h (o₀ + d) else 0 := by
  induction len generalizing o₀ with
  | zero => simp [shellB.go]
  | succ len ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, shellB.go]
    have hstep : 3 * 3 ^ o₀ = 3 ^ (o₀ + 1) := by rw [pow_succ']
    have hmap : List.map ((fun d => Nat.choose h (o₀ + d)) ∘ Nat.succ) (List.range len) =
        List.map (fun d => Nat.choose h ((o₀ + 1) + d)) (List.range len) := by
      apply List.map_congr_left
      intro d _
      simp [Nat.add_assoc, Nat.add_comm 1 d]
    rw [hstep, hmap, ih (o₀ + 1), Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    ring

private lemma shellB_eq (h : ℕ) :
    shellB (2 ^ h) (2 ^ (2 * h - 1)) (3 ^ h) ((List.range (h + 1)).map (Nat.choose h)) =
      shellTailCount h := by
  simpa [shellB, shellTailCount] using shellB_go_eq h 0 (h + 1)

private def shellLoop (H : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, acc => acc
  | k + 1, h, pow2h, thresh, p3h, row, acc =>
    let b := if H < h then shellB pow2h thresh p3h row else 0
    let acc' := 2 * acc + b
    shellLoop H k (h + 1) (2 * pow2h) (4 * thresh) (3 * p3h) (pascalStep row) acc'

private def shellSum255 (H : ℕ) : ℕ :=
  shellLoop H 255 1 2 2 3 [1, 1] 0

private lemma shellLoop_eq (H k h acc : ℕ) (hh : 1 ≤ h) :
    shellLoop H k h (2 ^ h) (2 ^ (2 * h - 1)) (3 ^ h)
      ((List.range (h + 1)).map (Nat.choose h)) acc =
      acc * 2 ^ k +
        ∑ i ∈ range k,
          (if H < h + i then shellTailCount (h + i) else 0) * 2 ^ (k - 1 - i) := by
  induction k generalizing h acc with
  | zero => simp [shellLoop]
  | succ k ih =>
    unfold shellLoop
    have hp2 : 2 * 2 ^ h = 2 ^ (h + 1) := by rw [pow_succ']
    have hthr : 4 * 2 ^ (2 * h - 1) = 2 ^ (2 * (h + 1) - 1) := by
      rw [show 2 * (h + 1) - 1 = (2 * h - 1) + 2 by omega, pow_add]
      ring
    have hp3 : 3 * 3 ^ h = 3 ^ (h + 1) := by rw [pow_succ']
    rw [shellB_eq, hp2, hthr, hp3, pascalStep_range_choose, ih (h + 1) _ (by omega)]
    rw [Finset.sum_range_succ']
    have hbase : (2 * acc + if H < h then shellTailCount h else 0) * 2 ^ k =
        acc * 2 ^ (k + 1) + (if H < h then shellTailCount h else 0) * 2 ^ (k + 1 - 1 - 0) := by
      rw [pow_succ']
      simp only [Nat.add_sub_cancel, Nat.sub_zero]
      ring
    rw [hbase, Nat.add_assoc]
    congr 1
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hid1 : h + 1 + i = h + (i + 1) := by omega
    have hid2 : k - 1 - i = k + 1 - 1 - (i + 1) := by omega
    rw [hid1, hid2]

private lemma shellSum_eq (K H : ℕ) (hK : 1 ≤ K) :
    (shellLoop H K 1 2 2 3 [1, 1] 0 : ℝ) / (2 : ℝ) ^ (K - 1) =
      ∑ h ∈ Icc (H + 1) K, (shellTailCount h : ℝ) / (2 : ℝ) ^ (h - 1) := by
  have h1 : (List.range 2).map (Nat.choose 1) = [1, 1] := by decide
  have hloop := shellLoop_eq H K 1 0 (by decide)
  simp only [Nat.reduceMul, Nat.reduceSub, show (2 : ℕ) ^ 1 = 2 by decide,
    show (3 : ℕ) ^ 1 = 3 by decide, h1, zero_mul, zero_add] at hloop
  have hsum : ∑ i ∈ range K,
      (if H < 1 + i then shellTailCount (1 + i) else 0) * 2 ^ (K - 1 - i) =
      ∑ h ∈ Icc 1 K, (if H < h then shellTailCount h else 0) * 2 ^ (K - h) := by
    apply Finset.sum_bij (fun i _ => 1 + i)
    · intro i hi
      rw [mem_range] at hi
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ hij; omega
    · intro h hh
      rw [mem_Icc] at hh
      exact ⟨h - 1, mem_range.mpr (by omega), by omega⟩
    · intro i _
      have he : K - 1 - i = K - (1 + i) := by omega
      rw [he]
  rw [hloop, hsum]
  push_cast [Finset.sum_div]
  have hclean : ∑ h ∈ Icc 1 K,
      (if H < h then (shellTailCount h : ℝ) else 0) * (2 : ℝ) ^ (K - h) / (2 : ℝ) ^ (K - 1) =
      ∑ h ∈ Icc 1 K,
        if H < h then (shellTailCount h : ℝ) / (2 : ℝ) ^ (h - 1) else 0 := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [mem_Icc] at hh
    split_ifs with hH
    · have hpow : (2 : ℝ) ^ (K - 1) = (2 : ℝ) ^ (h - 1) * (2 : ℝ) ^ (K - h) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      have hp0 : (2 : ℝ) ^ (K - h) ≠ 0 := by positivity
      field_simp [hp0]
    · simp
  rw [hclean, ← Finset.sum_filter]
  congr 1
  ext h
  simp only [mem_filter, mem_Icc]
  omega

private lemma shellSum255_eq (H : ℕ) :
    (shellSum255 H : ℝ) / (2 : ℝ) ^ 254 =
      ∑ h ∈ Icc (H + 1) 255, (shellTailCount h : ℝ) / (2 : ℝ) ^ (h - 1) :=
  shellSum_eq 255 H (by decide)

private theorem pascal_check_16 : 50 * shellSum255 16 + 2 ^ 254 < 500 * 2 ^ 254 := by decide +kernel

private theorem tail_256_lt :
    4 * (96593 / 100000 : ℝ) ^ 256 / (1 - 96593 / 100000) < 1 / 50 := by
  let q : ℝ := 96593 / 100000
  have hq20 : q ^ 20 ≤ 1 / 2 := by norm_num [q]
  have hq16 : q ^ 16 ≤ 58 / 100 := by norm_num [q]
  have hq256 : q ^ 256 ≤ (1 / 2 : ℝ) ^ 12 * (58 / 100) := by
    calc
      q ^ 256 = (q ^ 20) ^ 12 * q ^ 16 := by rw [← pow_mul, ← pow_add]
      _ ≤ (1 / 2 : ℝ) ^ 12 * (58 / 100) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hq20 12) hq16 (by positivity) (by positivity)
  have hdiv : 4 * ((1 / 2 : ℝ) ^ 12 * (58 / 100)) / (1 - q) < 1 / 50 := by norm_num [q]
  have h1q : 0 < 1 - q := by norm_num [q]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq256 (by norm_num)) h1q.le).trans_lt hdiv

private lemma recip_sum_lt_of_bound {H : ℕ} (hH : 9 ≤ H)
    (hfloor : ∀ m, 2 ≤ m → m ≤ 2 ^ H → ∃ j, 0 < j ∧ shortcutStep^[j] m < m)
    {B : ℝ} (hB : (shellSum255 H : ℝ) / (2 : ℝ) ^ 254 + 1 / 50 < B)
    {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) (k : ℕ) :
    (∑ j ∈ range k, 1 / (shortcutStep^[j] n : ℝ)) < B := by
  let x := fun j : ℕ => shortcutStep^[j] n
  let shell := fun j : ℕ => Nat.log 2 (x j - 1) + 1
  let M := (range k).sup x
  let K := max 255 (Nat.log 2 (M - 1) + 1)
  have hgt (j : ℕ) : 2 ^ H < x j :=
    two_pow_lt_shortcutIterate_of_descent_floor hfloor hn hu j
  have hmem (j : ℕ) (hj : j ∈ range k) :
      shell j ∈ Icc (H + 1) K ∧ 2 ^ (shell j - 1) < x j ∧ x j ≤ 2 ^ shell j := by
    have hgtj := hgt j
    have h29 : 2 ^ 9 ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hH
    have hne : x j - 1 ≠ 0 := by omega
    have hHle : H ≤ Nat.log 2 (x j - 1) :=
      (Nat.le_log_iff_pow_le (by decide) hne).mpr (by omega)
    have hleM : x j ≤ M := Finset.le_sup hj
    have hlogM : Nat.log 2 (x j - 1) ≤ Nat.log 2 (M - 1) :=
      Nat.log_mono_right (Nat.sub_le_sub_right hleM 1)
    have hp1 := Nat.pow_log_le_self 2 hne
    have hp2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x j - 1)
    dsimp [shell, K] at *
    exact ⟨mem_Icc.mpr ⟨by omega, le_max_of_le_right (by omega)⟩, by omega, by omega⟩
  have hrecip_le : (∑ j ∈ range k, 1 / (x j : ℝ)) ≤
      ∑ h ∈ Icc (H + 1) K, (shellTailCount h : ℝ) / (2 : ℝ) ^ (h - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := shell)
      (fun j hj => (hmem j hj).1)]
    apply Finset.sum_le_sum
    intro h hh
    have hh1 : 1 ≤ h := by have := (mem_Icc.mp hh).1; omega
    have hcard : (((range k).filter fun j => shell j = h).card : ℝ) ≤ shellTailCount h := by
      exact_mod_cast DyadicShellVisits.unbounded_shell_time_set_card_le hn hu hh1 _ (fun j hj => by
        obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
        rw [← hj2]
        exact (hmem j hj1).2)
    calc
      ∑ j ∈ (range k).filter (fun j => shell j = h), 1 / (x j : ℝ)
          ≤ ∑ _j ∈ (range k).filter (fun j => shell j = h), 1 / (2 : ℝ) ^ (h - 1) := by
            apply Finset.sum_le_sum
            intro j hj
            obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
            have hlt := (hmem j hj1).2.1
            rw [hj2] at hlt
            exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hlt.le)
      _ = (((range k).filter fun j => shell j = h).card : ℝ) / (2 : ℝ) ^ (h - 1) := by
        simp [div_eq_mul_inv]
      _ ≤ (shellTailCount h : ℝ) / (2 : ℝ) ^ (h - 1) :=
        div_le_div_of_nonneg_right hcard (by positivity)
  have hsplit : (∑ h ∈ Icc (H + 1) K, (shellTailCount h : ℝ) / (2 : ℝ) ^ (h - 1)) ≤
      (∑ h ∈ Icc (H + 1) 255, (shellTailCount h : ℝ) / (2 : ℝ) ^ (h - 1)) +
        (∑ h ∈ Icc 256 K, (shellTailCount h : ℝ) / (2 : ℝ) ^ (h - 1)) := by
    have hdisj : Disjoint (Icc (H + 1) 255) (Icc 256 K) := by
      rw [Finset.disjoint_left]
      intro h ha hb
      rw [mem_Icc] at ha hb
      omega
    rw [← Finset.sum_union hdisj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro h hh
      rw [mem_Icc] at hh
      rw [mem_union, mem_Icc, mem_Icc]
      omega
    · intro _ _ _; positivity
  let q : ℝ := 96593 / 100000
  have htail_le : (∑ h ∈ Icc 256 K, (shellTailCount h : ℝ) / (2 : ℝ) ^ (h - 1)) < 1 / 50 := by
    calc
      ∑ h ∈ Icc 256 K, (shellTailCount h : ℝ) / (2 : ℝ) ^ (h - 1)
          ≤ ∑ h ∈ Icc 256 K, 4 * q ^ h := by
            apply Finset.sum_le_sum
            intro h hh
            have hh256 : 256 ≤ h := (mem_Icc.mp hh).1
            have hsc := shellTailCount_le_nine (by omega : 9 ≤ h)
            have hpow : (2 : ℝ) * (2 * q) ^ h = 4 * q ^ h * (2 : ℝ) ^ (h - 1) := by
              rw [mul_pow, show (2 : ℝ) ^ h = 2 * (2 : ℝ) ^ (h - 1) by
                rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]]
              ring
            rw [hpow] at hsc
            exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (h - 1))).mpr hsc
      _ = ∑ i ∈ range (K + 1 - 256), 4 * q ^ (256 + i) := by
        apply Finset.sum_bij (fun h _ => h - 256)
        · intro h hh; rw [mem_Icc] at hh; exact mem_range.mpr (by omega)
        · intro a ha b hb hab
          rw [mem_Icc] at ha hb
          omega
        · intro i hi; rw [mem_range] at hi; exact ⟨256 + i, mem_Icc.mpr ⟨by omega, by dsimp [K] at hi ⊢; omega⟩, by omega⟩
        · intro h hh; rw [mem_Icc] at hh; congr 2; omega
      _ = (4 * q ^ 256) * ∑ i ∈ range (K + 1 - 256), q ^ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add]
        ring
      _ = 4 * q ^ 256 * ((1 - q ^ (K + 1 - 256)) / (1 - q)) := by
        rw [geom_sum_eq (by norm_num [q] : q ≠ 1)]
        have hqne : 1 - q ≠ 0 := by norm_num [q]
        have hqne' : q - 1 ≠ 0 := by norm_num [q]
        congr 1
        field_simp [hqne, hqne']
        ring
      _ ≤ 4 * q ^ 256 / (1 - q) := by
        have hq1 : q < 1 := by norm_num [q]
        have h1q : 0 < 1 - q := sub_pos.mpr hq1
        have hle1 : 1 - q ^ (K + 1 - 256) ≤ 1 := sub_le_self (1 : ℝ) (by positivity)
        rw [mul_div_assoc']
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle1 (by positivity)) h1q.le).trans_eq (by ring)
      _ < 1 / 50 := tail_256_lt
  rw [← shellSum255_eq H] at hsplit
  linarith only [hrecip_le, hsplit, htail_le, hB]

/-- Parametric coefficient height bound given any verified finite descent floor through `2 ^ H`. -/
theorem height_mul_two_pow_lt_of_unbounded_of_floor {H b : ℕ} (hH : 9 ≤ H)
    (hfloor : ∀ m, 2 ≤ m → m ≤ 2 ^ H → ∃ j, 0 < j ∧ shortcutStep^[j] m < m)
    (hsum : (shellSum255 H : ℝ) / (2 : ℝ) ^ 254 + 1 / 50 < 3 * (b : ℝ) * (56 / 81))
    {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) (k : ℕ) :
    2 ^ k * shortcutStep^[k] n < 2 ^ b * n * 3 ^ shortcutOddCount k n := by
  have hrecip := recip_sum_lt_of_bound hH hfloor hsum hn hu k
  have hlog2 : (56 / 81 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hcorr : (∑ j ∈ range k, shortcutLogCorrection (shortcutStep^[j] n)) < (b : ℝ) * Real.log 2 := by
    calc
      (∑ j ∈ range k, shortcutLogCorrection (shortcutStep^[j] n))
          ≤ (∑ j ∈ range k, 1 / (shortcutStep^[j] n : ℝ)) / 3 := by
            rw [Finset.sum_div]
            apply Finset.sum_le_sum
            intro j _
            simpa [div_eq_mul_inv, mul_comm] using shortcutLogCorrection_le (shortcutStep^[j] n)
      _ < (b : ℝ) * (56 / 81) := by linarith only [hrecip]
      _ ≤ (b : ℝ) * Real.log 2 := by
        exact mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
  have hexp := Real.exp_lt_exp.mpr hcorr
  have hp : Real.exp ((b : ℝ) * Real.log 2) = (2 : ℝ) ^ b := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.exp_log (show (0 : ℝ) < 2 ^ (b : ℕ) by positivity)
  exact_mod_cast (show (2 : ℝ) ^ k * (shortcutStep^[k] n : ℝ) <
      (2 : ℝ) ^ b * (n : ℝ) * (3 : ℝ) ^ shortcutOddCount k n from
    calc
      _ = ((n : ℝ) * (3 : ℝ) ^ shortcutOddCount k n) *
          Real.exp (∑ j ∈ range k, shortcutLogCorrection (shortcutStep^[j] n)) := by
        rw [shortcutHeight_eq_coefficient_mul_exp hn k]
        field_simp
      _ < ((n : ℝ) * (3 : ℝ) ^ shortcutOddCount k n) * (2 : ℝ) ^ b := by
        rw [← hp]
        exact mul_lt_mul_of_pos_left hexp (by positivity)
      _ = _ := by ac_rfl)

/-- **57-bit height sharpening (`2^5` vs `2^62`):** on every positive unbounded orbit and at every
shortcut clock `k`, `2 ^ k * shortcutStep^[k] n < 2 ^ 5 * n * 3 ^ shortcutOddCount k n`. -/
theorem height_mul_two_pow_lt_of_unbounded_16 {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) (k : ℕ) :
    2 ^ k * shortcutStep^[k] n < 2 ^ 5 * n * 3 ^ shortcutOddCount k n := by
  have hsum : (shellSum255 16 : ℝ) / (2 : ℝ) ^ 254 + 1 / 50 < 3 * (5 : ℝ) * (56 / 81) := by
    have hp : (shellSum255 16 : ℝ) / (2 : ℝ) ^ 254 + 1 / 50 < 10 := by
      have hp' : 50 * (shellSum255 16 : ℝ) + (2 : ℝ) ^ 254 < 500 * (2 : ℝ) ^ 254 := by
        exact_mod_cast pascal_check_16
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 254 := by positivity
      linarith only [(div_lt_iff₀ hpos).mpr (by linarith only [hp'] :
        (shellSum255 16 : ℝ) + (2 : ℝ) ^ 254 / 50 < 10 * (2 : ℝ) ^ 254),
        show ((shellSum255 16 : ℝ) + (2 : ℝ) ^ 254 / 50) / (2 : ℝ) ^ 254 =
          (shellSum255 16 : ℝ) / (2 : ℝ) ^ 254 + 1 / 50 by field_simp]
    linarith only [hp]
  exact height_mul_two_pow_lt_of_unbounded_of_floor (by decide) (fun _ => descent_floor_16)
    hsum hn hu k

/-- **73-bit coefficient sharpening (`Z_k > 2^11 = 2048` vs `2^(-62)`):** every positive unbounded
orbit satisfies `2 ^ (k + 11) < n * 3 ^ shortcutOddCount k n` at every clock `k`. -/
theorem two_pow_add_eleven_lt_of_unbounded {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) (k : ℕ) :
    2 ^ (k + 11) < n * 3 ^ shortcutOddCount k n := by
  have h1 := two_pow_16_lt_of_unbounded hn hu k
  have h2 := height_mul_two_pow_lt_of_unbounded_16 hn hu k
  have h3 : 2 ^ k * 2 ^ 16 < 2 ^ 5 * (n * 3 ^ shortcutOddCount k n) := by
    calc
      2 ^ k * 2 ^ 16 < 2 ^ k * shortcutStep^[k] n :=
        Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      _ < 2 ^ 5 * n * 3 ^ shortcutOddCount k n := h2
      _ = 2 ^ 5 * (n * 3 ^ shortcutOddCount k n) := by ring
  rw [← pow_add, show k + 16 = 5 + (k + 11) by omega, pow_add] at h3
  exact Nat.lt_of_mul_lt_mul_left h3

/-- **11-bit one-prefix certificate:** a single clock `k` with `n * 3 ^ o_k(n) ≤ 2 ^ (k + 11)`
certifies `HasBoundedOrbit n`. -/
theorem hasBoundedOrbit_of_sharpened_coefficient {n k : ℕ} (hn : 0 < n)
    (h : n * 3 ^ shortcutOddCount k n ≤ 2 ^ (k + 11)) : HasBoundedOrbit n := by
  by_contra hb
  exact (not_lt_of_ge h)
    (two_pow_add_eleven_lt_of_unbounded hn ((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hb) k)

/-- **Unit-threshold corollary (`Z_k ≤ 1`):** `n * 3 ^ o_k(n) ≤ 2 ^ k` certifies `HasBoundedOrbit n`. -/
theorem hasBoundedOrbit_of_unit_coefficient {n k : ℕ} (hn : 0 < n)
    (h : n * 3 ^ shortcutOddCount k n ≤ 2 ^ k) : HasBoundedOrbit n :=
  hasBoundedOrbit_of_sharpened_coefficient hn
    (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Sharpened horizon certificate (`Z_k ≤ 2048` within `k ≤ H`). -/
def SharpenedCertifiedWithin (H n : ℕ) : Prop :=
  ∃ k ≤ H, n * 3 ^ shortcutOddCount k n ≤ 2 ^ (k + 11)

private theorem classCount_le {P Q : ℕ → Prop} (B A N : ℕ)
    (hPQ : ∀ n, 0 < n → P n → Q n) :
    SampledClass.classCount P B A N ≤ SampledClass.classCount Q B A N := by
  classical
  unfold SampledClass.classCount
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.1, hPQ n (mem_Icc.mp hn.1).1 hn.2.2⟩

/-- If starts missing a sharpened finite certificate have lower density zero in *one*
positive-modulus progression, then `NoDivergentOrbit` holds globally. -/
theorem noDivergentOrbit_of_progression_sharpened_certificates (B A : ℕ) (hB : 0 < B)
    (H : ℕ → ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (SampledClass.classCount (fun n => ¬ SharpenedCertifiedWithin (H n) n) B A N : ℝ) < ε * N) :
    NoDivergentOrbit := by
  apply (ProgressionDecoupling.noDivergentOrbit_iff_progression_admissible B A hB).1
  intro ε hε N₀
  obtain ⟨N, hN, hrare⟩ := h ε hε N₀
  refine ⟨N, hN, lt_of_le_of_lt ?_ hrare⟩
  have hsub : SampledClass.classCount HasUnboundedOrbit B A N ≤
      SampledClass.classCount (fun n => ¬ SharpenedCertifiedWithin (H n) n) B A N :=
    classCount_le B A N (fun n hn hu ⟨k, _, hk⟩ =>
      (not_lt_of_ge hk) (two_pow_add_eleven_lt_of_unbounded hn hu k))
  exact_mod_cast hsub

/-! ## Section 5: Sharpened `WeakCoefficientOccupation` sparse-clock consumers -/

/-- **Sharpened sparse-clock geometric budget (`6`, `19 / 20`, `2 ^ 5`):**
slashes `WeakCoefficientOccupation`'s `4096 / (1 - 2^(21/22) * w)` at `2^62` down to
`6 * (2^(19/20) * w)^17 / (1 - 2^(19/20) * w)` at `2^5`. -/
theorem weighted_clock_sum_le_of_unbounded_sharpened_17 {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) (S : Finset ℕ) (b : ℕ → ℕ)
    (hb : ∀ i ∈ S, 2 ^ 5 * n * 3 ^ shortcutOddCount i n ≤ 2 ^ (i + b i))
    {w : ℝ} (hw : 0 ≤ w) (hwq : (2 : ℝ) ^ (19 / 20 : ℝ) * w < 1) :
    (∑ i ∈ S, w ^ b i) ≤
      6 * ((2 : ℝ) ^ (19 / 20 : ℝ) * w) ^ 17 / (1 - (2 : ℝ) ^ (19 / 20 : ℝ) * w) := by
  have hge17 (j : ℕ) (hj : j ∈ S.image b) : 17 ≤ j := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hlt1 : 2 ^ 16 < shortcutStep^[i] n := two_pow_16_lt_of_unbounded hn hu i
    have hlt2 : 2 ^ i * shortcutStep^[i] n < 2 ^ (i + b i) :=
      (height_mul_two_pow_lt_of_unbounded_16 hn hu i).trans_le (hb i hi)
    have hlt3 : shortcutStep^[i] n < 2 ^ b i := by
      rw [pow_add] at hlt2
      exact Nat.lt_of_mul_lt_mul_left hlt2
    have hlt4 : 2 ^ 16 < 2 ^ b i := hlt1.trans hlt3
    by_contra! hle
    exact (not_le_of_gt hlt4) (Nat.pow_le_pow_right (by decide) (by omega))
  let r : ℝ := (2 : ℝ) ^ (19 / 20 : ℝ) * w
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun _ hi => mem_image_of_mem b hi : ∀ i ∈ S, b i ∈ S.image b)]
  calc
    ∑ j ∈ S.image b, ∑ i ∈ S with b i = j, w ^ b i
        ≤ ∑ j ∈ S.image b, (6 : ℝ) * r ^ j := by
          apply Finset.sum_le_sum
          intro j _
          have height_lt (i : ℕ) (hi : i ∈ S) : shortcutStep^[i] n < 2 ^ b i :=
            Nat.lt_of_mul_lt_mul_left
              ((height_mul_two_pow_lt_of_unbounded_16 hn hu i).trans_le
                ((hb i hi).trans_eq (pow_add 2 i (b i))))
          calc
            (∑ i ∈ S with b i = j, w ^ b i) = ∑ _i ∈ S with b _i = j, w ^ j :=
              Finset.sum_congr rfl fun _ hi =>
                congrArg (fun e : ℕ => w ^ e) (mem_filter.mp hi).2
            _ = ((S.filter fun i => b i = j).card : ℝ) * w ^ j := by simp
            _ ≤ 6 * (((2 ^ j : ℕ) : ℝ) ^ (19 / 20 : ℝ)) * w ^ j :=
              mul_le_mul_of_nonneg_right
                (unbounded_time_set_card_le_sharpened hn hu _ fun i hi =>
                  ((height_lt i (mem_filter.mp hi).1).le.trans_eq
                    (congrArg (fun e : ℕ => 2 ^ e) (mem_filter.mp hi).2)))
                (pow_nonneg hw _)
            _ = (6 : ℝ) * r ^ j := by
              dsimp [r]
              rw [Nat.cast_pow, Nat.cast_ofNat,
                ← Real.rpow_pow_comm (by positivity : (0 : ℝ) ≤ 2), mul_pow, mul_assoc]
    _ = ∑ m ∈ (S.image b).image (fun j => j - 17), (6 : ℝ) * r ^ (17 + m) := by
      symm
      apply Finset.sum_bij (fun m _ => m + 17)
      · intro m hm
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
        have := hge17 j hj
        simpa [Nat.sub_add_cancel this] using hj
      · intro a _ b _ hab; omega
      · intro j hj
        have := hge17 j hj
        exact ⟨j - 17, mem_image_of_mem _ hj, Nat.sub_add_cancel this⟩
      · intro m hm
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
        have := hge17 j hj
        congr 2
        omega
    _ ≤ ∑' m : ℕ, (6 : ℝ) * r ^ (17 + m) := by
      have hpow (m : ℕ) : (6 : ℝ) * r ^ (17 + m) = (6 * r ^ 17) * r ^ m := by
        rw [pow_add]; ring
      have hs : Summable (fun m : ℕ => (6 : ℝ) * r ^ (17 + m)) :=
        ((summable_geometric_of_lt_one (by positivity) hwq).mul_left (6 * r ^ 17)).congr
          (fun m => (hpow m).symm)
      exact hs.sum_le_tsum _ (fun _ _ => by positivity)
    _ = 6 * r ^ 17 / (1 - r) := by
      have hr : (fun m : ℕ => (6 : ℝ) * r ^ (17 + m)) = fun m => (6 * r ^ 17) * r ^ m := by
        ext m; rw [pow_add]; ring
      rw [hr, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hwq, ← div_eq_mul_inv]

/-- Clean `6 / (1 - 2^(19/20) * w)` form matching `WeakCoefficientOccupation.weighted_clock_sum_le_of_unbounded`. -/
theorem weighted_clock_sum_le_of_unbounded_sharpened {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) (S : Finset ℕ) (b : ℕ → ℕ)
    (hb : ∀ i ∈ S, 2 ^ 5 * n * 3 ^ shortcutOddCount i n ≤ 2 ^ (i + b i))
    {w : ℝ} (hw : 0 ≤ w) (hwq : (2 : ℝ) ^ (19 / 20 : ℝ) * w < 1) :
    (∑ i ∈ S, w ^ b i) ≤ 6 / (1 - (2 : ℝ) ^ (19 / 20 : ℝ) * w) := by
  refine (weighted_clock_sum_le_of_unbounded_sharpened_17 hn hu S b hb hw hwq).trans ?_
  have h1 : ((2 : ℝ) ^ (19 / 20 : ℝ) * w) ^ 17 ≤ 1 :=
    pow_le_one₀ (by positivity) hwq.le
  have hpos : 0 < 1 - (2 : ℝ) ^ (19 / 20 : ℝ) * w := sub_pos.mpr hwq
  gcongr
  linarith

/-- Any single finite clock set exceeding the sharpened weighted budget certifies `HasBoundedOrbit n`. -/
theorem hasBoundedOrbit_of_weighted_clock_sum_sharpened {n : ℕ} (hn : 0 < n)
    (S : Finset ℕ) (b : ℕ → ℕ)
    (hb : ∀ i ∈ S, 2 ^ 5 * n * 3 ^ shortcutOddCount i n ≤ 2 ^ (i + b i))
    {w : ℝ} (hw : 0 ≤ w) (hwq : (2 : ℝ) ^ (19 / 20 : ℝ) * w < 1)
    (hmass : 6 * ((2 : ℝ) ^ (19 / 20 : ℝ) * w) ^ 17 / (1 - (2 : ℝ) ^ (19 / 20 : ℝ) * w) <
      ∑ i ∈ S, w ^ b i) :
    HasBoundedOrbit n :=
  Classical.byContradiction fun h =>
    (not_lt_of_ge (weighted_clock_sum_le_of_unbounded_sharpened_17
      hn ((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 h) S b hb hw hwq)) hmass

/-! ## Section 6: Algebraic tower export (`16 * u - 1` to `32 * u - 1`) -/

private lemma shortcutStep_two_mul_sub_one {a : ℕ} (ha : 0 < a) :
    ¬ Even (2 * a - 1) ∧ shortcutStep (2 * a - 1) = 3 * a - 1 := by
  have ho : ¬ Even (2 * a - 1) := by rw [Nat.even_iff]; omega
  refine ⟨ho, ?_⟩
  simp only [shortcutStep, ite_eq_right ho]
  omega

private lemma tower_lower_head4 {u : ℕ} (hu : 0 < u) :
    shortcutStep^[4] (16 * u - 1) = 81 * u - 1 ∧
      shortcutOddCount 4 (16 * u - 1) = 4 ∧
      ∀ k < 4, 1 < shortcutStep^[k] (16 * u - 1) := by
  have h0 := shortcutStep_two_mul_sub_one (a := 8 * u) (by omega)
  have h1 := shortcutStep_two_mul_sub_one (a := 12 * u) (by omega)
  have h2 := shortcutStep_two_mul_sub_one (a := 18 * u) (by omega)
  have h3 := shortcutStep_two_mul_sub_one (a := 27 * u) (by omega)
  have e0 : 16 * u - 1 = 2 * (8 * u) - 1 := by omega
  have e1 : 3 * (8 * u) - 1 = 2 * (12 * u) - 1 := by omega
  have e2 : 3 * (12 * u) - 1 = 2 * (18 * u) - 1 := by omega
  have e3 : 3 * (18 * u) - 1 = 2 * (27 * u) - 1 := by omega
  have e4 : 3 * (27 * u) - 1 = 81 * u - 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (16 * u - 1)))) = 81 * u - 1
    rw [e0, h0.2, e1, h1.2, e2, h2.2, e3, h3.2, e4]
  · simp only [shortcutOddCount]
    rw [e0, ite_eq_right h0.1, h0.2, e1, ite_eq_right h1.1, h1.2,
      e2, ite_eq_right h2.1, h2.2, e3, ite_eq_right h3.1]
  · intro k hk
    have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcase with rfl | rfl | rfl | rfl
    · simp; omega
    · simp only [iterate_one, e0, h0.2]; omega
    · change 1 < shortcutStep (shortcutStep (16 * u - 1))
      rw [e0, h0.2, e1, h1.2]; omega
    · change 1 < shortcutStep (shortcutStep (shortcutStep (16 * u - 1)))
      rw [e0, h0.2, e1, h1.2, e2, h2.2]; omega

/-- **Algebraic tower export:** whenever `16 * u - 1` hits `1` at clock `K`, the upper arm
`32 * u - 1` satisfies `(32 * u - 1) * 3 ^ o_K(16 * u - 1) < 2 ^ (K + 1)`. -/
theorem tower_upper_coefficient_lt_of_lower_hit_one {u K : ℕ} (hu : 0 < u)
    (hhit : shortcutStep^[K] (16 * u - 1) = 1) :
    (32 * u - 1) * 3 ^ shortcutOddCount K (16 * u - 1) < 2 ^ (K + 1) := by
  obtain ⟨h4, ho4, hgt⟩ := tower_lower_head4 hu
  have hK4 : 4 ≤ K := by
    by_contra! hlt
    exact (hgt K hlt).ne' hhit
  let m := K - 4
  have hm : K = 4 + m := by omega
  have hhit' : shortcutStep^[m] (81 * u - 1) = 1 := by
    rw [← h4, ← iterate_add_apply, Nat.add_comm m 4, ← hm, hhit]
  have hslope := shortcutSlope_mul_le_shortcutIterate m (81 * u - 1)
  rw [hhit', mul_one, shortcutSlope_eq_three_pow] at hslope
  have hcount : shortcutOddCount K (16 * u - 1) = 4 + shortcutOddCount m (81 * u - 1) := by
    rw [hm, shortcutOddCount_add, h4, ho4]
  let o' := shortcutOddCount m (81 * u - 1)
  have h16 : 3 ^ o' * (16 * (81 * u - 1)) ≤ 2 ^ K := by
    calc
      3 ^ o' * (16 * (81 * u - 1)) = 16 * (3 ^ o' * (81 * u - 1)) := by ring
      _ ≤ 16 * 2 ^ m := Nat.mul_le_mul_left 16 hslope
      _ = 2 ^ K := by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← hm]
  have hlin : (32 * u - 1) * 81 < 2 * (16 * (81 * u - 1)) := by omega
  have hpow3 : (0 : ℕ) < 3 ^ o' := by positivity
  calc
    (32 * u - 1) * 3 ^ shortcutOddCount K (16 * u - 1)
        = (32 * u - 1) * 81 * 3 ^ o' := by rw [hcount, pow_add]; ring
    _ < 2 * (16 * (81 * u - 1)) * 3 ^ o' := Nat.mul_lt_mul_of_pos_right hlin hpow3
    _ = 2 * (3 ^ o' * (16 * (81 * u - 1))) := by ring
    _ ≤ 2 * 2 ^ K := Nat.mul_le_mul_left 2 h16
    _ = 2 ^ (K + 1) := by rw [pow_succ']

/-- **Cofinal small-odd-gap transfer:** if `16 * u - 1` hits `1` at clock `K` and
`o_{K+1}(32 * u - 1) ≤ o_K(16 * u - 1) + 6`, then `32 * u - 1` is immediately certified bounded at
clock `K + 1` by the sharpened 11-bit certificate (`3 ^ 6 = 729 < 2 ^ 11`). -/
theorem hasBoundedOrbit_tower_upper_of_small_odd_gap {u K : ℕ} (hu : 0 < u)
    (hhit : shortcutStep^[K] (16 * u - 1) = 1)
    (hgap : shortcutOddCount (K + 1) (32 * u - 1) ≤ shortcutOddCount K (16 * u - 1) + 6) :
    HasBoundedOrbit (32 * u - 1) := by
  apply hasBoundedOrbit_of_sharpened_coefficient (n := 32 * u - 1) (k := K + 1) (by omega)
  have hexp := tower_upper_coefficient_lt_of_lower_hit_one hu hhit
  calc
    (32 * u - 1) * 3 ^ shortcutOddCount (K + 1) (32 * u - 1)
        ≤ (32 * u - 1) * 3 ^ (shortcutOddCount K (16 * u - 1) + 6) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hgap)
    _ = 729 * ((32 * u - 1) * 3 ^ shortcutOddCount K (16 * u - 1)) := by rw [pow_add]; ring
    _ ≤ 2 ^ 11 * 2 ^ (K + 1) :=
          Nat.mul_le_mul (by decide : 729 ≤ 2 ^ 11) hexp.le
    _ = 2 ^ ((K + 1) + 11) := by rw [← pow_add, Nat.add_comm 11]

#print axioms shellTailCount_le_nine
#print axioms shellTailCount_le_seventeen
#print axioms unbounded_shell_card_le_nine
#print axioms unbounded_shell_card_le_seventeen
#print axioms descent_floor_16
#print axioms two_pow_lt_shortcutIterate_of_descent_floor
#print axioms two_pow_16_lt_of_unbounded
#print axioms unbounded_time_set_card_le_sharpened
#print axioms exists_first_crossing_le_sharpened
#print axioms height_mul_two_pow_lt_of_unbounded_of_floor
#print axioms height_mul_two_pow_lt_of_unbounded_16
#print axioms two_pow_add_eleven_lt_of_unbounded
#print axioms hasBoundedOrbit_of_sharpened_coefficient
#print axioms hasBoundedOrbit_of_unit_coefficient
#print axioms noDivergentOrbit_of_progression_sharpened_certificates
#print axioms weighted_clock_sum_le_of_unbounded_sharpened_17
#print axioms weighted_clock_sum_le_of_unbounded_sharpened
#print axioms hasBoundedOrbit_of_weighted_clock_sum_sharpened
#print axioms tower_upper_coefficient_lt_of_lower_hit_one
#print axioms hasBoundedOrbit_tower_upper_of_small_odd_gap

end CollatzConjecture.SharpenedShellStopping
