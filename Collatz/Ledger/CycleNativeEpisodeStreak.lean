import Collatz.Ledger.ShiftedRunAffine
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CollatzConjecture

open Function

/-- An odd shortcut run followed by its halving run. -/
def NativeShortcutEpisode (m l x : ℕ) : Prop :=
  AllOddShortcutPrefix m x ∧ ∀ j < l, Even (shortcutStep^[m + j] x)

theorem NativeShortcutEpisode.affine {m l x : ℕ} (he : NativeShortcutEpisode m l x) :
    (2 : ℤ) ^ (m + l) * (shortcutStep^[m + l] x : ℤ) =
      (3 : ℤ) ^ m * x + ((3 : ℤ) ^ m - (2 : ℤ) ^ m) := by
  have ho := shortcutIterate_add_one_of_allOdd he.1
  have hh : 2 ^ l * shortcutStep^[m + l] x = shortcutStep^[m] x := by
    rw [Nat.add_comm m l, iterate_add_apply]
    apply shortcutIterate_mul_of_allEven
    intro j hj
    have ht := he.2 j hj
    rwa [Nat.add_comm m j, iterate_add_apply] at ht
  rw [← hh] at ho
  have hz : (2 : ℤ) ^ m * ((2 : ℤ) ^ l * (shortcutStep^[m + l] x : ℤ) + 1) =
      (3 : ℤ) ^ m * ((x : ℤ) + 1) := by exact_mod_cast ho
  rw [pow_add]
  linear_combination hz

theorem NativeShortcutEpisode.two_pow_le_height {m l x : ℕ}
    (he : NativeShortcutEpisode m l x) : 2 ^ m ≤ x + 1 := by
  obtain ⟨u, hu, hx, _⟩ := shifted_odd_run_even_bridge he.1 he.2
  rw [hx]
  exact Nat.le_mul_of_pos_right _ hu

theorem NativeShortcutEpisode.height_le {m l x : ℕ} (he : NativeShortcutEpisode m l x) :
    (shortcutStep^[m + l] x : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ m * ((x : ℝ) + 1) := by
  have ht : shortcutStep^[m + l] x ≤ shortcutStep^[m] x := by
    have hEq : 2 ^ l * shortcutStep^[m + l] x = shortcutStep^[m] x := by
      rw [Nat.add_comm m l, iterate_add_apply]
      apply shortcutIterate_mul_of_allEven
      intro j hj
      have h := he.2 j hj
      rwa [Nat.add_comm m j, iterate_add_apply] at h
    rw [← hEq]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hNat := shortcutIterate_add_one_of_allOdd he.1
  have hReal : (2 : ℝ) ^ m * ((shortcutStep^[m] x : ℝ) + 1) =
      (3 : ℝ) ^ m * ((x : ℝ) + 1) := by exact_mod_cast hNat
  calc
    (shortcutStep^[m + l] x : ℝ) + 1 ≤ (shortcutStep^[m] x : ℝ) + 1 := by
      have htR : (shortcutStep^[m + l] x : ℝ) ≤ (shortcutStep^[m] x : ℝ) := by
        exact_mod_cast ht
      linarith
    _ = (3 / 2 : ℝ) ^ m * ((x : ℝ) + 1) := by
      rw [div_pow, div_mul_eq_mul_div]
      apply (eq_div_iff (by positivity : (2 : ℝ) ^ m ≠ 0)).2
      rw [mul_comm ((shortcutStep^[m] x : ℝ) + 1), hReal]

theorem nativeShortcutEpisode_streak_height {m l e x : ℕ}
    (he : ∀ j < e, NativeShortcutEpisode m l (shortcutStep^[(m + l) * j] x)) :
    (shortcutStep^[(m + l) * e] x : ℝ) + 1 ≤
      (3 / 2 : ℝ) ^ (m * e) * ((x : ℝ) + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h := (he e (Nat.lt_succ_self e)).height_le
    have hw : shortcutStep^[m + l] (shortcutStep^[(m + l) * e] x) =
        shortcutStep^[(m + l) * (e + 1)] x := by
      rw [← iterate_add_apply, Nat.mul_succ, Nat.add_comm]
    rw [hw] at h
    refine h.trans ?_
    rw [Nat.mul_succ, pow_add]
    calc
      (3 / 2 : ℝ) ^ m * ((shortcutStep^[(m + l) * e] x : ℝ) + 1) ≤
          (3 / 2 : ℝ) ^ m * ((3 / 2 : ℝ) ^ (m * e) * ((x : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (ih (fun j hj => he j (Nat.lt_succ_of_lt hj))) (by positivity)
      _ = _ := by ring

/-- A repeated native episode consumes dyadic divisibility at a nonfixed entrance. -/
theorem nativeShortcutEpisode_streak_clock_pow {m l e x : ℕ} (hp : 0 < e)
    (he : ∀ j < e, NativeShortcutEpisode m l (shortcutStep^[(m + l) * j] x))
    (hf : shortcutStep^[m + l] x ≠ x) :
    (2 : ℝ) ^ (17 * (m * e)) ≤ ((x : ℝ) + 1) ^ (44 : ℕ) := by
  let h := m + l
  let c : ℤ := 3 ^ m - 2 ^ m
  let Y : ℤ := ((2 : ℤ) ^ h - (3 : ℤ) ^ m) * x - c
  have he₀ : NativeShortcutEpisode m l x := by simpa using he 0 hp
  have hw : ∀ j < e, (2 : ℤ) ^ h * (shortcutStep^[h * (j + 1)] x : ℤ) =
      (3 : ℤ) ^ m * (shortcutStep^[h * j] x : ℤ) + c := by
    intro j hj
    have hh := (he j hj).affine
    have hiter : shortcutStep^[m + l] (shortcutStep^[(m + l) * j] x) =
        shortcutStep^[(m + l) * (j + 1)] x := by
      rw [← iterate_add_apply, Nat.mul_succ, Nat.add_comm]
    rw [hiter] at hh
    exact hh
  have hY : Y ≠ 0 := by
    intro hzero
    have hAff := he₀.affine
    have hprod : (2 : ℤ) ^ h *
        ((shortcutStep^[h] x : ℤ) - (x : ℤ)) = 0 := by
      dsimp only [h, Y, c] at hzero ⊢
      linear_combination hAff - hzero
    have hNZ : (2 : ℤ) ^ h ≠ 0 := by positivity
    have hEq := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hNZ)
    exact hf (by exact_mod_cast hEq)
  have hd : (2 : ℤ) ^ (h * e) ∣ Y := repeatedShortcutAffine_two_pow_dvd hw
  have hdabs : (2 : ℤ) ^ (h * e) ∣ |Y| := by
    rcases le_or_gt 0 Y with hYsgn | hYsgn
    · rwa [abs_of_nonneg hYsgn]
    · rw [abs_of_neg hYsgn]
      exact dvd_neg.mpr hd
  have hmag : (2 : ℝ) ^ (h * e) ≤ |(Y : ℝ)| := by
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr hY) hdabs
  let X : ℝ := (x : ℝ) + 1
  have hX : 1 ≤ X := by dsimp [X]; linarith [Nat.cast_nonneg (α := ℝ) x]
  have hm : (2 : ℝ) ^ m ≤ X := by
    dsimp [X]
    exact_mod_cast he₀.two_pow_le_height
  have hpn : (2 : ℝ) ^ m ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hYcast : (Y : ℝ) = ((2 : ℝ) ^ h - (3 : ℝ) ^ m) * (x : ℝ) -
      ((3 : ℝ) ^ m - (2 : ℝ) ^ m) := by push_cast [Y, c]; rfl
  have habs (B : ℝ) (h₂ : (2 : ℝ) ^ h ≤ B) (h₃ : (3 : ℝ) ^ m ≤ B) :
      |(Y : ℝ)| ≤ B * X := by
    rw [hYcast, abs_le]
    have hh₂ : 0 ≤ (2 : ℝ) ^ h := by positivity
    have hx : 0 ≤ (x : ℝ) := by positivity
    have ht : 0 ≤ (3 : ℝ)^m - (2 : ℝ)^m := sub_nonneg.mpr hpn
    have hupper : ((2 : ℝ)^h - (3 : ℝ)^m) * (x : ℝ) ≤ B * (x : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hx
      have hh₃ : 0 ≤ (3 : ℝ)^m := by positivity
      linarith
    have hlower : -B * (x : ℝ) ≤ ((2 : ℝ)^h - (3 : ℝ)^m) * (x : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hx
      linarith
    have hcm : (3 : ℝ)^m - (2 : ℝ)^m ≤ B := by
      have hm0 : 0 ≤ (2 : ℝ)^m := by positivity
      linarith
    dsimp only [X]
    constructor <;> nlinarith
  by_cases hlarge : (2 : ℝ) ^ h ≤ (3 : ℝ) ^ m
  · have hh : m * e ≤ h * e := Nat.mul_le_mul_right _ (by dsimp [h]; omega)
    have hh' : (2 : ℝ) ^ (m * e) ≤ (3 : ℝ) ^ m * X :=
      (pow_le_pow_right₀ (by norm_num) hh).trans (hmag.trans (habs _ hlarge le_rfl))
    have hpow := pow_le_pow_left₀ (show 0 ≤ (2 : ℝ) ^ (m * e) by positivity) hh' 17
    have hthree : ((3 : ℝ)^m)^17 ≤ ((2 : ℝ)^m)^27 := by
      rw [← pow_mul, ← pow_mul, mul_comm m 17, mul_comm m 27, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    rw [mul_pow, ← pow_mul, mul_comm (m * e) 17] at hpow
    calc
      _ ≤ ((3 : ℝ)^m)^17 * X^17 := hpow
      _ ≤ X^27 * X^17 := mul_le_mul_of_nonneg_right
        (hthree.trans (pow_le_pow_left₀ (by positivity) hm 27)) (by positivity)
      _ = _ := by rw [← pow_add]
  · have hh : (2 : ℝ) ^ (h * e) ≤ (2 : ℝ) ^ h * X :=
      hmag.trans (habs _ le_rfl (le_of_not_ge hlarge))
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [Nat.mul_succ, pow_add, mul_comm ((2 : ℝ) ^ (h * u))] at hh
    have hh' : (2 : ℝ) ^ (h * u) ≤ X :=
      le_of_mul_le_mul_left hh (by positivity)
    have hs : m * u ≤ h * u := Nat.mul_le_mul_right _ (by dsimp [h]; omega)
    have he' : (2 : ℝ) ^ (m * (u + 1)) ≤ X ^ 2 := by
      rw [Nat.mul_succ, pow_add, pow_two]
      exact mul_le_mul ((pow_le_pow_right₀ (by norm_num) hs).trans hh') hm
        (by positivity) (by positivity)
    have hpow := pow_le_pow_left₀ (show 0 ≤ (2 : ℝ) ^ (m * (u + 1)) by positivity) he' 17
    rw [← pow_mul, mul_comm (m * (u + 1)) 17, ← pow_mul] at hpow
    exact hpow.trans (pow_le_pow_right₀ hX (by norm_num))

/-- Uniform clock and height costs for a streak of identical native episodes. -/
theorem nativeShortcutEpisode_streak_log_bounds {m l e x : ℕ} (hp : 0 < e)
    (he : ∀ j < e, NativeShortcutEpisode m l (shortcutStep^[(m + l) * j] x))
    (hf : shortcutStep^[m + l] x ≠ x) :
    (17 : ℝ) * (m * e : ℕ) * Real.log 2 ≤ 44 * Real.log ((x : ℝ) + 1) ∧
    289 * Real.log ((shortcutStep^[(m + l) * e] x : ℝ) + 1) ≤
      729 * Real.log ((x : ℝ) + 1) := by
  let X : ℝ := (x : ℝ) + 1
  let Z : ℝ := (shortcutStep^[(m + l) * e] x : ℝ) + 1
  have hX : 0 < X := by dsimp [X]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hclock := nativeShortcutEpisode_streak_clock_pow hp he hf
  have hclog := Real.log_le_log (by positivity) hclock
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hclog
  constructor
  · exact hclog
  have hheight : Z ≤ (3 / 2 : ℝ) ^ (m * e) * X :=
    nativeShortcutEpisode_streak_height he
  have hbound := pow_le_pow_left₀ hZ.le hheight 289
  rw [mul_pow, ← pow_mul] at hbound
  have hratio : ((3 / 2 : ℝ) ^ 17) ≤ (2 : ℝ) ^ 10 := by norm_num
  have hratio' : (3 / 2 : ℝ) ^ (m * e * 289) ≤ ((2 : ℝ) ^ (17 * (m * e))) ^ 10 := by
    calc
      _ = ((3 / 2 : ℝ) ^ 17) ^ (17 * (m * e)) := by
        rw [← pow_mul]
        congr 1
        ring
      _ ≤ ((2 : ℝ) ^ 10) ^ (17 * (m * e)) :=
        pow_le_pow_left₀ (by positivity) hratio _
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm 10]
  have hfinal : Z ^ 289 ≤ X ^ 729 := calc
    _ ≤ (3 / 2 : ℝ) ^ (m * e * 289) * X ^ 289 := hbound
    _ ≤ (X ^ 44) ^ 10 * X ^ 289 :=
      mul_le_mul_of_nonneg_right
        (hratio'.trans (pow_le_pow_left₀ (by positivity) hclock 10)) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]
  have hfLog := Real.log_le_log (by positivity) hfinal
  simpa only [Real.log_pow, Nat.cast_ofNat] using hfLog

/-- Consecutive streaks give a uniform odd-clock bound, irrespective of the signs of
the episode slopes or the number of repetitions within each streak. -/
theorem nativeShortcutEpisode_streak_partition_log_bound
    (s : ℕ) (x m l e : ℕ → ℕ)
    (hp : ∀ i < s, 0 < e i)
    (he : ∀ i < s, ∀ j < e i,
      NativeShortcutEpisode (m i) (l i) (shortcutStep^[(m i + l i) * j] (x i)))
    (hf : ∀ i < s, shortcutStep^[m i + l i] (x i) ≠ x i)
    (hNext : ∀ i < s, x (i + 1) = shortcutStep^[(m i + l i) * e i] (x i)) :
    (∑ i ∈ Finset.range s, ((m i * e i : ℕ) : ℝ)) * Real.log 2 ≤
      (44 / 17 : ℝ) * Real.log ((x 0 : ℝ) + 1) *
        (∑ i ∈ Finset.range s, (729 / 289 : ℝ) ^ i) := by
  let H := fun i : ℕ => Real.log ((x i : ℝ) + 1)
  have hl (i : ℕ) (hi : i ≤ s) : H i ≤ (729 / 289 : ℝ) ^ i * H 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hil : i < s := by omega
      have hg := (nativeShortcutEpisode_streak_log_bounds (hp i hil) (he i hil) (hf i hil)).2
      rw [← hNext i hil] at hg
      have hgi : H (i + 1) ≤ (729 / 289 : ℝ) * H i := by
        dsimp only [H]
        linarith
      calc
        _ ≤ (729 / 289 : ℝ) * H i := hgi
        _ ≤ (729 / 289 : ℝ) * ((729 / 289 : ℝ) ^ i * H 0) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  calc
    _ = ∑ i ∈ Finset.range s, ((m i * e i : ℕ) : ℝ) * Real.log 2 := by
      rw [Finset.sum_mul]
    _ ≤ ∑ i ∈ Finset.range s, ((44 / 17 : ℝ) * H 0) * (729 / 289 : ℝ) ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      have hil := Finset.mem_range.mp hi
      have hclock := (nativeShortcutEpisode_streak_log_bounds (hp i hil) (he i hil) (hf i hil)).1
      have hbase : ((m i * e i : ℕ) : ℝ) * Real.log 2 ≤ (44 / 17 : ℝ) * H i := by
        dsimp only [H]
        linarith
      calc
        _ ≤ (44 / 17 : ℝ) * H i := hbase
        _ ≤ (44 / 17 : ℝ) * ((729 / 289 : ℝ) ^ i * H 0) :=
          mul_le_mul_of_nonneg_left (hl i hil.le) (by norm_num)
        _ = _ := by ring
    _ = _ := by rw [Finset.mul_sum]

#print axioms NativeShortcutEpisode.affine
#print axioms NativeShortcutEpisode.two_pow_le_height
#print axioms NativeShortcutEpisode.height_le
#print axioms nativeShortcutEpisode_streak_height
#print axioms nativeShortcutEpisode_streak_clock_pow
#print axioms nativeShortcutEpisode_streak_log_bounds
#print axioms nativeShortcutEpisode_streak_partition_log_bound

end CollatzConjecture
