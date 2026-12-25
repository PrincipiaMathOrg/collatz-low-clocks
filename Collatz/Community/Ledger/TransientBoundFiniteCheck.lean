import Mathlib

namespace CollatzConjecture.TransientBoundFiniteCheck

/-- The exponent combination in the transient-bound statement. -/
def k (s m : ℤ) : ℤ := 4 * s - 7 * m

theorem k_eq (s m : ℤ) : k s m = 4 * s - 7 * m := rfl

/-- Increasing `s` by one increases `k` by exactly four. -/
theorem k_succ_s (s m : ℤ) : k (s + 1) m = k s m + 4 := by
  simp [k]; ring

/-- Increasing `m` by one decreases `k` by exactly seven. -/
theorem k_succ_m (s m : ℤ) : k s (m + 1) = k s m - 7 := by
  simp [k]; ring

/-- The eight recorded maximal `k_pre` entries, in order. -/
def kPreMaxima : List ℤ := [-6, -7, -7, -7, 6, -7, -7, 5]

theorem kPreMaxima_length : kPreMaxima.length = 8 := by decide

/-- Decidable finite check of the recorded table: every entry is at most `6`,
and the bound `6` is attained (entry five), so `6` is the exact maximum. -/
theorem kPreMaxima_le_six : ∀ x ∈ kPreMaxima, x ≤ 6 := by decide

theorem six_mem_kPreMaxima : (6 : ℤ) ∈ kPreMaxima := by decide

theorem kPreMaxima_max_eq_six :
    kPreMaxima.foldr max (-100) = 6 := by decide

/-- Exactly two entries are positive, namely `6` and `5`; all others are
negative.  This is the finite sign pattern recorded for the check. -/
theorem kPreMaxima_positive_count :
    (kPreMaxima.filter (fun x => decide (0 < x))).length = 2 := by decide

theorem kPreMaxima_negative_count :
    (kPreMaxima.filter (fun x => decide (x < 0))).length = 6 := by decide

/-- The finite `y`-window used by the check has exactly 499 integers. -/
theorem y_window_card :
    (Finset.Icc (-500 : ℤ) (-2)).card = 499 := by
  rw [Int.card_Icc]; norm_num

/-- Abstract form of the potential-bound step: if a potential estimate gives
`y + 434 ≥ 0`, then `y ≥ -434`.  The identification of the actual transient
potential with such an estimate is an explicit unproved input. -/
theorem y_ge_neg434_of_potential {y : ℤ} (h : 0 ≤ y + 434) : -434 ≤ y := by
  omega

/-- Hence a `y` in the finite window satisfying the potential estimate lies
in the reduced window `[-434, -2]`. -/
theorem y_mem_reduced_window {y : ℤ}
    (hwin : y ∈ Finset.Icc (-500 : ℤ) (-2)) (hpot : 0 ≤ y + 434) :
    y ∈ Finset.Icc (-434 : ℤ) (-2) := by
  simp only [Finset.mem_Icc] at hwin ⊢
  omega

/-- Threshold form: if the required threshold exceeds the exact table
maximum `6`, every recorded entry is strictly below threshold.  The actual
`k_needed`/`F_pre < R*` identification is not asserted here. -/
theorem entries_below_threshold {t : ℤ} (ht : 6 < t) :
    ∀ x ∈ kPreMaxima, x < t := by
  intro x hx
  exact lt_of_le_of_lt (kPreMaxima_le_six x hx) ht

/-- Consumer interface: a transient quantity bounded by one of the recorded
entries and a threshold above `6` give the strict transient bound. -/
theorem transient_lt_threshold {f t : ℤ} {x : ℤ}
    (hx : x ∈ kPreMaxima) (hf : f ≤ x) (ht : 6 < t) : f < t :=
  lt_of_le_of_lt hf (entries_below_threshold ht x hx)

end CollatzConjecture.TransientBoundFiniteCheck
