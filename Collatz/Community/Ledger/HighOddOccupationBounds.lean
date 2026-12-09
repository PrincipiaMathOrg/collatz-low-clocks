import Collatz.Community.Ledger.HighOddOccupationCertificate

/-! Interpretation of N09's new integer certificate.  The folded-window
capacity estimate itself, and its application to actual cycles, are the
explicit paper inputs described in the research note, not axioms here. -/

namespace CollatzConjecture.HighOddOccupationCertificate

noncomputable section

def capacity (w r : ℕ) : ℝ :=
  (((w + 1) ^ 3 * (w + r).choose r : ℕ) : ℝ) /
    (((w + 1 - 3 * r) ^ 2 : ℕ) : ℝ)

def deficit (w : ℕ) : ℝ :=
  (Finset.range (threshold w)).sum fun r => ((threshold w - r : ℕ) : ℝ) * capacity w r

theorem lowerPeriod_le (n w : ℕ) (hw : 341 ≤ w) (hn : 137500000001 ≤ n)
    (hwidth : 3 ^ (10 * (w - 3)) < 256 ^ 10 * n ^ 143) : lowerPeriod w ≤ n := by
  unfold lowerPeriod
  refine max_le hn ?_
  let k := 10 * (w - 3) / 143
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hke : 143 * k ≤ 10 * (w - 3) := by
    simpa only [k, Nat.mul_comm] using Nat.div_mul_le_self (10 * (w - 3)) 143
  by_contra! h
  have hnp : n ≤ 2 * 3 ^ (k - 1) := by dsimp [k] at *; omega
  have hp : 256 ^ 10 * n ^ 143 ≤ 256 ^ 10 * (2 * 3 ^ (k - 1)) ^ 143 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnp 143)
  have hc : 256 ^ 10 * (2 * 3 ^ (k - 1)) ^ 143 < 3 ^ (143 * k) := by
    calc
      _ = (256 ^ 10 * 2 ^ 143) * 3 ^ ((k - 1) * 143) := by rw [mul_pow, ← pow_mul]; ring
      _ < 3 ^ 143 * 3 ^ ((k - 1) * 143) :=
        Nat.mul_lt_mul_of_pos_right period_constant (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have he : 3 ^ (143 * k) ≤ 3 ^ (10 * (w - 3)) :=
    Nat.pow_le_pow_right (by decide) hke
  omega

theorem capacity_den_pos (w r : ℕ) (hr : r < threshold w) :
    0 < (w + 1 - 3 * r) ^ 2 := by
  unfold threshold at hr
  have h := Nat.div_mul_le_self (11 * w) 1000
  have : 0 < w + 1 - 3 * r := by omega
  positivity

theorem div_le_roundedUp (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (((a + d - 1) / d : ℕ) : ℝ) := by
  have he := Nat.mod_add_div (a + d - 1) d
  have hm := Nat.mod_lt (a + d - 1) hd
  have hc : a ≤ ((a + d - 1) / d) * d := by
    rw [Nat.mul_comm]
    omega
  apply (div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  exact_mod_cast hc

theorem capacity_le_upper (w r : ℕ) (hr : r < threshold w) :
    capacity w r ≤ (capacityUpper w r : ℝ) := by
  exact div_le_roundedUp _ _ (capacity_den_pos w r hr)

theorem deficit_le_upper (w : ℕ) : deficit w ≤ (deficitUpper w : ℝ) := by
  unfold deficit deficitUpper
  push_cast
  apply Finset.sum_le_sum
  intro r hr
  exact mul_le_mul_of_nonneg_left (capacity_le_upper w r (Finset.mem_range.mp hr))
    (by positivity)

theorem finite_deficit_bound (n w : ℕ) (hw : 341 ≤ w) (hw' : w < 4096)
    (hn : lowerPeriod w ≤ n) :
    deficit w < (n : ℝ) * ((threshold w : ℝ) - 11 / 1000 * (w : ℝ)) := by
  have hm := threshold_margin w
  have hsub : ((1000 * threshold w - 11 * w : ℕ) : ℝ) =
      1000 * (threshold w : ℝ) - 11 * (w : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hb : 1000 * (deficitUpper w : ℝ) <
      (lowerPeriod w : ℝ) * ((1000 * threshold w - 11 * w : ℕ) : ℝ) := by
    exact_mod_cast finite_bound w hw hw'
  rw [hsub] at hb
  have hm' : (11 : ℝ) * (w : ℝ) + 1 ≤ 1000 * (threshold w : ℝ) := by
    exact_mod_cast hm
  have hc : (lowerPeriod w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    deficit w ≤ (deficitUpper w : ℝ) := deficit_le_upper w
    _ < (lowerPeriod w : ℝ) * ((threshold w : ℝ) - 11 / 1000 * (w : ℝ)) := by
      nlinarith
    _ ≤ (n : ℝ) * ((threshold w : ℝ) - 11 / 1000 * (w : ℝ)) :=
      mul_le_mul_of_nonneg_right hc (by linarith)

theorem occupation_of_window_budget (n w H : ℕ) (A : ℝ) (hn : 0 < n) (hw : 0 < w)
    (hbudget : (threshold w : ℝ) * (n : ℝ) - A ≤ (w : ℝ) * (H : ℝ))
    (hdeficit : A < (n : ℝ) * ((threshold w : ℝ) - 11 / 1000 * (w : ℝ))) :
    (11 : ℝ) / 1000 < (H : ℝ) / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  apply (lt_div_iff₀ hn').mpr
  have : (w : ℝ) * ((11 : ℝ) / 1000 * (n : ℝ)) < (w : ℝ) * (H : ℝ) := by
    nlinarith
  exact (mul_lt_mul_iff_right₀ hw').mp this

theorem finite_width_occupation (n w H : ℕ) (hw : 341 ≤ w) (hw' : w < 4096)
    (hn : 137500000001 ≤ n)
    (hwidth : 3 ^ (10 * (w - 3)) < 256 ^ 10 * n ^ 143)
    (hbudget : (threshold w : ℝ) * (n : ℝ) - deficit w ≤ (w : ℝ) * (H : ℝ)) :
    (11 : ℝ) / 1000 < (H : ℝ) / (n : ℝ) := by
  exact occupation_of_window_budget n w H (deficit w) (by omega) (by omega)
    hbudget (finite_deficit_bound n w hw hw' (lowerPeriod_le n w hw hn hwidth))

end

end CollatzConjecture.HighOddOccupationCertificate
