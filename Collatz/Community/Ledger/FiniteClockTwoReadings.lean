import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite weighted first-hit readings, with a separate value for nonarrival. -/

namespace CollatzConjecture.FiniteClockTwoReadings

variable {ι : Type*}

/-- An infinite first-hit clock has discount zero, including at the endpoint `s = 1`. -/
def discount (s : ℝ) : Option ℕ → ℝ
  | none => 0
  | some k => s ^ k

/-- A hit exactly at the deadline has already arrived. -/
def afterDeadline (H : ℕ) (h : Option ℕ) (a : ℝ) : ℝ :=
  match h with
  | none => a
  | some k => if H < k then a else 0

def reading (I : Finset ι) (w : ι → ℝ) (h : ι → Option ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ I, w i * (1 - discount s (h i))

def pending (I : Finset ι) (w : ι → ℝ) (h : ι → Option ℕ) (H : ℕ) : ℝ :=
  ∑ i ∈ I, afterDeadline H (h i) (w i)

theorem discount_sq (s : ℝ) (h : Option ℕ) :
    discount (s ^ 2) h = (discount s h) ^ 2 := by
  cases h with
  | none => simp [discount]
  | some k => simp [discount, ← pow_mul, Nat.mul_comm 2 k]

private theorem discount_bounds {s : ℝ} (h : Option ℕ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ discount s h ∧ discount s h ≤ 1 := by
  cases h with
  | none => simp [discount]
  | some k => exact ⟨pow_nonneg hs k, pow_le_one₀ hs hs'⟩

/-- Exact signed difference between two readings with the same weights. -/
theorem reading_identity (I : Finset ι) (w : ι → ℝ) (h : ι → Option ℕ) (s x : ℝ) :
    reading I w h (s ^ 2) - (1 + x) * reading I w h s =
      ∑ i ∈ I, w i * (1 - discount s (h i)) * (discount s (h i) - x) := by
  unfold reading
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [discount_sq]
  ring

/-- The debit uses only the actual loss of the indices still pending.
The later reading may have larger weights on every index. -/
theorem pending_loss_bound (I : Finset ι) (w W : ι → ℝ) (h : ι → Option ℕ)
    (s : ℝ) (H : ℕ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hwW : ∀ i ∈ I, w i ≤ W i) :
    (1 + s ^ H) * reading I w h s ≤ reading I W h (s ^ 2) +
      s ^ H * pending I (fun i => w i * (1 - discount s (h i))) h H := by
  unfold reading pending
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [discount_sq]
  let z := discount s (h i)
  change (1 + s ^ H) * (w i * (1 - z)) ≤
    W i * (1 - z ^ 2) + s ^ H * afterDeadline H (h i) (w i * (1 - z))
  obtain ⟨hz, hz'⟩ := discount_bounds (h i) hs hs'
  have hq : 0 ≤ w i * (1 - z) := mul_nonneg (hw i hi) (sub_nonneg.mpr hz')
  have hsq : 0 ≤ 1 - z ^ 2 := by
    have hl : 0 ≤ 1 + z := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz' : 0 ≤ 1 - z) hl]
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_right (hwW i hi) hsq) _)
  rw [show w i * (1 - z ^ 2) = (1 + z) * (w i * (1 - z)) by ring]
  have late :
      (1 + s ^ H) * (w i * (1 - z)) ≤
      (1 + z) * (w i * (1 - z)) + s ^ H * (w i * (1 - z)) := by
    nlinarith only [mul_nonneg (hz : 0 ≤ z) hq]
  cases hc : h i with
  | none => exact late
  | some k =>
    by_cases hk : H < k
    · simpa [afterDeadline, hk] using late
    · have hxz : s ^ H ≤ z := by
        simpa [z, hc, discount] using pow_le_pow_of_le_one hs hs' (Nat.le_of_not_gt hk)
      simp [afterDeadline, hk]
      exact mul_le_mul_of_nonneg_right (add_le_add_right hxz 1) hq

/-- The form suitable for a known upper envelope `w i ≤ C * v i` on the first weights. -/
theorem two_readings (I : Finset ι) (w W v : ι → ℝ) (h : ι → Option ℕ)
    (s C : ℝ) (H : ℕ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hwW : ∀ i ∈ I, w i ≤ W i)
    (hcap : ∀ i ∈ I, w i ≤ C * v i) :
    reading I w h s ≤ (reading I W h (s ^ 2) + C * s ^ H * pending I v h H) /
      (1 + s ^ H) := by
  have hpow := pow_nonneg hs H
  have hm : pending I (fun i => w i * (1 - discount s (h i))) h H ≤
      C * pending I v h H := by
    unfold pending
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hb := (discount_bounds (h i) hs hs').1
    have hle : w i * (1 - discount s (h i)) ≤ C * v i :=
      le_trans (by nlinarith only [mul_nonneg (hw i hi) hb]) (hcap i hi)
    cases hc : h i with
    | none => simpa [hc, afterDeadline] using hle
    | some k =>
      by_cases hk : H < k
      · simpa [hc, afterDeadline, hk] using hle
      · simp [afterDeadline, hk]
  apply (le_div_iff₀ (by linarith : 0 < 1 + s ^ H)).2
  calc
    reading I w h s * (1 + s ^ H) = (1 + s ^ H) * reading I w h s := mul_comm _ _
    _ ≤ _ := pending_loss_bound I w W h s H hs hs' hw hwW
    _ ≤ reading I W h (s ^ 2) + s ^ H * (C * pending I v h H) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hm hpow) _
    _ = _ := by ring

end CollatzConjecture.FiniteClockTwoReadings
