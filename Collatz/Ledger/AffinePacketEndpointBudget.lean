import Mathlib

/-! # Endpoint size budgets for a repeated affine word -/

namespace CollatzConjecture

private theorem affinePacket_centered_relation {p q t : ℕ} {C : ℤ} (z : ℕ → ℤ)
    (hword : ∀ j < t, (2 : ℤ) ^ p * z (j + 1) = (3 : ℤ) ^ q * z j + C) :
    let D := (2 : ℤ) ^ p - (3 : ℤ) ^ q
    (2 : ℤ) ^ (p * t) * (D * z t - C) = (3 : ℤ) ^ (q * t) * (D * z 0 - C) := by
  let D : ℤ := (2 : ℤ) ^ p - (3 : ℤ) ^ q
  change (2 : ℤ) ^ (p * t) * (D * z t - C) = (3 : ℤ) ^ (q * t) * (D * z 0 - C)
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev := ih (fun j hj => hword j (Nat.lt_succ_of_lt hj))
    have hstep : (2 : ℤ) ^ p * (D * z (t + 1) - C) =
        (3 : ℤ) ^ q * (D * z t - C) := by
      dsimp only [D]
      linear_combination ((2 : ℤ) ^ p - (3 : ℤ) ^ q) * hword t (Nat.lt_succ_self t)
    rw [Nat.mul_succ, Nat.mul_succ, pow_add, pow_add]
    linear_combination ((2 : ℤ) ^ (p * t)) * hstep + ((3 : ℤ) ^ q) * hprev

/-- A centered affine packet uses its binary grade at the entrance and its
    ternary grade at the exit. The powers are bounded by the absolute centered
    values as soon as the start lies away from the fixed point. -/
theorem affinePacket_endpoint_power_le_of_centered {p q : ℕ} {x y : ℤ}
    (h : (2 : ℤ) ^ p * y = (3 : ℤ) ^ q * x) (hx : x ≠ 0) :
    (2 : ℤ) ^ p ≤ |x| ∧ (3 : ℤ) ^ q ≤ |y| := by
  have hcop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hp : IsCoprime ((2 : ℤ) ^ p) ((3 : ℤ) ^ q) := hcop.pow_left.pow_right
  have hdx : (2 : ℤ) ^ p ∣ x := hp.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_right _ _)
  have hdy : (3 : ℤ) ^ q ∣ y := hp.symm.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_right _ _)
  have hy : y ≠ 0 := by
    intro he
    rw [he, mul_zero] at h
    exact hx ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num)))
  have hAbs {d v : ℤ} (hd : d ∣ v) : d ∣ |v| := by
    rcases le_or_gt 0 v with hv | hv
    · rwa [abs_of_nonneg hv]
    · rw [abs_of_neg hv]
      exact dvd_neg.mpr hd
  exact ⟨Int.le_of_dvd (abs_pos.mpr hx) (hAbs hdx),
    Int.le_of_dvd (abs_pos.mpr hy) (hAbs hdy)⟩

/-- A repeated affine word on integer endpoints must pay for its full binary
    and ternary grades from the sizes of its first and last states. -/
theorem repeatedAffinePacket_endpoint_height_budget {p q t : ℕ} {C : ℤ} (z : ℕ → ℤ)
    (hword : ∀ j < t, (2 : ℤ) ^ p * z (j + 1) = (3 : ℤ) ^ q * z j + C)
    (hC : 0 ≤ C) (hx : 0 ≤ z 0) (hy : 0 ≤ z t)
    (hne : ((2 : ℤ) ^ p - (3 : ℤ) ^ q) * z 0 - C ≠ 0) :
    let D := (2 : ℤ) ^ p - (3 : ℤ) ^ q
    (2 : ℤ) ^ (p * t) ≤ |D| * z 0 + C ∧ (3 : ℤ) ^ (q * t) ≤ |D| * z t + C := by
  let D : ℤ := (2 : ℤ) ^ p - (3 : ℤ) ^ q
  have ⟨hstart, hend⟩ :=
    affinePacket_endpoint_power_le_of_centered (affinePacket_centered_relation z hword) hne
  have hsize {w : ℤ} (hw : 0 ≤ w) : |D * w - C| ≤ |D| * w + C := by
    have ht := abs_sub_le (D * w) (0 : ℤ) C
    simpa only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hw, abs_of_nonneg hC] using ht
  exact ⟨hstart.trans (hsize hx), hend.trans (hsize hy)⟩

/-- At an internal phase, the consumed portion of the binary valuation is
    replaced by its ternary grade in the difference of consecutive copies. -/
theorem affinePacket_internal_twoPlace_dvd {full used grade : ℕ} {start delta : ℤ}
    (hle : used ≤ full) (hstart : (2 : ℤ) ^ full ∣ start)
    (hphase : (2 : ℤ) ^ used * delta = (3 : ℤ) ^ grade * start) :
    (2 : ℤ) ^ (full - used) * (3 : ℤ) ^ grade ∣ delta := by
  obtain ⟨c, hc⟩ := hstart
  have hpow : (2 : ℤ) ^ full = (2 : ℤ) ^ used * (2 : ℤ) ^ (full - used) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hnz : (2 : ℤ) ^ used ≠ 0 := by positivity
  refine ⟨c, mul_left_cancel₀ hnz ?_⟩
  calc
    (2 : ℤ) ^ used * delta = (3 : ℤ) ^ grade * start := hphase
    _ = (2 : ℤ) ^ used * ((2 : ℤ) ^ (full - used) * (3 : ℤ) ^ grade * c) := by
      rw [hc, hpow]
      ring

#print axioms affinePacket_endpoint_power_le_of_centered
#print axioms repeatedAffinePacket_endpoint_height_budget
#print axioms affinePacket_internal_twoPlace_dvd

end CollatzConjecture
