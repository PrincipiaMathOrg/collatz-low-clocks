import Collatz.Community.Ledger.PairClockApplications

/-!
# Gaps forced by a signed polynomial schedule

For monotone exponent sequences t and w, compare the window ending
at k+1 with the window starting at k. The first controls the size of
the last term by the earlier input powers and the scheduled output.
At the second, a power of two divides every term except possibly the
constant coefficient term, so it divides that term too.
-/

namespace CollatzConjecture.SignedGapBound
open Finset

/-- The common dyadic factor of the output and the positive-degree
terms cannot exceed the absolute value of the constant term. -/
theorem start_bound (c : ℕ → ℤ) (d D : ℕ) (t w : ℕ → ℕ)
    (h0 : c 0 ≠ 0) (ht : Monotone t) (k : ℕ)
    (hs : (D:ℤ)*2^w k = ∑ j ∈ range (d+1), c j * 2^t (k+j)) :
    (2:ℤ)^min (w k) (t (k+1)) ≤ |c 0| * 2^t k := by
  rw [sum_range_succ', Nat.add_zero] at hs
  have hd : (2:ℤ)^min (w k) (t (k+1)) ∣ c 0 * 2^t k := by
    rw [← sub_eq_iff_eq_add'.mpr hs]
    apply dvd_sub
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (min_le_left _ _)) _
    · apply dvd_sum
      intro j _
      exact dvd_mul_of_dvd_right
        (pow_dvd_pow _ ((min_le_right _ _).trans (ht (by omega)))) _
  have hl := Int.le_of_dvd
    (abs_pos.mpr (mul_ne_zero h0 (by positivity))) ((dvd_abs _ _).mpr hd)
  rwa [abs_mul, abs_of_pos (show 0 < (2:ℤ)^t k by positivity)] at hl

/-- The final coefficient has absolute value at least one. All earlier
input powers are at most the power at k. -/
theorem end_bound (c : ℕ → ℤ) (d D : ℕ) (t w : ℕ → ℕ)
    (hc : c d ≠ 0) (ht : Monotone t) (i k : ℕ) (hi : i+d = k+1)
    (hs : (D:ℤ)*2^w i = ∑ j ∈ range (d+1), c j * 2^t (i+j)) :
    (2:ℤ)^t (k+1) ≤ (D:ℤ)*2^w i + (∑ j ∈ range d, |c j|) * 2^t k := by
  rw [sum_range_succ, hi] at hs
  have earlier : |∑ j ∈ range d, c j * (2:ℤ)^t (i+j)| ≤
      (∑ j ∈ range d, |c j|) * 2^t k := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j hj
    have hj' := mem_range.mp hj
    rw [abs_mul,abs_of_pos (show 0 < (2:ℤ)^t (i+j) by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by decide) (ht (by omega))) (abs_nonneg _)
  calc
    (2:ℤ)^t (k+1) ≤ |c d * 2^t (k+1)| := by
      rw [abs_mul,abs_of_pos (show 0 < (2:ℤ)^t (k+1) by positivity)]
      exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hc)
    _ = |(D:ℤ)*2^w i - ∑ j ∈ range d, c j * 2^t (i+j)| := by
      rw [sub_eq_iff_eq_add'.mpr hs]
    _ ≤ _ := by
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (show 0 ≤ (D:ℤ)*2^w i by positivity)]
      exact add_le_add le_rfl earlier

/-- A nonmonomial signed schedule forces uniformly bounded input gaps
as soon as there is a complete window ending at the next input. -/
theorem gap_bound (c : ℕ → ℤ) (d D : ℕ) (t w : ℕ → ℕ)
    (hd : 1 ≤ d) (h0 : c 0 ≠ 0) (hc : c d ≠ 0) (hD : 0 < D)
    (ht : Monotone t) (hw : Monotone w)
    (hs : ∀ i, (D:ℤ)*2^w i = ∑ j ∈ range (d+1), c j * 2^t (i+j)) :
    ∀ k ≥ d-1, (2:ℤ)^(t (k+1)-t k) ≤ (∑ j ∈ range d, |c j|) + D*|c 0| := by
  intro k hk
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℤ)^t k by positivity)
  rw [← pow_add, Nat.sub_add_cancel (ht (Nat.le_succ k)), add_mul, mul_assoc (D:ℤ)]
  have low := start_bound c d D t w h0 ht k (hs k)
  rcases le_total (t (k+1)) (w k) with h|h
  · rw [min_eq_right h] at low
    have hs₀ : 0 ≤ (∑ j ∈ range d, |c j|) * 2^t k :=
      mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    exact low.trans ((le_mul_of_one_le_left (by positivity)
      (show (1:ℤ) ≤ D by omega)).trans (le_add_of_nonneg_left hs₀))
  · rw [min_eq_left h] at low
    let i := k+1-d
    have hi : i+d = k+1 := by dsimp [i]; omega
    have hi' : i ≤ k := by omega
    have hiw : (2:ℤ)^w i ≤ |c 0| * 2^t k :=
      (pow_le_pow_right₀ (by decide) (hw hi')).trans low
    rw [add_comm]
    exact (end_bound c d D t w hc ht i k hi (hs i)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hiw (by positivity)) le_rfl)

theorem gap_bound_nat (c : ℕ → ℤ) (d D : ℕ) (t w : ℕ → ℕ)
    (hd : 1 ≤ d) (h0 : c 0 ≠ 0) (hc : c d ≠ 0) (hD : 0 < D)
    (ht : Monotone t) (hw : Monotone w)
    (hs : ∀ i, (D:ℤ)*2^w i = ∑ j ∈ range (d+1), c j * 2^t (i+j)) :
    ∀ k ≥ d-1, (2:ℕ)^(t (k+1)-t k) ≤ (∑ j ∈ range d, (c j).natAbs) + D*(c 0).natAbs := by
  intro k hk
  apply Int.ofNat_le.mp
  push_cast
  simpa only [Int.natCast_natAbs] using gap_bound c d D t w hd h0 hc hD ht hw hs k hk

#print axioms gap_bound
#print axioms gap_bound_nat

end CollatzConjecture.SignedGapBound

/-!
# An isolated doubling forces a monomial

After division by the baseline power of two, the source has a single
doubling between two plateaus. Each signed filter coefficient contributes
to exactly one increment. An output that can only stay put or at least
double must therefore have exactly one nonzero coefficient.
-/

namespace CollatzConjecture.IsolatedMonomial
open Finset

/-- The increment at index i reads off the coefficient with index d - i. -/
theorem increment (d : ℕ) (a : ℝ) (X Y c : ℕ → ℝ)
    (hlo : ∀ i ≤ d, X i = a)
    (hhi : ∀ i, d+1 ≤ i → i ≤ 2*d+1 → X i = 2*a)
    (hf : ∀ i ≤ d+1, Y i = ∑ j ∈ range (d+1), c j * 2^j * X (i+j))
    (i : ℕ) (hi : i ≤ d) :
    Y (i+1) - Y i = a * 2^(d-i) * c (d-i) := by
  rw [hf (i+1) (by omega), hf i (by omega), ← sum_sub_distrib]
  rw [sum_eq_single_of_mem (d-i) (mem_range.mpr (by omega))]
  · rw [hhi (i+1+(d-i)) (by omega) (by omega), hlo (i+(d-i)) (by omega)]
    ring
  · intro j hj hne
    have hj' := mem_range.mp hj
    by_cases h : i+j < d
    · rw [hlo (i+1+j) (by omega), hlo (i+j) (by omega), sub_self]
    · rw [hhi (i+1+j) (by omega) (by omega), hhi (i+j) (by omega) (by omega), sub_self]

/-- With positive initial value and just one doubling in total, every
strict change goes directly from the initial value to the final one. -/
private theorem single_jump (d : ℕ) (Y : ℕ → ℝ) (hp : 0 < Y 0)
    (hend : Y (d+1) = 2 * Y 0)
    (hstep : ∀ i ≤ d, Y (i+1) = Y i ∨ 2 * Y i ≤ Y (i+1))
    (i k : ℕ) (hi : i ≤ d) (hk : k ≤ d)
    (hni : Y (i+1) ≠ Y i) (hnk : Y (k+1) ≠ Y k) :
    i = k := by
  have low (j : ℕ) (hj : j ≤ d+1) : Y 0 ≤ Y j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have h := ih (by omega)
      rcases hstep j (by omega) with h' | h' <;> linarith
  have mono (j l : ℕ) (hjl : j ≤ l) (hl : l ≤ d+1) : Y j ≤ Y l := by
    induction l with
    | zero => simp [show j = 0 by omega]
    | succ l ih =>
      rcases Nat.eq_or_lt_of_le hjl with h | h
      · exact le_of_eq (congrArg Y h)
      · have h₁ := ih (by omega) (by omega)
        have h₂ := low l (by omega)
        rcases hstep l (by omega) with h' | h' <;> linarith
  have di := (hstep i hi).resolve_left hni
  have dk := (hstep k hk).resolve_left hnk
  rcases lt_trichotomy i k with h | h | h
  · linarith only [di, dk, low i (by omega), mono (i+1) k h (by omega),
      mono (k+1) (d+1) (by omega) le_rfl, hp, hend]
  · exact h
  · linarith only [di, dk, low k (by omega), mono (k+1) i h (by omega),
      mono (i+1) (d+1) (by omega) le_rfl, hp, hend]

/-- On the normalized source corresponding to the gap word 1^d 2 1^d,
a real signed filter with admissible output must be a monomial. -/
theorem monomial (d : ℕ) (a : ℝ) (ha : 0 < a) (X Y c : ℕ → ℝ)
    (hlo : ∀ i ≤ d, X i = a)
    (hhi : ∀ i, d+1 ≤ i → i ≤ 2*d+1 → X i = 2*a)
    (hf : ∀ i ≤ d+1, Y i = ∑ j ∈ range (d+1), c j * 2^j * X (i+j))
    (hp : 0 < Y 0)
    (hstep : ∀ i ≤ d, Y (i+1) = Y i ∨ 2 * Y i ≤ Y (i+1)) :
    ∃! j : ℕ, j ≤ d ∧ c j ≠ 0 := by
  have hend : Y (d+1) = 2 * Y 0 := by
    rw [hf (d+1) le_rfl, hf 0 (by omega), mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have hj' := mem_range.mp hj
    rw [hhi (d+1+j) (by omega) (by omega), hlo (0+j) (by omega)]
    ring
  have ex : ∃ j : ℕ, j ≤ d ∧ c j ≠ 0 := by
    by_contra! h
    have hz : Y 0 = 0 := by
      rw [hf 0 (by omega)]
      refine sum_eq_zero ?_
      intro j hj
      have hj' := mem_range.mp hj
      rw [h j (by omega), zero_mul, zero_mul]
    exact hp.ne' hz
  have jump (j : ℕ) (hj : j ≤ d) (hn : c j ≠ 0) :
      Y (d-j+1) ≠ Y (d-j) := by
    apply sub_ne_zero.mp
    rw [increment d a X Y c hlo hhi hf (d-j) (by omega),
        show d-(d-j) = j by omega]
    exact mul_ne_zero (by positivity) hn
  obtain ⟨j,hj,hn⟩ := ex
  refine ⟨j, ⟨hj,hn⟩, ?_⟩
  rintro k ⟨hk,hnk⟩
  have eq := single_jump d Y hp hend hstep (d-k) (d-j) (by omega) (by omega)
    (jump k hk hnk) (jump j hj hn)
  omega

#print axioms increment
#print axioms monomial
end CollatzConjecture.IsolatedMonomial
