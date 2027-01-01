import Mathlib.Tactic

namespace CollatzConjecture.SlotGapTelescope

/-- Slot-gap identity form: `G_k(slot_r) = 3^(-r) (G_{max(k-r,0)} -
    G_{s-r})` as a definition of the slot gap from the gap sequence
    `G`; the content is the scaling/telescoping consequences. -/
def slotGap (G : ℕ → ℚ) (s k r : ℕ) : ℚ :=
  (3 : ℚ) ^ (-(r : ℤ)) * (G (max (k - r) 0) - G (s - r))

/-- Scaling: multiplying back by `3^r` recovers the gap difference. -/
theorem slotGap_scaled (G : ℕ → ℚ) (s k r : ℕ) :
    (3 : ℚ) ^ r * slotGap G s k r = G (max (k - r) 0) - G (s - r) := by
  unfold slotGap
  rw [← mul_assoc]
  have h : (3 : ℚ) ^ r * (3 : ℚ) ^ (-(r : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
    simp
  rw [h, one_mul]

/-- MDB telescoping: sum of successive deficit differences telescopes
    to endpoint difference, conditional form. -/
theorem telescope (D : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (D (k + 1) - D k) = D n - D 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Conditional MDB bound: if each deficit step is at most `c`
    (from `min psi ≥ c` hypothesis, explicit) then total deficit
    growth over `n` steps is at most `n * c`. -/
theorem deficit_growth_bound (D : ℕ → ℚ) {c : ℚ} (n : ℕ)
    (hstep : ∀ k, k < n → D (k + 1) - D k ≤ c) :
    D n - D 0 ≤ n * c := by
  rw [← telescope D n]
  calc ∑ k ∈ Finset.range n, (D (k + 1) - D k)
      ≤ ∑ _k ∈ Finset.range n, c :=
        Finset.sum_le_sum (fun k hk => hstep k (Finset.mem_range.mp hk))
  _ = n * c := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Mean-normalised deficit: average step at most `c`. -/
theorem deficit_mean_bound (D : ℕ → ℚ) {c : ℚ} {n : ℕ} (hn : 0 < n)
    (hstep : ∀ k, k < n → D (k + 1) - D k ≤ c) :
    (D n - D 0) / n ≤ c := by
  have h := deficit_growth_bound D n hstep
  rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℚ) < n)]
  linarith [h]

end CollatzConjecture.SlotGapTelescope
