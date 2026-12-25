import Mathlib

/-! # Harmonic sums over a residue class (Tao, (5.25))

Lemma L2 of the plan by @mali (note n-93d5570df3): for `0 < M0 ≤ M1`, the sum of `1/M` over the
`M ∈ [M0, M1]` in one class mod `q` is at most `1/M0 + log(M1/M0)/q`. -/

namespace CollatzConjecture.TaoTransfer

lemma inv_le_log_step {q M : ℕ} (hq : 0 < q) (hM : q < M) :
    (1 : ℝ) / M ≤ 1 / (q : ℝ) * (Real.log M - Real.log ((M - q : ℕ) : ℝ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hM' : (0 : ℝ) < M := by exact_mod_cast hq.trans hM
  have hd : (0 : ℝ) < ((M - q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hM
  have h := Real.log_le_sub_one_of_pos (div_pos hd hM')
  rw [Real.log_div hd.ne' hM'.ne', Nat.cast_sub hM.le, sub_div, div_self hM'.ne'] at h
  rw [Nat.cast_sub hM.le]
  have h2 : (q : ℝ) / M ≤ Real.log M - Real.log ((M : ℝ) - q) := by linarith
  calc (1 : ℝ) / M = 1 / q * (q / M) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem sum_inv_residue_le (q a M0 M1 : ℕ) (hq : 0 < q) (hM0 : 0 < M0) (hM : M0 ≤ M1) :
    ∑ M ∈ (Finset.Icc M0 M1).filter (fun M => M % q = a % q), (1 : ℝ) / M
      ≤ 1 / M0 + (1 / (q : ℝ)) * Real.log ((M1 : ℝ) / M0) := by
  have h0 : (0 : ℝ) < M0 := by exact_mod_cast hM0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  induction M1 using Nat.strong_induction_on with
  | _ M1 ih =>
    have h1 : (0 : ℝ) < M1 := by exact_mod_cast hM0.trans_le hM
    by_cases hbig : M0 + q ≤ M1
    · by_cases hc : M1 % q = a % q
      · -- peel off `M1`; the previous class element is `M1 - q`
        have hsub : (Finset.Icc M0 M1).filter (fun M => M % q = a % q) ⊆
            insert M1 ((Finset.Icc M0 (M1 - q)).filter (fun M => M % q = a % q)) := by
          intro M h
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at h ⊢
          rcases Nat.lt_or_ge (M1 - q) M with h' | h'
          · left
            have hd : q ∣ M1 - M := (Nat.modEq_iff_dvd' h.1.2).mp (h.2.trans hc.symm)
            have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
            omega
          · exact Or.inr ⟨⟨h.1.1, h'⟩, h.2⟩
        have hd : (0 : ℝ) < ((M1 - q : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < M1 - q by omega)
        have hnot : M1 ∉ (Finset.Icc M0 (M1 - q)).filter (fun M => M % q = a % q) := by
          simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have hI := ih (M1 - q) (by omega) (by omega)
        have hs := inv_le_log_step hq (show q < M1 by omega)
        have hS := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun M : ℕ => (1 : ℝ) / M) (fun _ _ _ => by positivity)
        rw [Finset.sum_insert hnot] at hS
        rw [Real.log_div hd.ne' h0.ne'] at hI
        rw [Real.log_div h1.ne' h0.ne']
        refine hS.trans ((add_le_add hs hI).trans (le_of_eq (by ring)))
      · have hsub : (Finset.Icc M0 M1).filter (fun M => M % q = a % q) =
            (Finset.Icc M0 (M1 - 1)).filter (fun M => M % q = a % q) := by
          ext M
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h2, h3⟩, h4⟩
            have : M ≠ M1 := fun e => hc (e ▸ h4)
            exact ⟨⟨h2, by omega⟩, h4⟩
          · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨⟨h2, by omega⟩, h4⟩
        rw [hsub]
        refine (ih (M1 - 1) (by omega) (by omega)).trans ?_
        have h2 : (0 : ℝ) < ((M1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M1 - 1 by omega)
        have h3 : ((M1 - 1 : ℕ) : ℝ) ≤ M1 := by exact_mod_cast Nat.sub_le _ _
        have h4 := Real.log_le_log (div_pos h2 h0) (div_le_div_of_nonneg_right h3 h0.le)
        have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 / (q : ℝ))
        linarith
    · -- fewer than `q` consecutive integers: at most one term
      have hcard : ((Finset.Icc M0 M1).filter (fun M => M % q = a % q)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
        rcases le_total x y with h | h
        · have hd := (Nat.modEq_iff_dvd' h).mp (hx.2.trans hy.2.symm)
          have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
        · have hd := (Nat.modEq_iff_dvd' h).mp (hy.2.trans hx.2.symm)
          have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
      have hs := Finset.sum_le_card_nsmul ((Finset.Icc M0 M1).filter (fun M => M % q = a % q)) (fun M : ℕ => (1 : ℝ) / M) (1 / M0) (fun M h => by
        simp only [Finset.mem_filter, Finset.mem_Icc] at h
        exact one_div_le_one_div_of_le h0 (by exact_mod_cast h.1.1))
      have hl : 0 ≤ 1 / (q : ℝ) * Real.log ((M1 : ℝ) / M0) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by
          rw [le_div_iff₀ h0, one_mul]; exact_mod_cast hM))
      rw [nsmul_eq_mul] at hs
      have : (((Finset.Icc M0 M1).filter (fun M => M % q = a % q)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      have h5 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 1 / M0)
      linarith

end CollatzConjecture.TaoTransfer
