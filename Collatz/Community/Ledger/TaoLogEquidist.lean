import Mathlib
import Collatz.Community.Ledger.TaoResidueHarmonic

/-! # Logarithmic equidistribution in residue classes (Tao §5, step L5 of note n-93d5570df3)

`Hq q a M0 M1` is the sum of `1/M` over `M ∈ [M0, M1]` with `M ≡ a mod q`. It equals
`log(M1/M0)/q` up to an error `1/M0`, for every class. Hence each odd class mod `2^k` carries the
fraction `2^{1-k}` of the logarithmic mass of the odd numbers, up to `2/M0` before normalising. -/

namespace CollatzConjecture.TaoTransfer

/-- Harmonic sum over a residue class. -/
noncomputable def Hq (q a M0 M1 : ℕ) : ℝ :=
  ∑ M ∈ (Finset.Icc M0 M1).filter (fun M => M % q = a % q), (1 : ℝ) / M

lemma Hq_nonneg (q a M0 M1 : ℕ) : 0 ≤ Hq q a M0 M1 :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma log_step_le_inv {q M : ℕ} (hM : 0 < M) (hq : 0 < q) :
    1 / (q : ℝ) * (Real.log ((M + q : ℕ) : ℝ) - Real.log M) ≤ 1 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hd : (0 : ℝ) < ((M + q : ℕ) : ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hd hM')
  rw [Real.log_div hd.ne' hM'.ne'] at h
  have h2 : ((M + q : ℕ) : ℝ) / M - 1 = q / M := by push_cast; field_simp; ring
  rw [h2] at h
  calc _ ≤ 1 / (q : ℝ) * (q / M) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- Lower companion of `sum_inv_residue_le`. -/
theorem le_sum_inv_residue (q a M0 M1 : ℕ) (hq : 0 < q) (hM0 : 0 < M0) (hM : M0 ≤ M1) :
    1 / (q : ℝ) * (Real.log ((M1 + 1 : ℕ) : ℝ) - Real.log ((M0 + q : ℕ) : ℝ)) ≤ Hq q a M0 M1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  induction M1 using Nat.strong_induction_on with
  | _ M1 ih =>
    have h1 : (0 : ℝ) < ((M1 + 1 : ℕ) : ℝ) := by positivity
    by_cases hbig : M0 + q ≤ M1
    · -- the class has an element `x` in `(M1 - q, M1]`
      obtain ⟨x, hx1, hx2, hxc⟩ : ∃ x, M1 < x + q ∧ x ≤ M1 ∧ x % q = a % q := by
        have ha := Nat.mod_lt a hq
        have hr := Nat.mod_lt M1 hq
        have hdm := Nat.div_add_mod M1 q
        rcases le_or_gt (a % q) (M1 % q) with h | h
        · exact ⟨q * (M1 / q) + a % q, by omega, by omega, by simp⟩
        · have hpos : 0 < M1 / q := Nat.div_pos (by omega) hq
          obtain ⟨t, ht⟩ : ∃ t, M1 / q = t + 1 := ⟨M1 / q - 1, by omega⟩
          rw [ht, Nat.mul_add, Nat.mul_one] at hdm
          exact ⟨q * t + a % q, by omega, by omega, by simp⟩
      have hx0 : 0 < x := by omega
      have hstep := log_step_le_inv hx0 hq
      have hmono : Real.log ((M1 + 1 : ℕ) : ℝ) ≤ Real.log ((x + q : ℕ) : ℝ) :=
        Real.log_le_log h1 (by exact_mod_cast hx1)
      rcases Nat.lt_or_ge (x - 1) M0 with hlt | hge
      · -- `x = M0`: a single term is enough
        have hxM : x = M0 := by omega
        subst hxM
        have hmem : x ∈ (Finset.Icc x M1).filter (fun M => M % q = a % q) := by
          simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨le_rfl, hx2⟩, hxc⟩
        have hle := Finset.single_le_sum (f := fun M : ℕ => (1 : ℝ) / M)
          (fun _ _ => by positivity) hmem
        have hz : 1 / (q : ℝ) * (Real.log ((M1 + 1 : ℕ) : ℝ) - Real.log ((x + q : ℕ) : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        exact hz.trans (Hq_nonneg _ _ _ _)
      · have hI := ih (x - 1) (by omega) hge
        have hnot : x ∉ (Finset.Icc M0 (x - 1)).filter (fun M => M % q = a % q) := by
          simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have hsub : insert x ((Finset.Icc M0 (x - 1)).filter (fun M => M % q = a % q)) ⊆
            (Finset.Icc M0 M1).filter (fun M => M % q = a % q) := by
          intro M h
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at h ⊢
          rcases h with rfl | h
          · exact ⟨⟨by omega, hx2⟩, hxc⟩
          · exact ⟨⟨h.1.1, by omega⟩, h.2⟩
        have hS := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun M : ℕ => (1 : ℝ) / M) (fun _ _ _ => by positivity)
        rw [Finset.sum_insert hnot] at hS
        rw [show x - 1 + 1 = x by omega] at hI
        have hm := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / (q : ℝ))
        unfold Hq at hI ⊢
        simp only [mul_sub] at hI hstep ⊢
        linarith
    · have hl : Real.log ((M1 + 1 : ℕ) : ℝ) ≤ Real.log ((M0 + q : ℕ) : ℝ) :=
        Real.log_le_log h1 (by exact_mod_cast (by omega : M1 + 1 ≤ M0 + q))
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans
        (Hq_nonneg _ _ _ _)

/-- **Two-sided estimate**: every class mod `q` has harmonic mass `log(M1/M0)/q` up to `1/M0`. -/
theorem abs_Hq_sub_le (q a M0 M1 : ℕ) (hq : 0 < q) (hM0 : 0 < M0) (hM : M0 ≤ M1) :
    |Hq q a M0 M1 - 1 / (q : ℝ) * Real.log ((M1 : ℝ) / M0)| ≤ 1 / M0 := by
  have h0 : (0 : ℝ) < M0 := by exact_mod_cast hM0
  have h1 : (0 : ℝ) < M1 := by exact_mod_cast hM0.trans_le hM
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hU : Hq q a M0 M1 ≤ _ := sum_inv_residue_le q a M0 M1 hq hM0 hM
  have hL := le_sum_inv_residue q a M0 M1 hq hM0 hM
  have hs := log_step_le_inv hM0 hq
  have hm : Real.log M1 ≤ Real.log ((M1 + 1 : ℕ) : ℝ) :=
    Real.log_le_log h1 (by exact_mod_cast Nat.le_succ _)
  have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 / (q : ℝ))
  rw [Real.log_div h1.ne' h0.ne'] at hU ⊢
  simp only [mul_sub] at hU hL hs ⊢
  rw [abs_le]; constructor <;> linarith

/-- **Logarithmic equidistribution**: a class mod `2^k` (`k ≥ 1`) has `2^{1-k}` times the harmonic
mass of the odd numbers, up to `2/M0`. -/
theorem abs_class_sub_odd_le (k r M0 M1 : ℕ) (hk : 1 ≤ k) (hM0 : 0 < M0) (hM : M0 ≤ M1) :
    |Hq (2 ^ k) r M0 M1 - 2 / (2 : ℝ) ^ k * Hq 2 1 M0 M1| ≤ 2 / M0 := by
  have h0 : (0 : ℝ) < M0 := by exact_mod_cast hM0
  have hA := abs_Hq_sub_le (2 ^ k) r M0 M1 (by positivity) hM0 hM
  have hB := abs_Hq_sub_le 2 1 M0 M1 (by norm_num) hM0 hM
  push_cast at hA hB
  have hc0 : 0 ≤ 2 / (2 : ℝ) ^ k := by positivity
  have hc1 : 2 / (2 : ℝ) ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hB' := mul_le_mul hc1 hB (abs_nonneg _) zero_le_one
  rw [← abs_of_nonneg hc0, ← abs_mul, one_mul] at hB'
  have e : Hq (2 ^ k) r M0 M1 - 2 / (2 : ℝ) ^ k * Hq 2 1 M0 M1 =
      (Hq (2 ^ k) r M0 M1 - 1 / (2 : ℝ) ^ k * Real.log ((M1 : ℝ) / M0)) -
      2 / (2 : ℝ) ^ k * (Hq 2 1 M0 M1 - 1 / 2 * Real.log ((M1 : ℝ) / M0)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add hA hB').trans (le_of_eq (by ring)))

/-- Normalised form: under the logarithmic law on the odd numbers of `[M0, M1]`, each odd
class `r` mod `2^k` has probability `2^{1-k}` up to `2 / (M0 · H)`, `H` the total mass. -/
theorem abs_logProb_sub_le (k r M0 M1 : ℕ) (hk : 1 ≤ k) (hM0 : 0 < M0) (hM : M0 ≤ M1)
    (hH : 0 < Hq 2 1 M0 M1) :
    |Hq (2 ^ k) r M0 M1 / Hq 2 1 M0 M1 - 2 / (2 : ℝ) ^ k| ≤ 2 / (M0 * Hq 2 1 M0 M1) := by
  have h := abs_class_sub_odd_le k r M0 M1 hk hM0 hM
  have e : Hq (2 ^ k) r M0 M1 / Hq 2 1 M0 M1 - 2 / (2 : ℝ) ^ k =
      (Hq (2 ^ k) r M0 M1 - 2 / (2 : ℝ) ^ k * Hq 2 1 M0 M1) / Hq 2 1 M0 M1 := by
    field_simp
  rw [e, abs_div, abs_of_pos hH, div_le_iff₀ hH]
  refine h.trans (le_of_eq ?_)
  have h0 : (M0 : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  field_simp

end CollatzConjecture.TaoTransfer
