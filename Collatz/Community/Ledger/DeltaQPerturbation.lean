import Mathlib

namespace DeltaQPerturbation

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Finset ι} {A B : Matrix ι ι ℝ} {s : ℕ} {eta : ℝ}

/-- Overlap of two rows of `M ^ q` on `T`. -/
def overlap (M : Matrix ι ι ℝ) (q : ℕ) (i j : ι) : ℝ :=
  ∑ k ∈ T, min ((M ^ q) i k) ((M ^ q) j k)

/-- Dobrushin coefficient on `T`, as in lean-9ce896223d54. -/
def delta (M : Matrix ι ι ℝ) (q : ℕ) (hT : T.Nonempty) : ℝ :=
  1 - T.inf' hT (fun i => T.inf' hT (fun j => overlap (T := T) M q i j))

section Aux

variable {M : Matrix ι ι ℝ}

lemma pow_nonneg (hM : ∀ i k, 0 ≤ M i k) : ∀ q i k, 0 ≤ (M ^ q) i k := by
  intro q
  induction q with
  | zero =>
      intro i k
      by_cases h : i = k
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
  | succ q ih =>
      intro i k
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (ih i j) (hM j k)

lemma pow_apply_eq_zero_of_not_mem
    (hsupp : ∀ i ∈ T, ∀ k ∉ T, M i k = 0) :
    ∀ q, ∀ i ∈ T, ∀ k ∉ T, (M ^ q) i k = 0 := by
  intro q
  induction q with
  | zero =>
      intro i hi k hk
      exact Matrix.one_apply_ne (fun h => hk (h.symm ▸ hi))
  | succ q ih =>
      intro i hi k hk
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ T
      · rw [hsupp j hj k hk, mul_zero]
      · rw [ih i hi j hj, zero_mul]

lemma row_sum_pow (hstoch : ∀ i ∈ T, ∑ k, M i k = 1)
    (hsupp : ∀ i ∈ T, ∀ k ∉ T, M i k = 0) :
    ∀ q, ∀ i ∈ T, ∑ k, (M ^ q) i k = 1 := by
  intro q
  induction q with
  | zero =>
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; exact Matrix.one_apply_ne (Ne.symm hb)
      · simp
  | succ q ih =>
      intro i hi
      have : ∑ k, (M ^ (q + 1)) i k
          = ∑ j, (M ^ q) i j * (∑ k, M j k) := by
        calc ∑ k, (M ^ (q + 1)) i k
            = ∑ k, ∑ j, (M ^ q) i j * M j k :=
              Finset.sum_congr rfl fun k _ => by rw [pow_succ, Matrix.mul_apply]
          _ = ∑ j, ∑ k, (M ^ q) i j * M j k := Finset.sum_comm
          _ = ∑ j, (M ^ q) i j * (∑ k, M j k) :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      rw [this]
      have h2 : ∑ j, (M ^ q) i j * (∑ k, M j k) = ∑ j, (M ^ q) i j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ T
        · rw [hstoch j hj, mul_one]
        · simp [pow_apply_eq_zero_of_not_mem hsupp q i hi j hj]
      rw [h2, ih i hi]

lemma row_sum_mem (hstoch : ∀ i ∈ T, ∑ k, M i k = 1)
    (hsupp : ∀ i ∈ T, ∀ k ∉ T, M i k = 0) (q : ℕ) {i : ι} (hi : i ∈ T) :
    ∑ k ∈ T, (M ^ q) i k = 1 := by
  have h := row_sum_pow hstoch hsupp q i hi
  rw [← h]
  apply Finset.sum_subset (Finset.subset_univ T)
  intro k _ hk
  exact pow_apply_eq_zero_of_not_mem hsupp q i hi k hk

end Aux

section Main

variable
  (hA_nonneg : ∀ i k, 0 ≤ A i k) (hB_nonneg : ∀ i k, 0 ≤ B i k)
  (hA_stoch : ∀ i ∈ T, ∑ k, A i k = 1) (hB_stoch : ∀ i ∈ T, ∑ k, B i k = 1)
  (hA_supp : ∀ i ∈ T, ∀ k ∉ T, A i k = 0) (hB_supp : ∀ i ∈ T, ∀ k ∉ T, B i k = 0)
  (hB_off : ∀ i ∉ T, ∀ k, B i k = 0)
  (heta : 0 ≤ eta)
  (hclose : ∀ i ∈ T, ∀ k ∈ T, |A i k - B i k| ≤ eta)
  -- Correction to the delegated wording: `s` must bound the *union* support
  -- of the two rows.  Each row separately having support ≤ s only gives
  -- 2*s*eta (and the stated bound is false in that form).
  (hunion : ∀ i ∈ T,
    (Finset.univ.filter (fun k => A i k ≠ 0 ∨ B i k ≠ 0)).card ≤ s)

include hA_supp hB_supp heta hclose hunion in
lemma row_diff_le {j : ι} (hj : j ∈ T) :
    ∑ k, |A j k - B j k| ≤ s * eta := by
  set F := Finset.univ.filter (fun k => A j k ≠ 0 ∨ B j k ≠ 0) with hF
  have hsum : ∑ k, |A j k - B j k| = ∑ k ∈ F, |A j k - B j k| := by
    symm
    apply Finset.sum_subset (Finset.subset_univ F)
    intro k _ hk
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk
    rw [not_not.mp hk.1, not_not.mp hk.2, sub_self, abs_zero]
  rw [hsum]
  calc ∑ k ∈ F, |A j k - B j k|
      ≤ ∑ _k ∈ F, eta := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : k ∈ T
        · exact hclose j hj k hk
        · rw [hA_supp j hj k hk, hB_supp j hj k hk, sub_self, abs_zero]
          exact heta
    _ = F.card * eta := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ s * eta := by
        apply mul_le_mul_of_nonneg_right _ heta
        exact_mod_cast hunion j hj

include hB_nonneg hB_stoch hB_off in
lemma row_abs_sum_B_le (j : ι) : ∑ k, |B j k| ≤ 1 := by
  by_cases hj : j ∈ T
  · have : ∑ k, |B j k| = ∑ k, B j k :=
      Finset.sum_congr rfl fun k _ => abs_of_nonneg (hB_nonneg j k)
    rw [this, hB_stoch j hj]
  · have : ∑ k, |B j k| = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [hB_off j hj k, abs_zero]
    rw [this]; norm_num

include hA_nonneg hB_nonneg hA_stoch hB_stoch hA_supp hB_supp hB_off heta hclose hunion in
/-- (1) Row L1 perturbation bound, exact form `q * s * eta`. -/
theorem row_l1_pow_le (q : ℕ) {i : ι} (hi : i ∈ T) :
    ∑ k, |(A ^ q) i k - (B ^ q) i k| ≤ q * s * eta := by
  induction q with
  | zero => simp [heta]
  | succ q ih =>
      -- pointwise decomposition
      have hdecomp : ∀ k, (A ^ (q + 1)) i k - (B ^ (q + 1)) i k
          = (∑ j, (A ^ q) i j * (A j k - B j k))
            + ∑ j, ((A ^ q) i j - (B ^ q) i j) * B j k := by
        intro k
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hbound : ∑ k, |(A ^ (q + 1)) i k - (B ^ (q + 1)) i k|
          ≤ (∑ k, |∑ j, (A ^ q) i j * (A j k - B j k)|)
            + ∑ k, |∑ j, ((A ^ q) i j - (B ^ q) i j) * B j k| := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro k _
        rw [hdecomp k]
        exact abs_add_le _ _
      have hfirst : ∑ k, |∑ j, (A ^ q) i j * (A j k - B j k)| ≤ s * eta := by
        calc ∑ k, |∑ j, (A ^ q) i j * (A j k - B j k)|
            ≤ ∑ k, ∑ j, |(A ^ q) i j| * |A j k - B j k| := by
              apply Finset.sum_le_sum
              intro k _
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              apply Finset.sum_le_sum
              intro j _
              rw [abs_mul]
          _ = ∑ j, |(A ^ q) i j| * (∑ k, |A j k - B j k|) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
          _ ≤ ∑ j, (A ^ q) i j * (s * eta) := by
              apply Finset.sum_le_sum
              intro j _
              by_cases hj : j ∈ T
              · rw [abs_of_nonneg (pow_nonneg hA_nonneg q i j)]
                exact mul_le_mul_of_nonneg_left
                  (row_diff_le hA_supp hB_supp heta hclose hunion hj)
                  (pow_nonneg hA_nonneg q i j)
              · rw [pow_apply_eq_zero_of_not_mem hA_supp q i hi j hj]
                simp [mul_nonneg (Nat.cast_nonneg s) heta]
          _ = s * eta := by
              rw [← Finset.sum_mul, row_sum_pow hA_stoch hA_supp q i hi, one_mul]
      have hsecond : ∑ k, |∑ j, ((A ^ q) i j - (B ^ q) i j) * B j k|
          ≤ ∑ j, |(A ^ q) i j - (B ^ q) i j| := by
        calc ∑ k, |∑ j, ((A ^ q) i j - (B ^ q) i j) * B j k|
            ≤ ∑ k, ∑ j, |(A ^ q) i j - (B ^ q) i j| * |B j k| := by
              apply Finset.sum_le_sum
              intro k _
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              apply Finset.sum_le_sum
              intro j _
              rw [abs_mul]
          _ = ∑ j, |(A ^ q) i j - (B ^ q) i j| * (∑ k, |B j k|) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
          _ ≤ ∑ j, |(A ^ q) i j - (B ^ q) i j| * 1 := by
              apply Finset.sum_le_sum
              intro j _
              exact mul_le_mul_of_nonneg_left
                (row_abs_sum_B_le hB_nonneg hB_stoch hB_off j) (abs_nonneg _)
          _ = ∑ j, |(A ^ q) i j - (B ^ q) i j| := by simp
      calc ∑ k, |(A ^ (q + 1)) i k - (B ^ (q + 1)) i k|
          ≤ s * eta + q * s * eta :=
            le_trans hbound (add_le_add hfirst (le_trans hsecond ih))
        _ = (q + 1 : ℕ) * s * eta := by push_cast; ring

lemma overlap_eq (M : Matrix ι ι ℝ)
    (hM_stoch : ∀ i ∈ T, ∑ k, M i k = 1)
    (hM_supp : ∀ i ∈ T, ∀ k ∉ T, M i k = 0)
    (q : ℕ) {i j : ι} (hi : i ∈ T) (hj : j ∈ T) :
    overlap (T := T) M q i j
      = 1 - (1 / 2) * ∑ k ∈ T, |(M ^ q) i k - (M ^ q) j k| := by
  have hmin : ∀ a b : ℝ, min a b = (a + b - |a - b|) / 2 := by
    intro a b
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  unfold overlap
  rw [Finset.sum_congr rfl (fun k _ => hmin _ _)]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    row_sum_mem hM_stoch hM_supp q hi, row_sum_mem hM_stoch hM_supp q hj]
  ring

include hA_nonneg hB_nonneg hA_stoch hB_stoch hA_supp hB_supp hB_off heta hclose hunion in
/-- (2) Dobrushin coefficient perturbation. -/
theorem delta_le (q : ℕ) (hT : T.Nonempty) :
    delta (T := T) A q hT ≤ delta (T := T) B q hT + q * s * eta := by
  set E : ℝ := q * s * eta with hE
  have hE_nonneg : 0 ≤ E := mul_nonneg (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg s)) heta
  -- per-pair overlap lower bound
  have hpair : ∀ i ∈ T, ∀ j ∈ T,
      overlap (T := T) B q i j - E ≤ overlap (T := T) A q i j := by
    intro i hi j hj
    rw [overlap_eq A hA_stoch hA_supp q hi hj,
      overlap_eq B hB_stoch hB_supp q hi hj]
    have hdist : ∑ k ∈ T, |(A ^ q) i k - (A ^ q) j k|
        ≤ ∑ k ∈ T, |(B ^ q) i k - (B ^ q) j k| + 2 * E := by
      have htri : ∀ k, |(A ^ q) i k - (A ^ q) j k|
          ≤ |(A ^ q) i k - (B ^ q) i k| + |(B ^ q) i k - (B ^ q) j k|
            + |(B ^ q) j k - (A ^ q) j k| := by
        intro k
        calc |(A ^ q) i k - (A ^ q) j k|
            = |((A ^ q) i k - (B ^ q) i k) + ((B ^ q) i k - (B ^ q) j k)
                + ((B ^ q) j k - (A ^ q) j k)| := by ring_nf
          _ ≤ |(A ^ q) i k - (B ^ q) i k| + |(B ^ q) i k - (B ^ q) j k|
                + |(B ^ q) j k - (A ^ q) j k| := by
              refine le_trans (abs_add_le _ _) ?_
              gcongr
              exact abs_add_le _ _
      calc ∑ k ∈ T, |(A ^ q) i k - (A ^ q) j k|
          ≤ ∑ k ∈ T, (|(A ^ q) i k - (B ^ q) i k| + |(B ^ q) i k - (B ^ q) j k|
              + |(B ^ q) j k - (A ^ q) j k|) :=
            Finset.sum_le_sum fun k _ => htri k
        _ = (∑ k ∈ T, |(A ^ q) i k - (B ^ q) i k|)
            + (∑ k ∈ T, |(B ^ q) i k - (B ^ q) j k|)
            + ∑ k ∈ T, |(B ^ q) j k - (A ^ q) j k| := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ E + (∑ k ∈ T, |(B ^ q) i k - (B ^ q) j k|) + E := by
            gcongr
            · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ T) (fun k _ _ => abs_nonneg _)) ?_
              exact row_l1_pow_le hA_nonneg hB_nonneg hA_stoch hB_stoch
                hA_supp hB_supp hB_off heta hclose hunion q hi
            · have hswap : ∑ k ∈ T, |(B ^ q) j k - (A ^ q) j k|
                  = ∑ k ∈ T, |(A ^ q) j k - (B ^ q) j k| :=
                Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
              rw [hswap]
              refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ T) (fun k _ _ => abs_nonneg _)) ?_
              exact row_l1_pow_le hA_nonneg hB_nonneg hA_stoch hB_stoch
                hA_supp hB_supp hB_off heta hclose hunion q hj
        _ = ∑ k ∈ T, |(B ^ q) i k - (B ^ q) j k| + 2 * E := by ring
    linarith
  -- infimum comparison
  have hinf : T.inf' hT (fun i => T.inf' hT (fun j => overlap (T := T) B q i j)) - E
      ≤ T.inf' hT (fun i => T.inf' hT (fun j => overlap (T := T) A q i j)) := by
    apply le_inf'
    intro i hi
    have h1 : T.inf' hT (fun i => T.inf' hT (fun j => overlap (T := T) B q i j))
        ≤ T.inf' hT (fun j => overlap (T := T) B q i j) :=
      Finset.inf'_le _ hi
    have h2 : T.inf' hT (fun j => overlap (T := T) B q i j) - E
        ≤ T.inf' hT (fun j => overlap (T := T) A q i j) := by
      apply le_inf'
      intro j hj
      have := Finset.inf'_le (fun j => overlap (T := T) B q i j) hj
      have := hpair i hi j hj
      linarith [Finset.inf'_le (fun j => overlap (T := T) B q i j) hj]
    linarith
  unfold delta
  linarith

include hA_nonneg hB_nonneg hA_stoch hB_stoch hA_supp hB_supp hB_off heta hclose hunion in
/-- (3) Numerical corollary, hypotheses as stated (descriptive values). -/
theorem delta_20_le (hT : T.Nonempty)
    (hs : s = 34) (heta' : eta ≤ 17 / 1000000)
    (hdelta : delta (T := T) B 20 hT ≤ 288366 / 1000000) :
    delta (T := T) A 20 hT ≤ 3 / 10 := by
  have h := delta_le hA_nonneg hB_nonneg hA_stoch hB_stoch hA_supp hB_supp
    hB_off heta hclose hunion 20 hT
  rw [hs] at h
  have hprod : (20 : ℝ) * 34 * eta ≤ 20 * 34 * (17 / 1000000) := by
    apply mul_le_mul_of_nonneg_left heta'
    norm_num
  norm_num at h ⊢
  linarith

end Main

end DeltaQPerturbation
