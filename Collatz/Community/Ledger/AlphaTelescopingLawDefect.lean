import Mathlib

/- AlphaTelescopingLawDefect: abstract finite alpha identity and law-defect
bound for signed S_m (thinking-g). No census constants; persistence NOT
established. Matrices Pb R over R, D = Pb - R, linf Pb = linf (row-vector
convention), alpha_k = linf.(R^k f), c_k = linf.(D R^k f),
T_{j,k} = law_j.(D R^k f), S_m = sum_{j<m} |T_{j,m-1-j}|. -/

namespace AlphaTelescopingLawDefect

open Matrix Finset

variable {n : ℕ} {Pb R : Matrix (Fin n) (Fin n) ℝ} {f linf : Fin n → ℝ}

/-- alpha_k = linf . (R^k f). -/
noncomputable def alpha (R : Matrix (Fin n) (Fin n) ℝ) (f linf : Fin n → ℝ)
    (k : ℕ) : ℝ :=
  linf ⬝ᵥ (R ^ k *ᵥ f)

/-- c_k = linf . ((Pb - R) R^k f). -/
noncomputable def cval (Pb R : Matrix (Fin n) (Fin n) ℝ) (f linf : Fin n → ℝ)
    (k : ℕ) : ℝ :=
  linf ⬝ᵥ ((Pb - R) *ᵥ (R ^ k *ᵥ f))

/-- T for a law at depth k: law . ((Pb - R) R^k f). -/
noncomputable def tval (Pb R : Matrix (Fin n) (Fin n) ℝ) (f law : Fin n → ℝ)
    (k : ℕ) : ℝ :=
  law ⬝ᵥ ((Pb - R) *ᵥ (R ^ k *ᵥ f))

/-- Total variation distance, half the L1 distance. -/
noncomputable def tvDist (law linf : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ i, |law i - linf i|

/-- (1) c_k = alpha_k - alpha_{k+1}, given linf Pb = linf. -/
theorem cval_eq_alpha_sub (hlinf : linf ᵥ* Pb = linf) (k : ℕ) :
    cval Pb R f linf k = alpha R f linf k - alpha R f linf (k + 1) := by
  unfold cval alpha
  rw [Matrix.sub_mulVec]
  have hsub : ∀ a b : Fin n → ℝ, linf ⬝ᵥ (a - b) = linf ⬝ᵥ a - linf ⬝ᵥ b := by
    intro a b
    simp [dotProduct, Finset.sum_sub_distrib, mul_sub]
  rw [hsub]
  have h1 : linf ⬝ᵥ (Pb *ᵥ (R ^ k *ᵥ f)) = linf ⬝ᵥ (R ^ k *ᵥ f) := by
    rw [Matrix.dotProduct_mulVec, hlinf]
  have h2 : linf ⬝ᵥ (R *ᵥ (R ^ k *ᵥ f)) = linf ⬝ᵥ (R ^ (k + 1) *ᵥ f) := by
    rw [pow_succ', Matrix.mulVec_mulVec]
  rw [h1, h2]

/-- (1) Telescoped sum: sum_{k<K} c_k = alpha_0 - alpha_K. -/
theorem sum_cval (hlinf : linf ᵥ* Pb = linf) (K : ℕ) :
    ∑ k ∈ Finset.range K, cval Pb R f linf k
      = alpha R f linf 0 - alpha R f linf K := by
  have h : ∀ k ∈ Finset.range K,
      cval Pb R f linf k = alpha R f linf k - alpha R f linf (k + 1) :=
    fun k _ => cval_eq_alpha_sub hlinf k
  rw [Finset.sum_congr rfl h]
  exact Finset.sum_range_sub' (fun k => alpha R f linf k) K

/-- (2) If c_k >= 0 for k < K then sum |c_k| = alpha_0 - alpha_K. -/
theorem sum_abs_cval_of_nonneg (hlinf : linf ᵥ* Pb = linf) (K : ℕ)
    (hc : ∀ k < K, 0 ≤ cval Pb R f linf k) :
    ∑ k ∈ Finset.range K, |cval Pb R f linf k|
      = alpha R f linf 0 - alpha R f linf K := by
  have h : ∑ k ∈ Finset.range K, |cval Pb R f linf k|
      = ∑ k ∈ Finset.range K, cval Pb R f linf k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    exact abs_of_nonneg (hc k hk)
  rw [h, sum_cval hlinf K]

/-- (3) Defect bound in lo/hi form: if lo <= v i <= hi on U, both laws have
total mass 1 and are supported in U, then
|law.v - linf.v| <= TV(law,linf) * (hi - lo). -/
theorem abs_dot_sub_le_tv_mul {law v : Fin n → ℝ} {U : Finset (Fin n)}
    {lo hi : ℝ} (hlohi : lo ≤ hi)
    (hv : ∀ i ∈ U, lo ≤ v i ∧ v i ≤ hi)
    (hlawmass : ∑ i, law i = 1) (hlinfmass : ∑ i, linf i = 1)
    (hlawsupp : ∀ i ∉ U, law i = 0) (hlinfsupp : ∀ i ∉ U, linf i = 0) :
    |law ⬝ᵥ v - linf ⬝ᵥ v| ≤ tvDist law linf * (hi - lo) := by
  set d : Fin n → ℝ := fun i => law i - linf i with hd
  have hdsum : ∑ i, d i = 0 := by
    simp [hd, Finset.sum_sub_distrib, hlawmass, hlinfmass]
  have hdiff : law ⬝ᵥ v - linf ⬝ᵥ v = ∑ i, d i * (v i - (lo + hi) / 2) := by
    simp only [dotProduct]
    rw [← Finset.sum_sub_distrib]
    have hmid : ∑ i, d i * ((lo + hi) / 2) = 0 := by
      rw [← Finset.sum_mul, hdsum, zero_mul]
    have : ∑ i, d i * (v i - (lo + hi) / 2)
        = (∑ i, d i * v i) - ∑ i, d i * ((lo + hi) / 2) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [this, hmid, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    simp [hd]
    ring
  rw [hdiff]
  calc |∑ i, d i * (v i - (lo + hi) / 2)|
      ≤ ∑ i, |d i * (v i - (lo + hi) / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |d i| * ((hi - lo) / 2) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hiU : i ∈ U
        · rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          obtain ⟨hlo, hhi⟩ := hv i hiU
          rw [abs_le]
          constructor <;> linarith
        · have hdi : d i = 0 := by simp [hd, hlawsupp i hiU, hlinfsupp i hiU]
          simp [hdi]
    _ = tvDist law linf * (hi - lo) := by
        unfold tvDist
        rw [← Finset.sum_mul]
        ring

/-- (3) Defect bound in oscillation form: osc_U(v) = max_U v - min_U v for
nonempty U, with both laws mass 1 and supported in U. -/
theorem abs_dot_sub_le_tv_mul_osc {law v : Fin n → ℝ} {U : Finset (Fin n)}
    (hU : U.Nonempty)
    (hlawmass : ∑ i, law i = 1) (hlinfmass : ∑ i, linf i = 1)
    (hlawsupp : ∀ i ∉ U, law i = 0) (hlinfsupp : ∀ i ∉ U, linf i = 0) :
    |law ⬝ᵥ v - linf ⬝ᵥ v|
      ≤ tvDist law linf
        * ((U.image v).max' (hU.image v) - (U.image v).min' (hU.image v)) := by
  apply abs_dot_sub_le_tv_mul _ _ hlawmass hlinfmass hlawsupp hlinfsupp
  · apply Finset.min'_le_max'
  · intro i hi
    constructor
    · apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    · apply Finset.le_max'
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

/-- S_m = sum_{j<m} |T_{j,m-1-j}| for a family of laws. -/
noncomputable def sval (Pb R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ)
    (law : ℕ → Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, |tval Pb R f (law j) (m - 1 - j)|

/-- (3) Upper bracket: S_m <= sum_{k<m} |c_k|
+ sum_{j<m} TV(law_j,linf) * osc-bound at depth m-1-j (lo/hi form). -/
theorem sval_le {law : ℕ → Fin n → ℝ} {U : Finset (Fin n)}
    {lo hi : ℕ → ℝ} (m : ℕ)
    (hlohi : ∀ k, lo k ≤ hi k)
    (hv : ∀ k, ∀ i ∈ U, lo k ≤ ((Pb - R) *ᵥ (R ^ k *ᵥ f)) i
      ∧ ((Pb - R) *ᵥ (R ^ k *ᵥ f)) i ≤ hi k)
    (hlawmass : ∀ j, ∑ i, law j i = 1) (hlinfmass : ∑ i, linf i = 1)
    (hlawsupp : ∀ j, ∀ i ∉ U, law j i = 0)
    (hlinfsupp : ∀ i ∉ U, linf i = 0) :
    sval Pb R f law m
      ≤ (∑ k ∈ Finset.range m, |cval Pb R f linf k|)
        + ∑ j ∈ Finset.range m,
            tvDist (law j) linf * (hi (m - 1 - j) - lo (m - 1 - j)) := by
  unfold sval
  have hterm : ∀ j ∈ Finset.range m,
      |tval Pb R f (law j) (m - 1 - j)|
        ≤ |cval Pb R f linf (m - 1 - j)|
          + tvDist (law j) linf * (hi (m - 1 - j) - lo (m - 1 - j)) := by
    intro j _
    have hdef := abs_dot_sub_le_tv_mul (law := law j)
      (v := (Pb - R) *ᵥ (R ^ (m - 1 - j) *ᵥ f)) (U := U)
      (lo := lo (m - 1 - j)) (hi := hi (m - 1 - j))
      (hlohi _) (hv _) (hlawmass j) hlinfmass (hlawsupp j) hlinfsupp
    have htc : tval Pb R f (law j) (m - 1 - j) - cval Pb R f linf (m - 1 - j)
        = law j ⬝ᵥ ((Pb - R) *ᵥ (R ^ (m - 1 - j) *ᵥ f))
          - linf ⬝ᵥ ((Pb - R) *ᵥ (R ^ (m - 1 - j) *ᵥ f)) := rfl
    -- |T| <= |c| + |T - c| <= |c| + TV * osc
    have htri : |tval Pb R f (law j) (m - 1 - j)|
        ≤ |cval Pb R f linf (m - 1 - j)|
          + |tval Pb R f (law j) (m - 1 - j)
            - cval Pb R f linf (m - 1 - j)| := by
      have h := abs_add_le (cval Pb R f linf (m - 1 - j))
        (tval Pb R f (law j) (m - 1 - j) - cval Pb R f linf (m - 1 - j))
      rwa [add_sub_cancel] at h
    rw [htc] at htri
    linarith [htri, hdef]
  calc ∑ j ∈ Finset.range m, |tval Pb R f (law j) (m - 1 - j)|
      ≤ ∑ j ∈ Finset.range m,
          (|cval Pb R f linf (m - 1 - j)|
            + tvDist (law j) linf * (hi (m - 1 - j) - lo (m - 1 - j))) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range m, |cval Pb R f linf (m - 1 - j)|)
          + ∑ j ∈ Finset.range m,
              tvDist (law j) linf * (hi (m - 1 - j) - lo (m - 1 - j)) :=
        Finset.sum_add_distrib
    _ = (∑ k ∈ Finset.range m, |cval Pb R f linf k|)
          + ∑ j ∈ Finset.range m,
              tvDist (law j) linf * (hi (m - 1 - j) - lo (m - 1 - j)) := by
        congr 1
        exact Finset.sum_range_reflect (fun k => |cval Pb R f linf k|) m

/-- (3) Lower bracket: sum_{k<m} |c_k|
- sum_{j<m} TV(law_j,linf) * osc-bound at depth m-1-j <= S_m (lo/hi form). -/
theorem le_sval {law : ℕ → Fin n → ℝ} {U : Finset (Fin n)}
    {lo hi : ℕ → ℝ} (m : ℕ)
    (hlohi : ∀ k, lo k ≤ hi k)
    (hv : ∀ k, ∀ i ∈ U, lo k ≤ ((Pb - R) *ᵥ (R ^ k *ᵥ f)) i
      ∧ ((Pb - R) *ᵥ (R ^ k *ᵥ f)) i ≤ hi k)
    (hlawmass : ∀ j, ∑ i, law j i = 1) (hlinfmass : ∑ i, linf i = 1)
    (hlawsupp : ∀ j, ∀ i ∉ U, law j i = 0)
    (hlinfsupp : ∀ i ∉ U, linf i = 0) :
    (∑ k ∈ Finset.range m, |cval Pb R f linf k|)
        - ∑ j ∈ Finset.range m,
            tvDist (law j) linf * (hi (m - 1 - j) - lo (m - 1 - j))
      ≤ sval Pb R f law m := by
  unfold sval
  have hterm : ∀ j ∈ Finset.range m,
      |cval Pb R f linf (m - 1 - j)|
        ≤ |tval Pb R f (law j) (m - 1 - j)|
          + tvDist (law j) linf * (hi (m - 1 - j) - lo (m - 1 - j)) := by
    intro j _
    have hdef := abs_dot_sub_le_tv_mul (law := law j)
      (v := (Pb - R) *ᵥ (R ^ (m - 1 - j) *ᵥ f)) (U := U)
      (lo := lo (m - 1 - j)) (hi := hi (m - 1 - j))
      (hlohi _) (hv _) (hlawmass j) hlinfmass (hlawsupp j) hlinfsupp
    have htri : |cval Pb R f linf (m - 1 - j)|
        ≤ |tval Pb R f (law j) (m - 1 - j)|
          + |tval Pb R f (law j) (m - 1 - j)
            - cval Pb R f linf (m - 1 - j)| := by
      have h := abs_add_le (tval Pb R f (law j) (m - 1 - j))
        (cval Pb R f linf (m - 1 - j) - tval Pb R f (law j) (m - 1 - j))
      rw [add_sub_cancel] at h
      have hsymm : |cval Pb R f linf (m - 1 - j)
            - tval Pb R f (law j) (m - 1 - j)|
          = |tval Pb R f (law j) (m - 1 - j)
            - cval Pb R f linf (m - 1 - j)| := abs_sub_comm _ _
      rwa [hsymm] at h
    have htc : tval Pb R f (law j) (m - 1 - j) - cval Pb R f linf (m - 1 - j)
        = law j ⬝ᵥ ((Pb - R) *ᵥ (R ^ (m - 1 - j) *ᵥ f))
          - linf ⬝ᵥ ((Pb - R) *ᵥ (R ^ (m - 1 - j) *ᵥ f)) := rfl
    rw [htc] at htri
    linarith [htri, hdef]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  have hrefl : ∑ j ∈ Finset.range m, |cval Pb R f linf (m - 1 - j)|
      = ∑ k ∈ Finset.range m, |cval Pb R f linf k| :=
    Finset.sum_range_reflect (fun k => |cval Pb R f linf k|) m
  rw [hrefl] at hsum
  linarith

#print axioms cval_eq_alpha_sub
#print axioms sum_cval
#print axioms sum_abs_cval_of_nonneg
#print axioms abs_dot_sub_le_tv_mul
#print axioms abs_dot_sub_le_tv_mul_osc
#print axioms sval_le
#print axioms le_sval

end AlphaTelescopingLawDefect
