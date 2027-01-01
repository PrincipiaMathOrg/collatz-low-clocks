import Mathlib

/-!
# Convex-mixture branch implications (6225 classifier, abstract)

Rows `i ∈ s` (a nonempty finset), weights `lam i ∈ [0,1]`, branch values
`v0 i`, `v1 i`, and the mixed value `vfull i = lam i * v0 i + (1 - lam i) * v1 i`.
(1) `max_i |vfull i| ≤ max (max_i |v0 i|) (max_i |v1 i|)`.
(2) If `v0 i` and `v1 i` have the same weak sign, `min (|v0 i|) (|v1 i|) ≤ |vfull i|`.
No claim that a falsifier on one branch forces a chunk verdict (cancellation
counterexample in n-74a91fd6a6).
-/

namespace BranchConvexMix

/-- Pointwise: a convex mixture is bounded by the larger absolute branch value. -/
theorem abs_mix_le_max {lam a b : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    |lam * a + (1 - lam) * b| ≤ max |a| |b| := by
  have hl : 0 ≤ 1 - lam := by linarith
  calc |lam * a + (1 - lam) * b| ≤ |lam * a| + |(1 - lam) * b| := abs_add_le _ _
    _ = lam * |a| + (1 - lam) * |b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hl]
    _ ≤ lam * max |a| |b| + (1 - lam) * max |a| |b| := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max |a| |b| := by ring

/-- (1) Sup-norm of the mixture is at most the larger branch sup-norm. -/
theorem sup_abs_mix_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (lam v0 v1 : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ lam i) (h1 : ∀ i ∈ s, lam i ≤ 1) :
    s.sup' hs (fun i => |lam i * v0 i + (1 - lam i) * v1 i|)
      ≤ max (s.sup' hs (fun i => |v0 i|)) (s.sup' hs (fun i => |v1 i|)) := by
  apply Finset.sup'_le
  intro i hi
  refine (abs_mix_le_max (h0 i hi) (h1 i hi)).trans ?_
  exact max_le_max (Finset.le_sup' (fun i => |v0 i|) hi) (Finset.le_sup' (fun i => |v1 i|) hi)

/-- (2) Same weak sign: the mixture is at least the smaller absolute branch value. -/
theorem min_le_abs_mix {lam a b : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hsign : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) :
    min |a| |b| ≤ |lam * a + (1 - lam) * b| := by
  have hl : 0 ≤ 1 - lam := by linarith
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_nonneg ha, abs_of_nonneg hb,
      abs_of_nonneg (by positivity : 0 ≤ lam * a + (1 - lam) * b)]
    calc min a b = lam * min a b + (1 - lam) * min a b := by ring
      _ ≤ lam * a + (1 - lam) * b := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
  · have hmix : lam * a + (1 - lam) * b ≤ 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 ha, mul_nonpos_of_nonneg_of_nonpos hl hb]
    rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos hmix]
    calc min (-a) (-b) = lam * min (-a) (-b) + (1 - lam) * min (-a) (-b) := by ring
      _ ≤ lam * (-a) + (1 - lam) * (-b) := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
      _ = -(lam * a + (1 - lam) * b) := by ring

/-- (2), row form: a same-sign row of the mixture keeps magnitude at least the
smaller branch magnitude. -/
theorem row_min_le_abs_mix {ι : Type*} (lam v0 v1 : ι → ℝ) (i : ι)
    (h0 : 0 ≤ lam i) (h1 : lam i ≤ 1)
    (hsign : (0 ≤ v0 i ∧ 0 ≤ v1 i) ∨ (v0 i ≤ 0 ∧ v1 i ≤ 0)) :
    min |v0 i| |v1 i| ≤ |lam i * v0 i + (1 - lam i) * v1 i| :=
  min_le_abs_mix h0 h1 hsign

end BranchConvexMix
