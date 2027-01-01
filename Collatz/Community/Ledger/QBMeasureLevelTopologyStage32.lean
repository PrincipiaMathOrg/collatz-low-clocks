import Collatz.Community.Ledger.QBMeasureLevelExistenceStage31

/- [lean-e] Q(B) stage 32: topology and oscillation of the
explicit 6-piece qbM on [1, 3/2].  From stage 25 continuity,
the level, sublevel and superlevel sets inside [1, 3/2] are
closed, hence compact.  From the exact extremes
245/1296 <= qbM <= 7229/34992, the oscillation satisfies
|qbM θ - qbM φ| <= 307/17496, sharp at θ = 32/27, φ = 256/243.
M wrappers keep the M = qbM identification as an explicit
hypothesis; it is NOT established here.  Window enumeration
and Collatz dynamics are NOT established.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem isClosed_inter_preimage_qbM {t : Set ℝ} (ht : IsClosed t) :
    IsClosed (Set.Icc (1 : ℝ) (3 / 2) ∩ qbM ⁻¹' t) := by
  have hcont : Continuous ((Set.Icc (1 : ℝ) (3 / 2)).domRestrict qbM) :=
    continuousOn_iff_continuous_domRestrict.mp qbM_continuousOn
  have hclosed : IsClosed ((Set.Icc (1 : ℝ) (3 / 2)).domRestrict qbM ⁻¹' t) :=
    ht.preimage hcont
  have himg := isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap _ hclosed
  convert himg using 1
  ext θ
  constructor
  · rintro ⟨hθ, h⟩
    exact ⟨⟨θ, hθ⟩, h, rfl⟩
  · rintro ⟨⟨θ, hθ⟩, h, rfl⟩
    exact ⟨hθ, h⟩

theorem qbM_level_isClosed (y : ℝ) :
    IsClosed {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} := by
  have h : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} =
      Set.Icc (1 : ℝ) (3 / 2) ∩ qbM ⁻¹' {y} := by
    ext θ
    simp
  rw [h]
  exact isClosed_inter_preimage_qbM isClosed_singleton

theorem qbM_sublevel_isClosed (y : ℝ) :
    IsClosed {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ y} := by
  have h : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ y} =
      Set.Icc (1 : ℝ) (3 / 2) ∩ qbM ⁻¹' Set.Iic y := by
    ext θ
    simp
  rw [h]
  exact isClosed_inter_preimage_qbM isClosed_Iic

theorem qbM_superlevel_isClosed (y : ℝ) :
    IsClosed {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ} := by
  have h : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ} =
      Set.Icc (1 : ℝ) (3 / 2) ∩ qbM ⁻¹' Set.Ici y := by
    ext θ
    simp
  rw [h]
  exact isClosed_inter_preimage_qbM isClosed_Ici

theorem qbM_level_isCompact (y : ℝ) :
    IsCompact {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} :=
  isCompact_Icc.of_isClosed_subset (qbM_level_isClosed y)
    (Set.sep_subset _ _)

theorem qbM_sublevel_isCompact (y : ℝ) :
    IsCompact {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ y} :=
  isCompact_Icc.of_isClosed_subset (qbM_sublevel_isClosed y)
    (Set.sep_subset _ _)

theorem qbM_superlevel_isCompact (y : ℝ) :
    IsCompact {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | y ≤ qbM θ} :=
  isCompact_Icc.of_isClosed_subset (qbM_superlevel_isClosed y)
    (Set.sep_subset _ _)

theorem qbM_oscillation_le {θ φ : ℝ}
    (hθ1 : (1 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 2)
    (hφ1 : (1 : ℝ) ≤ φ) (hφ2 : φ ≤ 3 / 2) :
    |qbM θ - qbM φ| ≤ 307 / 17496 := by
  have hθ := qbM_mem hθ1 hθ2
  have hφ := qbM_mem hφ1 hφ2
  rw [abs_le]
  constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]

theorem qbM_oscillation_sharp :
    |qbM (32 / 27 : ℝ) - qbM (256 / 243)| = 307 / 17496 := by
  rw [qbM_at_max_join, qbM_at_min_join]
  norm_num

theorem M_level_isClosed_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    IsClosed {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y} := by
  rw [M_level_set_eq_qbM_of_eq_qbM hM y]
  exact qbM_level_isClosed y

theorem M_oscillation_le_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ φ : ℝ} (hθ1 : (1 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 2)
    (hφ1 : (1 : ℝ) ≤ φ) (hφ2 : φ ≤ 3 / 2) :
    |M θ - M φ| ≤ 307 / 17496 := by
  rw [hM θ hθ1 hθ2, hM φ hφ1 hφ2]
  exact qbM_oscillation_le hθ1 hθ2 hφ1 hφ2

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_level_isClosed
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_isClosed
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_isClosed
#print axioms CollatzConjecture.QBMeasure.qbM_level_isCompact
#print axioms CollatzConjecture.QBMeasure.qbM_sublevel_isCompact
#print axioms CollatzConjecture.QBMeasure.qbM_superlevel_isCompact
#print axioms CollatzConjecture.QBMeasure.qbM_oscillation_le
#print axioms CollatzConjecture.QBMeasure.qbM_oscillation_sharp
#print axioms CollatzConjecture.QBMeasure.M_level_isClosed_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_oscillation_le_of_eq_qbM
