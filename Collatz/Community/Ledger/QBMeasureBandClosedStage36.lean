import Collatz.Community.Ledger.QBMeasureBandStage35

/- [lean-e] Q(B) stage 36: topology of the two-sided level band
{a <= qbM <= b} inside [1, 3/2] for the explicit 6-piece qbM.
The band is the intersection of the stage-32 superlevel and
sublevel sets, hence closed and compact; the strict band is
contained in it; the relative complement inside [1, 3/2] is
exactly {qbM < a or b < qbM}.  M wrappers keep the M = qbM
identification as an explicit hypothesis; it is NOT established
here.  Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_band_eq_inter (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ} ∩
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

theorem qbM_band_isClosed (a b : ℝ) :
    IsClosed {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
  rw [qbM_band_eq_inter]
  exact (qbM_superlevel_isClosed a).inter (qbM_sublevel_isClosed b)

theorem qbM_band_isCompact (a b : ℝ) :
    IsCompact {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} :=
  isCompact_Icc.of_isClosed_subset (qbM_band_isClosed a b)
    (Set.sep_subset _ _)

theorem qbM_strict_band_subset_band (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} ⊆
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
  rintro θ ⟨hθ, h1, h2⟩
  exact ⟨hθ, h1.le, h2.le⟩

theorem qbM_band_compl_inter_Icc (a b : ℝ) :
    Set.Icc (1 : ℝ) (3 / 2) \
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < a ∨ b < qbM θ} := by
  ext θ
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and_or, not_le]
  tauto

theorem qbM_band_union_compl (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ < a ∨ b < qbM θ} =
      Set.Icc (1 : ℝ) (3 / 2) := by
  ext θ
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨hθ, -, -⟩ | ⟨hθ, -⟩) <;> exact hθ
  · intro hθ
    by_cases h1 : a ≤ qbM θ
    · by_cases h2 : qbM θ ≤ b
      · exact Or.inl ⟨hθ, h1, h2⟩
      · exact Or.inr ⟨hθ, Or.inr (lt_of_not_ge h2)⟩
    · exact Or.inr ⟨hθ, Or.inl (lt_of_not_ge h1)⟩

theorem M_band_eq_qbM_band_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (a b : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} := by
  ext θ
  simp only [Set.mem_Icc, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hθ, h1, h2⟩
    rw [hM θ hθ.1 hθ.2] at h1 h2
    exact ⟨hθ, h1, h2⟩
  · rintro ⟨hθ, h1, h2⟩
    rw [← hM θ hθ.1 hθ.2] at h1 h2
    exact ⟨hθ, h1, h2⟩

theorem M_band_isClosed_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (a b : ℝ) :
    IsClosed {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b]
  exact qbM_band_isClosed a b

theorem M_band_isCompact_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (a b : ℝ) :
    IsCompact {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} := by
  rw [M_band_eq_qbM_band_of_eq_qbM hM a b]
  exact qbM_band_isCompact a b

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_band_eq_inter
#print axioms CollatzConjecture.QBMeasure.qbM_band_isClosed
#print axioms CollatzConjecture.QBMeasure.qbM_band_isCompact
#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_subset_band
#print axioms CollatzConjecture.QBMeasure.qbM_band_compl_inter_Icc
#print axioms CollatzConjecture.QBMeasure.qbM_band_union_compl
#print axioms CollatzConjecture.QBMeasure.M_band_eq_qbM_band_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_isClosed_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_band_isCompact_of_eq_qbM
