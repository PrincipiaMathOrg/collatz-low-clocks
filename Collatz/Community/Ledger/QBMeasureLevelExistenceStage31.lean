import Collatz.Community.Ledger.QBMeasureLevelIffStage30

/- [lean-e] Q(B) stage 31: threshold characterisations of the
level-set cardinalities of the explicit 6-piece qbM on [1, 3/2],
assembling the stage 30 exact iff values: the level set is
nonempty (ncard > 0) iff the level lies in
[245/1296, 7229/34992]; ncard <= 1 iff the level is outside the
open interval (245/1296, 7229/34992); 2 <= ncard iff the level
lies in that open interval; ncard < 3 iff the level is not the
endpoint value 30307/157464; and there is a unique preimage in
[1, 3/2] iff the level is the minimum 245/1296 or the maximum
7229/34992.  M wrappers keep the M = qbM identification as an
explicit hypothesis; it is NOT established here.  Window
enumeration and Collatz dynamics are NOT established.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_level_ncard_pos_iff (y : ℝ) :
    0 < {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard ↔
      y ∈ Set.Icc (245 / 1296 : ℝ) (7229 / 34992) := by
  constructor
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
    · omega
    · exact ⟨le_of_eq h'.symm, by rw [h']; norm_num⟩
    · exact ⟨le_of_lt h'.1, by linarith [h'.2]⟩
    · exact ⟨by rw [h']; norm_num, by rw [h']; norm_num⟩
    · exact ⟨by linarith [h'.1], le_of_lt h'.2⟩
    · exact ⟨by rw [h']; norm_num, le_of_eq h'⟩
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
    · exact absurd h h'
    all_goals omega

theorem qbM_level_nonempty_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.Nonempty ↔
      y ∈ Set.Icc (245 / 1296 : ℝ) (7229 / 34992) := by
  constructor
  · rintro ⟨θ, hθ⟩
    have hmem : y ∈ qbM '' Set.Icc (1 : ℝ) (3 / 2) :=
      ⟨θ, hθ.1, hθ.2⟩
    rw [qbM_image_Icc] at hmem
    exact hmem
  · intro h
    obtain ⟨θ, hθ, hθy⟩ := qbM_exists_eq_of_mem h
    exact ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hθy⟩

theorem qbM_level_ncard_le_one_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard ≤ 1 ↔
      y ∉ Set.Ioo (245 / 1296 : ℝ) (7229 / 34992) := by
  constructor
  · intro h hmem
    rcases qbM_level_ncard_classify y with
      ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨h', -⟩
    · exact h' ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
    · linarith [hmem.1]
    · omega
    · omega
    · omega
    · linarith [hmem.2]
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩
    · omega
    · omega
    · exact absurd ⟨h'.1, by linarith [h'.2]⟩ h
    · exact absurd ⟨by rw [h']; norm_num, by rw [h']; norm_num⟩ h
    · exact absurd ⟨by linarith [h'.1], h'.2⟩ h
    · omega

theorem qbM_level_two_le_ncard_iff (y : ℝ) :
    2 ≤ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard ↔
      y ∈ Set.Ioo (245 / 1296 : ℝ) (7229 / 34992) := by
  constructor
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩
    · omega
    · omega
    · exact ⟨h'.1, by linarith [h'.2]⟩
    · exact ⟨by rw [h']; norm_num, by rw [h']; norm_num⟩
    · exact ⟨by linarith [h'.1], h'.2⟩
    · omega
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨h', -⟩
    · exact absurd ⟨le_of_lt h.1, le_of_lt h.2⟩ h'
    · linarith [h.1]
    · omega
    · omega
    · omega
    · linarith [h.2]

theorem qbM_level_ncard_lt_three_iff (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard < 3 ↔
      y ≠ 30307 / 157464 := by
  constructor
  · intro h hy
    rw [hy] at h
    rw [qbM_level_endpoint_ncard] at h
    omega
  · intro h
    rcases qbM_level_ncard_classify y with
      ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
    · omega
    · omega
    · omega
    · exact absurd h' h
    · omega
    · omega

theorem qbM_existsUnique_iff (y : ℝ) :
    (∃! θ : ℝ, θ ∈ Set.Icc (1 : ℝ) (3 / 2) ∧ qbM θ = y) ↔
      y = 245 / 1296 ∨ y = 7229 / 34992 := by
  constructor
  · rintro ⟨a, ha, huniq⟩
    have hset : {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} = {a} := by
      ext θ
      simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
      constructor
      · intro hθ
        exact huniq θ hθ
      · intro hθ
        rw [hθ]
        exact ha
    have hcard :
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 1 := by
      rw [hset]
      exact Set.ncard_singleton a
    exact (qbM_level_ncard_eq_one_iff y).mp hcard
  · intro h
    have hcard :
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y}.ncard = 1 :=
      (qbM_level_ncard_eq_one_iff y).mpr h
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
    refine ⟨a, ?_, ?_⟩
    · have hmem : a ∈ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} := by
        rw [ha]
        exact Set.mem_singleton a
      exact hmem
    · intro θ hθ
      have hmem : θ ∈ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | qbM θ = y} := hθ
      rw [ha] at hmem
      exact Set.mem_singleton_iff.mp hmem

theorem M_level_ncard_pos_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    0 < {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard ↔
      y ∈ Set.Icc (245 / 1296 : ℝ) (7229 / 34992) := by
  rw [M_level_set_eq_qbM_of_eq_qbM hM y]
  exact qbM_level_ncard_pos_iff y

theorem M_level_ncard_le_one_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard ≤ 1 ↔
      y ∉ Set.Ioo (245 / 1296 : ℝ) (7229 / 34992) := by
  rw [M_level_set_eq_qbM_of_eq_qbM hM y]
  exact qbM_level_ncard_le_one_iff y

theorem M_level_two_le_ncard_iff_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) (y : ℝ) :
    2 ≤ {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | M θ = y}.ncard ↔
      y ∈ Set.Ioo (245 / 1296 : ℝ) (7229 / 34992) := by
  rw [M_level_set_eq_qbM_of_eq_qbM hM y]
  exact qbM_level_two_le_ncard_iff y

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_pos_iff
#print axioms CollatzConjecture.QBMeasure.qbM_level_nonempty_iff
#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_le_one_iff
#print axioms CollatzConjecture.QBMeasure.qbM_level_two_le_ncard_iff
#print axioms CollatzConjecture.QBMeasure.qbM_level_ncard_lt_three_iff
#print axioms CollatzConjecture.QBMeasure.qbM_existsUnique_iff
#print axioms CollatzConjecture.QBMeasure.M_level_ncard_pos_iff_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_level_ncard_le_one_iff_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_level_two_le_ncard_iff_of_eq_qbM
