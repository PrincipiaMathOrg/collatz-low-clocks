import Collatz.Community.Ledger.QBMeasureContinuityRangeStage25

/- [lean-e] Q(B) stage 26: branchwise unique preimages and branch
images of the explicit 6-piece qbM. On each of the three combined
branches [1, 256/243] (strictly antitone), [256/243, 32/27]
(strictly monotone) and [32/27, 3/2] (strictly antitone), continuity
(stage 25) plus strict monotonicity (stages 23-24) give exactly one
preimage for every level in the branch range, and the branch image
is exactly that range: [245/1296, 30307/157464],
[245/1296, 7229/34992] and [30307/157464, 7229/34992] respectively.
M wrappers keep the M = qbM identification as an explicit
hypothesis; it is NOT established here. Window enumeration and
Collatz dynamics are NOT established. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem existsUnique_of_strictMonoOn_continuousOn {f : ℝ → ℝ}
    {a b y : ℝ} (hab : a ≤ b) (hmono : StrictMonoOn f (Set.Icc a b))
    (hcont : ContinuousOn f (Set.Icc a b))
    (hy : y ∈ Set.Icc (f a) (f b)) :
    ∃! θ : ℝ, θ ∈ Set.Icc a b ∧ f θ = y := by
  obtain ⟨θ, hθ, hθy⟩ := intermediate_value_Icc hab hcont hy
  exact ⟨θ, ⟨hθ, hθy⟩, fun θ' hθ' =>
    hmono.injOn hθ'.1 hθ (hθ'.2.trans hθy.symm)⟩

theorem existsUnique_of_strictAntiOn_continuousOn {f : ℝ → ℝ}
    {a b y : ℝ} (hab : a ≤ b) (hanti : StrictAntiOn f (Set.Icc a b))
    (hcont : ContinuousOn f (Set.Icc a b))
    (hy : y ∈ Set.Icc (f b) (f a)) :
    ∃! θ : ℝ, θ ∈ Set.Icc a b ∧ f θ = y := by
  obtain ⟨θ, hθ, hθy⟩ := intermediate_value_Icc' hab hcont hy
  exact ⟨θ, ⟨hθ, hθy⟩, fun θ' hθ' =>
    hanti.injOn hθ'.1 hθ (hθ'.2.trans hθy.symm)⟩

theorem image_Icc_of_strictMonoOn_continuousOn {f : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hmono : StrictMonoOn f (Set.Icc a b))
    (hcont : ContinuousOn f (Set.Icc a b)) :
    f '' Set.Icc a b = Set.Icc (f a) (f b) := by
  apply Set.Subset.antisymm
  · rintro y ⟨θ, hθ, rfl⟩
    constructor
    · rcases eq_or_lt_of_le hθ.1 with rfl | hlt
      · exact le_refl _
      · exact (hmono ⟨le_refl a, hab⟩ hθ hlt).le
    · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · exact le_refl _
      · exact (hmono hθ ⟨hab, le_refl b⟩ hlt).le
  · intro y hy
    obtain ⟨θ, hθ, hθy⟩ :=
      existsUnique_of_strictMonoOn_continuousOn hab hmono hcont hy
    exact ⟨θ, hθ.1, hθ.2⟩

theorem image_Icc_of_strictAntiOn_continuousOn {f : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hanti : StrictAntiOn f (Set.Icc a b))
    (hcont : ContinuousOn f (Set.Icc a b)) :
    f '' Set.Icc a b = Set.Icc (f b) (f a) := by
  apply Set.Subset.antisymm
  · rintro y ⟨θ, hθ, rfl⟩
    constructor
    · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · exact le_refl _
      · exact (hanti hθ ⟨hab, le_refl b⟩ hlt).le
    · rcases eq_or_lt_of_le hθ.1 with rfl | hlt
      · exact le_refl _
      · exact (hanti ⟨le_refl a, hab⟩ hθ hlt).le
  · intro y hy
    obtain ⟨θ, hθ, hθy⟩ :=
      existsUnique_of_strictAntiOn_continuousOn hab hanti hcont hy
    exact ⟨θ, hθ.1, hθ.2⟩

theorem qbM_at_end : qbM (3 / 2 : ℝ) = 30307 / 157464 := by
  rw [qbM_eq_piece6 (by norm_num)]
  norm_num

theorem qbM_existsUnique_start_to_min {y : ℝ}
    (hy : y ∈ Set.Icc (245 / 1296 : ℝ) (30307 / 157464)) :
    ∃! θ : ℝ, θ ∈ Set.Icc (1 : ℝ) (256 / 243) ∧ qbM θ = y := by
  apply existsUnique_of_strictAntiOn_continuousOn (by norm_num)
    qbM_strictAntiOn_piece1
    (qbM_continuousOn.mono (by
      intro x hx
      exact ⟨hx.1, by linarith [hx.2]⟩))
  rw [qbM_at_min_join, qbM_one]
  have hval : (1 : ℝ) / 8 + 1328 / 19683 = 30307 / 157464 := by norm_num
  rw [hval]
  exact hy

theorem qbM_existsUnique_min_to_max {y : ℝ}
    (hy : y ∈ Set.Icc (245 / 1296 : ℝ) (7229 / 34992)) :
    ∃! θ : ℝ, θ ∈ Set.Icc (256 / 243 : ℝ) (32 / 27) ∧ qbM θ = y := by
  apply existsUnique_of_strictMonoOn_continuousOn (by norm_num)
    qbM_strictMonoOn_min_to_max
    (qbM_continuousOn.mono (by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  rwa [qbM_at_min_join, qbM_at_max_join]

theorem qbM_existsUnique_max_to_end {y : ℝ}
    (hy : y ∈ Set.Icc (30307 / 157464 : ℝ) (7229 / 34992)) :
    ∃! θ : ℝ, θ ∈ Set.Icc (32 / 27 : ℝ) (3 / 2) ∧ qbM θ = y := by
  apply existsUnique_of_strictAntiOn_continuousOn (by norm_num)
    qbM_strictAntiOn_max_to_end
    (qbM_continuousOn.mono (by
      intro x hx
      exact ⟨by linarith [hx.1], hx.2⟩))
  rwa [qbM_at_end, qbM_at_max_join]

theorem qbM_image_start_to_min :
    qbM '' Set.Icc (1 : ℝ) (256 / 243) =
      Set.Icc (245 / 1296 : ℝ) (30307 / 157464) := by
  rw [image_Icc_of_strictAntiOn_continuousOn (by norm_num)
    qbM_strictAntiOn_piece1
    (qbM_continuousOn.mono (by
      intro x hx
      exact ⟨hx.1, by linarith [hx.2]⟩)),
    qbM_at_min_join, qbM_one]
  norm_num

theorem qbM_image_min_to_max :
    qbM '' Set.Icc (256 / 243 : ℝ) (32 / 27) =
      Set.Icc (245 / 1296 : ℝ) (7229 / 34992) := by
  rw [image_Icc_of_strictMonoOn_continuousOn (by norm_num)
    qbM_strictMonoOn_min_to_max
    (qbM_continuousOn.mono (by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)),
    qbM_at_min_join, qbM_at_max_join]

theorem qbM_image_max_to_end :
    qbM '' Set.Icc (32 / 27 : ℝ) (3 / 2) =
      Set.Icc (30307 / 157464 : ℝ) (7229 / 34992) := by
  rw [image_Icc_of_strictAntiOn_continuousOn (by norm_num)
    qbM_strictAntiOn_max_to_end
    (qbM_continuousOn.mono (by
      intro x hx
      exact ⟨by linarith [hx.1], hx.2⟩)),
    qbM_at_end, qbM_at_max_join]

theorem M_existsUnique_min_to_max_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) {y : ℝ}
    (hy : y ∈ Set.Icc (245 / 1296 : ℝ) (7229 / 34992)) :
    ∃! θ : ℝ, θ ∈ Set.Icc (256 / 243 : ℝ) (32 / 27) ∧ M θ = y := by
  obtain ⟨θ, hθ, huniq⟩ := qbM_existsUnique_min_to_max hy
  refine ⟨θ, ⟨hθ.1, ?_⟩, ?_⟩
  · rw [hM θ (by linarith [hθ.1.1]) (by linarith [hθ.1.2])]
    exact hθ.2
  · intro θ' hθ'
    apply huniq
    refine ⟨hθ'.1, ?_⟩
    rw [← hM θ' (by linarith [hθ'.1.1]) (by linarith [hθ'.1.2])]
    exact hθ'.2

theorem M_image_min_to_max_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    M '' Set.Icc (256 / 243 : ℝ) (32 / 27) =
      Set.Icc (245 / 1296 : ℝ) (7229 / 34992) := by
  have hEq : Set.EqOn M qbM (Set.Icc (256 / 243 : ℝ) (32 / 27)) :=
    fun x hx => hM x (by linarith [hx.1]) (by linarith [hx.2])
  rw [Set.image_congr hEq]
  exact qbM_image_min_to_max

end CollatzConjecture.QBMeasure

#print axioms CollatzConjecture.QBMeasure.existsUnique_of_strictMonoOn_continuousOn
#print axioms CollatzConjecture.QBMeasure.existsUnique_of_strictAntiOn_continuousOn
#print axioms CollatzConjecture.QBMeasure.image_Icc_of_strictMonoOn_continuousOn
#print axioms CollatzConjecture.QBMeasure.image_Icc_of_strictAntiOn_continuousOn
#print axioms CollatzConjecture.QBMeasure.qbM_at_end
#print axioms CollatzConjecture.QBMeasure.qbM_existsUnique_start_to_min
#print axioms CollatzConjecture.QBMeasure.qbM_existsUnique_min_to_max
#print axioms CollatzConjecture.QBMeasure.qbM_existsUnique_max_to_end
#print axioms CollatzConjecture.QBMeasure.qbM_image_start_to_min
#print axioms CollatzConjecture.QBMeasure.qbM_image_min_to_max
#print axioms CollatzConjecture.QBMeasure.qbM_image_max_to_end
#print axioms CollatzConjecture.QBMeasure.M_existsUnique_min_to_max_of_eq_qbM
#print axioms CollatzConjecture.QBMeasure.M_image_min_to_max_of_eq_qbM
