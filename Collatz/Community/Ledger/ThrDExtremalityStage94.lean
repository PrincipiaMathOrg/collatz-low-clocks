import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage82
import Collatz.Community.Ledger.ThrDExtremalityStage93

/-! Stage 94 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): the actual threshold sequence.  For each D, tSeq D
is the unique index from stage 82 with
zSeq D = (9/4) * (3/2)^(1 + tSeq D) / 2^(D+2) in (2,3].
The step D -> D+1 is a dichotomy at zSeq D = 8/3: above it
tSeq increases by 1 and zSeq multiplies by 3/4; at or below it
tSeq increases by 2 and zSeq multiplies by 9/8.  Applying
stages 91 and 93 to this actual sequence gives
limsup (scaledThr zSeq) <= 9/32, 5/24 <= liminf, and a
convergent subsequence with cluster point in [2,3].  Whether
zSeq has subsequences approaching the endpoints 2 or 3 (which
would give limsup/liminf equality) is NOT established here. -/

namespace CollatzConjecture.ThrDExtremalityStage94

open Filter Topology
open ThrDExtremalityStage82 ThrDExtremalityStage91
  ThrDExtremalityStage93

/-- The unique index t_D from stage 82. -/
noncomputable def tSeq (D : ℕ) : ℕ :=
  Classical.choose (exists_zstar_goal D)

/-- The actual z_D of the part goal. -/
noncomputable def zSeq (D : ℕ) : ℝ :=
  (9 / 4 : ℝ) * (3 / 2) ^ (1 + tSeq D) / 2 ^ (D + 2)

theorem zSeq_mem (D : ℕ) : 2 < zSeq D ∧ zSeq D ≤ 3 :=
  Classical.choose_spec (exists_zstar_goal D)

theorem tSeq_eq_of_mem {t D : ℕ}
    (h2 : 2 < (9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
    (h3 : (9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2) ≤ 3) :
    tSeq D = t :=
  zstar_goal_unique (zSeq_mem D).1 (zSeq_mem D).2 h2 h3

private theorem candidate_succ_one (D : ℕ) :
    (9 / 4 : ℝ) * (3 / 2) ^ (1 + (tSeq D + 1)) / 2 ^ (D + 1 + 2)
      = 3 / 4 * zSeq D := by
  unfold zSeq
  rw [show 1 + (tSeq D + 1) = (1 + tSeq D) + 1 by omega,
    show D + 1 + 2 = (D + 2) + 1 by omega, pow_succ, pow_succ]
  field_simp
  ring

private theorem candidate_succ_two (D : ℕ) :
    (9 / 4 : ℝ) * (3 / 2) ^ (1 + (tSeq D + 2)) / 2 ^ (D + 1 + 2)
      = 9 / 8 * zSeq D := by
  unfold zSeq
  rw [show 1 + (tSeq D + 2) = (1 + tSeq D) + 2 by omega,
    show D + 1 + 2 = (D + 2) + 1 by omega, pow_add, pow_succ]
  field_simp
  ring

theorem zSeq_succ_of_gt {D : ℕ} (h : 8 / 3 < zSeq D) :
    tSeq (D + 1) = tSeq D + 1 ∧ zSeq (D + 1) = 3 / 4 * zSeq D := by
  have ht : tSeq (D + 1) = tSeq D + 1 := by
    apply tSeq_eq_of_mem
    · rw [candidate_succ_one]
      linarith [(zSeq_mem D).2]
    · rw [candidate_succ_one]
      linarith [(zSeq_mem D).2]
  refine ⟨ht, ?_⟩
  unfold zSeq
  rw [ht]
  exact candidate_succ_one D

theorem zSeq_succ_of_le {D : ℕ} (h : zSeq D ≤ 8 / 3) :
    tSeq (D + 1) = tSeq D + 2 ∧ zSeq (D + 1) = 9 / 8 * zSeq D := by
  have ht : tSeq (D + 1) = tSeq D + 2 := by
    apply tSeq_eq_of_mem
    · rw [candidate_succ_two]
      linarith [(zSeq_mem D).1]
    · rw [candidate_succ_two]
      linarith
  refine ⟨ht, ?_⟩
  unfold zSeq
  rw [ht]
  exact candidate_succ_two D

theorem zSeq_succ_dichotomy (D : ℕ) :
    (8 / 3 < zSeq D ∧ tSeq (D + 1) = tSeq D + 1
      ∧ zSeq (D + 1) = 3 / 4 * zSeq D)
    ∨ (zSeq D ≤ 8 / 3 ∧ tSeq (D + 1) = tSeq D + 2
      ∧ zSeq (D + 1) = 9 / 8 * zSeq D) := by
  rcases lt_or_ge (8 / 3 : ℝ) (zSeq D) with h | h
  · exact Or.inl ⟨h, zSeq_succ_of_gt h⟩
  · exact Or.inr ⟨h, zSeq_succ_of_le h⟩

private theorem zSeq_hz :
    ∀ D : ℕ, 3 ≤ D → 2 < zSeq D ∧ zSeq D ≤ 3 :=
  fun D _ => zSeq_mem D

theorem limsup_scaledThr_zSeq_le :
    limsup (scaledThr zSeq) atTop ≤ 9 / 32 :=
  limsup_scaledThr_le zSeq zSeq_hz

theorem le_liminf_scaledThr_zSeq :
    5 / 24 ≤ liminf (scaledThr zSeq) atTop :=
  le_liminf_scaledThr zSeq zSeq_hz

theorem exists_subseq_tendsto_scaledThr_zSeq :
    ∃ L ∈ Set.Icc (2 : ℝ) 3, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (zSeq ∘ φ) atTop (𝓝 L) ∧
      Tendsto (scaledThr zSeq ∘ φ) atTop (𝓝 (limitThr L)) :=
  exists_subseq_tendsto_scaledThr zSeq zSeq_hz

#print axioms zSeq_mem
#print axioms tSeq_eq_of_mem
#print axioms zSeq_succ_of_gt
#print axioms zSeq_succ_of_le
#print axioms zSeq_succ_dichotomy
#print axioms limsup_scaledThr_zSeq_le
#print axioms le_liminf_scaledThr_zSeq
#print axioms exists_subseq_tendsto_scaledThr_zSeq
end CollatzConjecture.ThrDExtremalityStage94
