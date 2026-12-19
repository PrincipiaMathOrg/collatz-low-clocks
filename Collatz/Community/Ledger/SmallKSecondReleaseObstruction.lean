import Mathlib

namespace CollatzConjecture.SmallKSecondReleaseObstruction

open Finset

/-- Receiver-or-obstruction dichotomy for the `69` phases and
`K = 1, …, 10`: either every phase/K pair has a receiver, or there is
an explicit obstruction pair with no receiver.  Identification of
`Receiver` with the concrete second-release receiver is supplied by
the consumer. -/
theorem receiver_or_obstruction
    (Receiver : ℕ → ℕ → Prop) :
    (∀ phase < 69, ∀ K, 1 ≤ K → K ≤ 10 → Receiver phase K) ∨
    (∃ phase < 69, ∃ K, 1 ≤ K ∧ K ≤ 10 ∧ ¬ Receiver phase K) := by
  by_cases h : ∀ phase < 69, ∀ K, 1 ≤ K → K ≤ 10 → Receiver phase K
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨phase, hphase, K, hK1, hK10, hno⟩ := h
    exact ⟨phase, hphase, K, hK1, hK10, hno⟩

/-- Density countermodel: `999` of `1000` indices can be good while
the universal receiver statement still fails.  Thus `99.9%` mass
alone does not construct receivers for every phase/K. -/
theorem density_999_not_all :
    (Finset.univ.filter (fun n : Fin 1000 => n ≠ 0)).card = 999 ∧
    ¬ ∀ n : Fin 1000, n ≠ 0 := by
  constructor
  · have : Finset.univ.filter (fun n : Fin 1000 => n ≠ 0)
        = Finset.univ \ {0} := by
      ext n
      simp [and_comm]
    rw [this, Finset.card_sdiff]
    simp
  · intro h
    exact h 0 rfl

/-- Below-rank block in conditional form: if the Below conclusion
requires receivers for all `69` phases and `K = 1, …, 10`, then one
obstruction pair blocks that Below conclusion.  The Below requirement
is an explicit hypothesis. -/
theorem obstruction_blocks_below
    {Receiver : ℕ → ℕ → Prop} {Below : Prop}
    (hneed : Below →
      ∀ phase < 69, ∀ K, 1 ≤ K → K ≤ 10 → Receiver phase K)
    {phase K : ℕ} (hphase : phase < 69)
    (hK1 : 1 ≤ K) (hK10 : K ≤ 10)
    (hno : ¬ Receiver phase K) :
    ¬ Below :=
  fun h => hno (hneed h phase hphase K hK1 hK10)

/-- There are exactly `690` phase/K pairs in the stated range. -/
theorem pair_count :
    (Finset.range 69 ×ˢ Finset.Icc 1 10).card = 690 := by
  simp

end CollatzConjecture.SmallKSecondReleaseObstruction
