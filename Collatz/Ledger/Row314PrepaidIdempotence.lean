import Collatz.Ledger.Row314PrepaidRank

namespace CollatzConjecture.Row314PrepaidIdempotence
open Row314PrepaidRank (Certificate weight)
open ThreeLowPairRank (Q)

/-- Changing certified calls to their physical prices preserves exactly the
    comparisons provable under any fixed absolute budget. -/
theorem absolute_iff {W : ℕ → ℕ} {b : ℕ} :
    Certificate (weight W) b ↔ Certificate W b := by
  classical
  constructor
  · intro after P inv old
    apply after P inv
    intro c cp cu cheap
    by_cases changed : c≤W c ∧ Certificate W c
    · rw [Row314PrepaidRank.at_prepaid changed.1 changed.2] at cheap
      exact changed.2 P inv (fun e ep eu cost => old e ep eu (cost.trans cheap))
    · exact old c cp cu (by simpa [weight,changed] using cheap)
  · intro before P inv below
    exact before P inv (fun c cp cu cost => below c cp cu ((Row314PrepaidRank.le_old W c).trans_lt cost))

/-- A second application has exactly the same prices at every point. -/
theorem idempotent (W : ℕ → ℕ) : weight (weight W)=weight W := by
  classical
  funext b
  by_cases changed : b≤W b ∧ Certificate W b
  · have eq := Row314PrepaidRank.at_prepaid changed.1 changed.2
    exact (Row314PrepaidRank.at_prepaid eq.ge (absolute_iff.mpr changed.2)).trans eq.symm
  have stable : ¬(b≤weight W b ∧ Certificate (weight W) b) := fun h =>
    changed ⟨h.1.trans (Row314PrepaidRank.le_old W b),absolute_iff.mp h.2⟩
  exact if_neg stable

/-- A physically smaller prepaid helper which transfers the comparison to
    its caller also certifies the caller itself under its physical budget. -/
theorem transfer {W : ℕ → ℕ} {b c : ℕ} (smaller : c≤b) (cert : Certificate W c)
    (link : ∀ P : ℕ → Prop, (∀ n, P n↔P (shortcutStep n)) → Q P c → Q P b) :
    Certificate W b := fun P inv below =>
  link P inv (cert P inv (fun e ep eu lt => below e ep eu (lt.trans_le smaller)))

#print axioms absolute_iff
#print axioms idempotent
#print axioms transfer
end CollatzConjecture.Row314PrepaidIdempotence
