-- Community port of Collatz/Ledger/Row314PrepaidRank.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314BatchRationalSquare

namespace CollatzConjecture.Row314PrepaidRank

open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

/-- The comparison at b can be proved with an absolute budget of b, even if
    the old rank charges much more for asking for the comparison at b. -/
def Certificate (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    (∀ c, 0<c → c%9=1 → W c<b → Q P c) → Q P b

noncomputable def weight (W : ℕ → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if b≤W b ∧ Certificate W b then b else W b

theorem at_prepaid {W : ℕ → ℕ} {b : ℕ} (floor : b≤W b) (cert : Certificate W b) :
    weight W b=b := by classical simp [weight,floor,cert]

theorem le_old (W : ℕ → ℕ) (b : ℕ) : weight W b≤W b := by
  classical
  unfold weight
  split <;> rename_i h
  · exact h.1
  · exact le_rfl

theorem physical {W : ℕ → ℕ} {b : ℕ} (floor : b≤W b) : b≤weight W b := by
  classical
  unfold weight
  split
  · exact le_rfl
  · exact floor

private theorem old_pays_new {W : ℕ → ℕ} {P : ℕ → Prop} {b : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (old : Below W P b) : Below (weight W) P b := by
  classical
  intro c cp cu fee
  by_cases cheap : c≤W c ∧ Certificate W c
  · rw [at_prepaid cheap.1 cheap.2] at fee
    exact cheap.2 P inv (fun y yp yu fit => old y yp yu (fit.trans (fee.trans_le (le_old W b))))
  · have eq : weight W c=W c := by simp [weight,cheap]
    exact old c cp cu (eq ▸ fee.trans_le (le_old W b))

/-- Every inductive comparison theorem at the old rank transfers, at every
    original caller. If the caller's price has changed, its certificate pays
    the comparison with helpers strictly below that new price. -/
theorem step_iff {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (b : ℕ) :
    (Below W P b → Q P b) ↔ (Below (weight W) P b → Q P b) := by
  classical
  constructor
  · intro prior below
    by_cases cheap : b≤W b ∧ Certificate W b
    · apply cheap.2 P inv
      intro c cp cu cost
      exact below c cp cu ((le_old W c).trans_lt (cost.trans_eq (at_prepaid cheap.1 cheap.2).symm))
    · have eq : weight W b=W b := by simp [weight,cheap]
      apply prior
      intro c cp cu cost
      exact below c cp cu ((le_old W c).trans_lt (cost.trans_eq eq.symm))
  · intro next old
    exact next (old_pays_new inv old)

/-- A physically smaller prepaid helper can be bought at every caller
    whose old rank is at least its physical size. -/
theorem purchase {W : ℕ → ℕ} {c b : ℕ} (floorC : c≤W c) (floorB : b≤W b)
    (cert : Certificate W c) (small : c<b) : weight W c<weight W b :=
  (at_prepaid floorC cert).trans_lt (small.trans_le (physical floorB))

#print axioms at_prepaid
#print axioms le_old
#print axioms physical
#print axioms step_iff
#print axioms purchase
end CollatzConjecture.Row314PrepaidRank
