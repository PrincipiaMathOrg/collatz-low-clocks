import Collatz.Community.Ledger.Row314B15ChargeCover
import Collatz.Community.Ledger.Row314SmallerTransfers
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314B15ChargeSix
open Row314AffineWordReplay (sound)
open Row314B15ChargeCover (buyer reading)
set_option maxRecDepth 20000

abbrev physical (j : ℕ) := 20144258323607314 + 102597629011034112*j
abbrev physicalUp (j : ℕ) := 181298324912465825 + 923378661099307008*j
abbrev d18 (j : ℕ) := 373041820807570 + 1899956092796928*j
abbrev d18Up (j : ℕ) := 3357376387268129 + 17099604835172352*j
abbrev d19 (j : ℕ) := 4476501849690514 + 22799473113563136*j
abbrev d19Up (j : ℕ) := 40288516647214625 + 205195258022068224*j

theorem lower (j : ℕ) : Row314SmallerTransfers.Meets (physical j) (d18 j) := by
  refine ⟨47,46,?_⟩
  exact (sound 47 20144258323607314 102597629011034112 18484291811 94143178827 (by decide +kernel) j).trans
    (sound 46 373041820807570 1899956092796928 18484291811 94143178827 (by decide +kernel) j).symm

theorem middle (j : ℕ) : Row314SmallerTransfers.Meets (d18Up j) (d19 j) := by
  refine ⟨41,43,?_⟩
  exact (sound 41 3357376387268129 17099604835172352 1774492013801 9037745167392 (by decide +kernel) j).trans
    (sound 43 4476501849690514 22799473113563136 1774492013801 9037745167392 (by decide +kernel) j).symm

theorem upper (j : ℕ) : Row314SmallerTransfers.Meets (d19Up j) (physicalUp j) := by
  refine ⟨43,42,?_⟩
  exact (sound 43 40288516647214625 205195258022068224 431201559353362 2196172075676256 (by decide +kernel) j).trans
    (sound 42 181298324912465825 923378661099307008 431201559353362 2196172075676256 (by decide +kernel) j).symm

private theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a b : ℕ}
    (path : Row314SmallerTransfers.Meets a b) : P a ↔ P b := by
  obtain ⟨h,k,ident⟩ := path
  have steps (n i : ℕ) : P n ↔ P (shortcutStep^[i] n) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
  calc
    P a ↔ P (shortcutStep^[h] a) := steps a h
    _ ↔ P (shortcutStep^[k] b) := by rw [ident]
    _ ↔ P b := (steps b k).symm

/-- Two genuine same-book comparisons suffice at this physical degree. -/
theorem original_of_grants (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (a : P (d18 j) ↔ P (9*d18 j-1)) (b : P (d19 j) ↔ P (9*d19 j-1)) :
    P (physical j) ↔ P (9*physical j-1) := by
  change P (d18 j) ↔ P (9*d18 j-1) at a
  change P (d19 j) ↔ P (9*d19 j-1) at b
  rw [show 9*d18 j-1 = d18Up j by dsimp [d18,d18Up]; omega] at a
  rw [show 9*d19 j-1 = d19Up j by dsimp [d19,d19Up]; omega] at b
  change P (physical j) ↔ P (9*physical j-1)
  rw [show 9*physical j-1 = physicalUp j by dsimp [physical,physicalUp]; omega]
  exact (labels inv (lower j)).trans (a.trans ((labels inv (middle j)).trans (b.trans (labels inv (upper j)))))

/-- The coefficient reading picks the same cofactor used for the two donors. -/
theorem selected (t : ℕ) (charge : reading 5 6 (buyer t)) :
    ∃ j, t=6+32*j ∧ buyer t=physical j := by
  obtain ⟨j,hit⟩ := (Row314B15ChargeCover.decode 5 6 t).mp charge
  refine ⟨j,by omega,?_⟩
  dsimp [buyer,physical]
  omega

#print axioms original_of_grants
#print axioms selected
end CollatzConjecture.Row314B15ChargeSix
