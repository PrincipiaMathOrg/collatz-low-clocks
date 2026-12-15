import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilySparse15063Census
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
namespace CollatzConjecture.OneFamilySparse15063
open OneFamilySparseDeadCylinder TriplingMersenneSupport TriplingOneFamilySparseRequests
/-- Every original issuer at this buyer fails its actual source predicate. -/
theorem no_source (j : ℕ) : ¬S (1141976458+1207959552*j) :=
  outside_of_all (B:=lowerBase) (D:=stride) catalogue j
/-- At the original wallet, both physical labels are paid for every cofactor. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (1141976458+1207959552*j)) :
    Q P (1141976458+1207959552*j) :=
  payment_of_all (B:=lowerBase) (D:=stride) catalogue j (by show 0<1141976458+1207959552*j; omega) inv below
theorem original_line {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (2349936010+1207959552*j)) :
    Q P (2349936010+1207959552*j) := by
  have eqn : 2349936010+1207959552*j = 1141976458+1207959552*(j+1) := by omega
  rw [eqn] at below ⊢
  exact paid inv _ below
theorem step_on : OneFamilyResidual.StepOn (fun B => ∃ j, B=1141976458+1207959552*j) := by
  intro P inv B pos sp member below
  obtain ⟨j,rfl⟩ := member
  exact paid inv j below
/-- Removing this whole progression preserves any original residual obligation. -/
theorem prune (R : ℕ → Prop) :
    OneFamilyResidual.StepOn (fun B => R B ∧ ¬ ∃ k, B=1141976458+1207959552*k) ↔
    OneFamilyResidual.StepOn R := by
  constructor
  · intro rest P inv B pos sp rem below
    apply rest P inv B pos sp ⟨rem, ?_⟩ below
    rintro ⟨k,rfl⟩
    exact no_source k sp
  · intro on P inv B pos sp rem below
    exact on P inv B pos sp rem.1 below

theorem original_residual :
    OneFamilyResidual.StepOn (fun B => TriplingFullHorizonResidual.Residual4 B ∧
                                    ¬ ∃ k, B=1141976458+1207959552*k) ↔
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  prune _

#print axioms original_residual
#print axioms no_source
#print axioms original_line
#print axioms step_on
end CollatzConjecture.OneFamilySparse15063
