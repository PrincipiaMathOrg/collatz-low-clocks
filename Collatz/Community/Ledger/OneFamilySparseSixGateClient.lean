import Collatz.Community.Ledger.OneFamilySparseSixGatePrice
import Collatz.Community.Ledger.OneFamilySparseSixGateEndpoint

namespace CollatzConjecture.OneFamilySparseSixGateClient
open OneFamilyChainEndToEnd TriplingOneFamilySparseRequests

/-- All remaining original calls on the five-bit parent may be restricted to the unique exceptional residue. -/
theorem reduced_parent :
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧
      ∃ v, b=OneFamilySparseSixGate.buy v ∧ v%1024=939) ↔
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧
      ∃ v, b=OneFamilySparseSixGate.buy v) := by
  constructor
  · rintro rest P inv b pos sp ⟨hr,v,rfl⟩ below
    by_cases exc : v%1024=939
    · exact rest P inv _ pos sp ⟨hr,v,rfl,exc⟩ below
    · exact OneFamilySparseSixGate.siblings_paid inv v exc below
  · rintro all P inv b pos sp ⟨hr,v,eqn,_⟩ below
    exact all P inv b pos sp ⟨hr,v,eqn⟩ below

/-- The joint direct certificate at all six genuine output degrees is available to an importing client. -/
theorem six (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (21578189132614004611786+85002596691653613846528*v) ∧
    Q P (6827473905241149896698+26895352859468526256128*v) ∧
    Q P (9103298540321533195594+35860470479291368341504*v) ∧
    Q P (34564086645283321352074+136157723851059414171648*v) ∧
    Q P (11521362215094440450698+45385907950353138057216*v) ∧
    Q P (3840454071698146816906+15128635983451046019072*v) :=
  OneFamilySparseSixGateEndpoint.unchanged_11716 P inv v

/-- The other joint direct certificate holds at all five of its output degrees. -/
theorem five (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (2460192202+1992248359960631574528*v) ∧
    Q P (7380576586+5976745079881894723584*v) ∧
    Q P (4920384394+3984496719921263149056*v) ∧
    Q P (5535432586+4482558809911421042688*v) ∧
    Q P (615048058+498062089990157893632*v) :=
  OneFamilySparseSixGateEndpoint.unchanged_12012 P inv v

#print axioms reduced_parent
#print axioms six
#print axioms five
end CollatzConjecture.OneFamilySparseSixGateClient
