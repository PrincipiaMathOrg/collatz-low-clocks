import Collatz.Community.Ledger.MixedShortContacts

/-! First-edge witnesses at delays 38 and 44. -/
namespace CollatzConjecture.MatchedDelayClasses
open Function OddForkConstruction
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

theorem first {n : ℕ} (ho : n%2=1) (hr : n%282429536481=144914394765) :
    Contact n 1 39 :=
  MixedShortContacts.lift (m:=141039659007) (j:=38) ho hr
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem finite_class {n : ℕ} (ho : n%2=1) (hr : n%22876792454961=4909928129139) :
    Contact n 1 45 :=
  MixedShortContacts.lift (m:=3775720275583) (j:=44) ho hr
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem finite_hit :
    Contact 917796695118433263615 1 45 ∧
    shortcutStep^[45] 705782956385226931839=shortcutStep 917796695118433263615 ∧
    (3:ℕ)^14 ∣ 917796695118433263615-3 :=
  ⟨finite_class (by decide) (by decide),by decide,by decide⟩

#print axioms first
#print axioms finite_hit
end CollatzConjecture.MatchedDelayClasses
