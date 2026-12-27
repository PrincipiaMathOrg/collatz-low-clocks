import Collatz.Community.Ledger.Row314MatchedMinusSpan
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries

namespace CollatzConjecture.Row314SharedWordBuyers
open Row314MatchedMinusSpan (Chart base stride buyer valid)
open private guard_one from Collatz.Community.Ledger.Row314OwnTwoLift
open HeightOneJacobiChargeSeries (observed atCharge)
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def chart : Chart := ⟨708,44800921468864915407207601545291620173753783526052478366072943844206562841445315059840983894954927673042184458646561207263341032821847839482100457577026541100068119953923925067567527687337289661110734825431426117044761533836615373713430200758873826194304586523479048439122749919309890703811258816897623335240515009227259455166344061982916,28008393106010950708851259624,2^95,⟨0,89,661,0⟩,⟨0,89,662,0⟩⟩
def commonResidue : ℕ := 50547526490135120300285788466044984263999457208974797983517638381566668857759635042374516295428515942900128106957159566300838711731833131860696963683148953501119978228919902552591414279336735110217824106891044732769792924490425322859245192709042171460380033805826803829782660378730239304733028691805261205309258303102173993463229
def commonBuyer (v : ℕ) := 441988712243111602450+718829998583901585408*v

theorem checked : valid chart=true := by decide +kernel

theorem standard_original {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer chart j)) :
    ThreeLowPairRank.Q P (buyer chart j) := Row314MatchedMinusSpan.original chart checked inv j below

theorem standard_guard (j : ℕ) : Row314CommonRank.Guard (2*(chart.residue+3^chart.depth*j)) :=
  guard_one _

theorem value (j : ℕ) :
    commonBuyer (commonResidue+3^689*j)=buyer chart (995532119+2^30*j) := by
  have first : commonBuyer commonResidue = buyer chart 995532119 := by decide +kernel
  have delta : 718829998583901585408*3^689=576*3^chart.depth*2^30 := by decide +kernel
  unfold commonBuyer buyer at first ⊢
  calc
    _ = (441988712243111602450+718829998583901585408*commonResidue)+
        (718829998583901585408*3^689)*j := by ring
    _ = _ := by rw [first,delta]; ring

theorem common_original {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (commonBuyer (commonResidue+3^689*j))) :
    ThreeLowPairRank.Q P (commonBuyer (commonResidue+3^689*j)) := by
  rw [value] at below ⊢
  exact standard_original inv _ below

def Reading (b : ℕ) := observed (PowerSeries.coeff b (atCharge (base chart)))
  (2^6*3^(chart.depth+2))
theorem reading_iff (b : ℕ) : Reading b ↔ ∃ j,b=buyer chart j := by
  rw [Reading,HeightOneJacobiChargeSeries.observed_iff,HeightOneBuyerCoefficient.selected_iff]
  have m : 2^6*3^(chart.depth+2)=stride chart := by unfold stride; rw [pow_add]; ring
  rw [m]
  have v (j : ℕ) : base chart+stride chart*j=buyer chart j := by unfold base stride buyer; ring
  simp only [v]

theorem selected_original {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) {b : ℕ}
    (seen : Reading b) (below : Row314CommonRank.Below Row314CriticalOriginal.old P b) :
    ThreeLowPairRank.Q P b := by
  obtain ⟨j,rfl⟩ := (reading_iff b).mp seen
  exact standard_original inv j below

#print axioms checked
#print axioms standard_original
#print axioms standard_guard
#print axioms common_original
#print axioms selected_original
end CollatzConjecture.Row314SharedWordBuyers
