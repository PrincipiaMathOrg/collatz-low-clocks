import Collatz.Community.Ledger.OriginalPhysicalNarrowSteps
import Collatz.Community.Ledger.OriginalOwnerGateFloor
import Collatz.Community.Ledger.OriginalPhysicalComponents
namespace CollatzConjecture.OriginalRoot1958Contacts
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
def buyer : Form := ⟨91090,165888⟩
def owner : Form := ⟨409906,746496⟩
theorem contact (u : ℕ) : shortcutStep^[11] (9*value buyer u-1)=shortcutStep^[10] (9*value owner u-1) := by
  have a:=endpoint_value (upper buyer) 11 u (by decide)
  have b:=endpoint_value (upper owner) 10 u (by decide)
  rw [upper_value _ _ (by decide)] at a b
  have sheet : endpoint (upper buyer) 11=endpoint (upper owner) 10 :=by decide_cbv
  exact a.trans ((congrArg (fun f=>value f u) sheet).trans b.symm)
theorem lower (u : ℕ) : 0<shortcutStep^[9] (value owner u) ∧ shortcutStep^[9] (value owner u)<value buyer u := by
  have q:=endpoint_value owner 9 u (by decide)
  have sheet : endpoint owner 9=⟨64849,118098⟩ :=by decide_cbv
  rw [q,sheet];change 0<64849+118098*u ∧ 64849+118098*u<91090+165888*u;omega
theorem labels {a : ℕ} (u : ℕ) (under : value buyer u<a)
    (least : ∀ n,0<n → n<a → ReachesOne n) :
    OriginalPhysicalComponents.Joined (value owner u) (value buyer u) ∧
    OriginalPhysicalComponents.Joined (9*value owner u-1) (9*value buyer u-1) := by
  have good:=least _ (lower u).1 ((lower u).2.trans under)
  have first : ReachesOne (value owner u) :=by
    rw [←OriginalPhysicalComponents.basin,OriginalPhysicalComponents.rep_iff.mpr
      (show OriginalPhysicalComponents.Joined (value owner u) (shortcutStep^[9] (value owner u)) from ⟨9,0,rfl⟩)]
    exact OriginalPhysicalComponents.basin.mpr good
  have second:=least _ (by change 0<91090+165888*u;omega) under
  exact ⟨OriginalPhysicalComponents.rep_iff.mp ((OriginalPhysicalComponents.basin.mpr first).trans
    (OriginalPhysicalComponents.basin.mpr second).symm),⟨10,11,(contact u).symm⟩⟩
#print axioms labels
end CollatzConjecture.OriginalRoot1958Contacts
