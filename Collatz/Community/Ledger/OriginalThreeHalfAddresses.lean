import Collatz.Community.Ledger.OriginalRoot1958Contacts
namespace CollatzConjecture.OriginalThreeHalfAddresses
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
def hard (q : ℕ) := 392012+524288*q
def physical : Form := ⟨256978+497664*392012,497664*524288⟩
def witness : Form := ⟨208331523711,278628139008⟩

theorem receipt (q : ℕ) :
    0<value witness q ∧ value witness q≤2*value physical q ∧
      shortcutStep^[20] (9*value physical q-1)=shortcutStep^[9] (value witness q) := by
  have a:=endpoint_value (upper physical) 20 q (by decide)
  have b:=endpoint_value witness 9 q (by decide)
  rw [upper_value _ _ (by decide)] at a
  have sheet : endpoint (upper physical) 20=endpoint witness 9 :=by decide_cbv
  refine ⟨?_,?_,a.trans ((congrArg (fun f=>value f q) sheet).trans b.symm)⟩
  · change 0<208331523711+278628139008*q;omega
  · change 208331523711+278628139008*q≤2*((256978+497664*392012)+(497664*524288)*q)
    omega

theorem discharges {a : ℕ} (q : ℕ) (least : ∀ n,0<n → n<a → ReachesOne n)
    (room : 2*(256978+497664*hard q)<a) : ReachesOne (9*(256978+497664*hard q)-1) := by
  have shape : value physical q=256978+497664*hard q :=by unfold value physical hard;ring
  obtain ⟨pos,small,eq⟩:=receipt q
  rw [shape] at small eq
  have good:=least _ pos (small.trans_lt room)
  rw [←OriginalPhysicalComponents.basin,OriginalPhysicalComponents.rep_iff.mpr
    (show OriginalPhysicalComponents.Joined (9*(256978+497664*hard q)-1) (value witness q) from ⟨20,9,eq⟩)]
  exact OriginalPhysicalComponents.basin.mpr good
#print axioms receipt
#print axioms discharges
end CollatzConjecture.OriginalThreeHalfAddresses
