import Collatz.Community.Ledger.OriginalRoot1958Contacts
namespace CollatzConjecture.OriginalHalfTernaryPurchase
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
def hard (q : ℕ) := 167+729*q
def physical : Form := ⟨256978+497664*167,497664*729⟩
def witness : Form := ⟨123367167,536870912⟩

theorem receipt (q : ℕ) :
    0<value witness q ∧ value witness q≤2*value physical q ∧
      shortcutStep^[9] (9*value physical q-1)=shortcutStep^[27] (value witness q) := by
  have a:=endpoint_value (upper physical) 9 q (by decide)
  have b:=endpoint_value witness 27 q (by decide)
  rw [upper_value _ _ (by decide)] at a
  have sheet : endpoint (upper physical) 9=endpoint witness 27 :=by decide_cbv
  refine ⟨?_,?_,a.trans ((congrArg (fun f=>value f q) sheet).trans b.symm)⟩
  · change 0<123367167+536870912*q;omega
  · change 123367167+536870912*q≤2*((256978+497664*167)+(497664*729)*q)
    omega

theorem discharges {a : ℕ} (q : ℕ) (least : ∀ n,0<n → n<a → ReachesOne n)
    (room : 2*(256978+497664*hard q)<a) : ReachesOne (9*(256978+497664*hard q)-1) := by
  have shape : value physical q=256978+497664*hard q :=by unfold value physical hard;ring
  obtain ⟨pos,small,eq⟩:=receipt q
  rw [shape] at small eq
  have good:=least _ pos (small.trans_lt room)
  rw [←OriginalPhysicalComponents.basin,OriginalPhysicalComponents.rep_iff.mpr
    (show OriginalPhysicalComponents.Joined (9*(256978+497664*hard q)-1) (value witness q) from ⟨9,27,eq⟩)]
  exact OriginalPhysicalComponents.basin.mpr good
#print axioms receipt
#print axioms discharges
end CollatzConjecture.OriginalHalfTernaryPurchase
