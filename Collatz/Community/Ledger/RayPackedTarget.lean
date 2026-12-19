import Collatz.Community.Ledger.Ray40ComponentSupports
import Collatz.Community.Ledger.Ray40HelperPrice
import Collatz.Community.Ledger.RayPackedPage0
import Collatz.Community.Ledger.RayPackedPage1
import Collatz.Community.Ledger.RayPackedPage2
import Collatz.Community.Ledger.RayComponentReduction
namespace CollatzConjecture.RayPackedForms
open RayPacked
open NativeUpperPathAPI (Form value Q Wallet)
open Row314StratifiedPrice (Floor)
open Row314LocalizedFootprints (LowDonors)
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

def buyer : Form := ⟨27023769890578,21134460321792,30⟩
def forms : List Form := (batch0 ++ batch1 ++ batch2).map Entry.form
def pool : Array Form := forms.toArray

theorem cardinality : forms.length=5135 := by
  simp only [forms,List.length_map,List.length_append,count0,count1,count2]
#print axioms cardinality

theorem eligible {f : Form} (mem : f ∈ forms) : RayPackedStock.Ready f.a f.s :=
  valid (batch0 ++ batch1 ++ batch2) mem

def Fit (b c : ℕ) : Prop :=
  Floor LowDonors c ∧ c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧ c<2^30*b

theorem wallet {P : ℕ→Prop} (z : ℕ)
    (fund : ∀ c,Fit (value buyer z) c→Q P c) : Wallet pool P z :=by
  intro i
  have small : i.val<forms.length :=by simpa [pool] using i.isLt
  have member : forms[i.val]∈forms := List.getElem_mem small
  have ready:=eligible member
  have ap : 0<forms[i.val].a :=by
    have one := (ready 0).2.1
    simp only [Nat.mul_zero,Nat.add_zero] at one
    omega
  have paid : Q P (value forms[i.val] z) :=fund _ (ready z)
  change 0<pool[i.val].a ∧ Q P (value pool[i.val] z)
  simpa only [pool,List.getElem_toArray] using And.intro ap paid
#print axioms eligible
#print axioms wallet
end CollatzConjecture.RayPackedForms

/-! The residual condition below is a closed Boolean equality. It is an explicit
input. No external evaluation is imported as a theorem. -/
namespace CollatzConjecture.RayPackedTarget
open RayComponentCore
open NativeUpperPathAPI (value Q)
open RayPackedForms (forms buyer Fit wallet)

def test (d : ℕ) : Bool := verify d (link buyer) (forms.map link)

theorem at_original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (certificate : test 47 = true) (z : ℕ)
    (fund : ∀ c, Fit (value buyer z) c → Q P c) :
    Q P (27023769890578+21134460321792*z) :=
  wallet_sound (forms:=forms) (b:=buyer) (depth:=47) inv
    (by decide +kernel) certificate (wallet z fund)

#print axioms at_original
end CollatzConjecture.RayPackedTarget

/-! Apply the established original-price theorem to the ordered book.
The two alternative graph conditions are both explicit. -/
namespace CollatzConjecture.RayPackedSupport
open AffineMergeChecker (Aff Cert checkRoot)
open Ray40ComponentSupports (Bray supports_of_cert)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
set_option maxRecDepth 65000
set_option maxHeartbeats 8000000

def asAff (f : NativeUpperPathAPI.Form) : Aff := ⟨f.a,f.s⟩
def H : List Aff := RayPackedForms.forms.map asAff

theorem length_H : H.length = 5135 := by
  rw [H,List.length_map,RayPackedForms.cardinality]

theorem price : ∀ h ∈ H, ∀ R,
    0<h.eval R ∧ h.eval R%9=1 ∧ old (h.eval R)<old (Bray.eval R) := by
  intro h mem R
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  exact Ray40HelperPrice.old_priced (t:=R) (c:=f.a+f.s*R) (RayPackedForms.eligible hf R)

theorem by_cert (cert : Cert) (hc : checkRoot H Bray cert = true) (R : ℕ) :
    Supports old (Bray.eval R) (old (Bray.eval R)) :=
  supports_of_cert old H cert hc price R

theorem by_test (hc : RayPackedTarget.test 47 = true) (R : ℕ) :
    Supports old (Bray.eval R) (old (Bray.eval R)) := by
  intro P inv below
  apply RayPackedTarget.at_original inv hc R
  intro c fit
  obtain ⟨pos,unit,lt⟩ := Ray40HelperPrice.old_priced (t:=R) (c:=c) fit
  exact below c pos unit lt
#print axioms length_H
#print axioms price
#print axioms by_cert
#print axioms by_test
end CollatzConjecture.RayPackedSupport
