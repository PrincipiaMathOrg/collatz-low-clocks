import Collatz.Community.Ledger.NativeSecondAtlas
import Collatz.Community.Ledger.NativeSecondPaths
namespace CollatzConjecture.NativeSecondRealization
open NativeSecondForms (forms pool buyer)
open NativeUpperPathAPI (Form value upper Wallet Q)
open NativeSecondStock (Ready)
open Row314StratifiedPrice (Floor)
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 65000
set_option maxHeartbeats 20000000

theorem eligible {f : Form} (m : f∈forms) : Ready f.a f.s :=by
  simp only [forms,List.mem_append,or_assoc] at m
  rcases m with m|m|m|m|m
  · exact NativeSecondStockBook.stock0 m
  · exact NativeSecondStockBook.stock1 m
  · exact NativeSecondStockBook.stock2 m
  · exact NativeSecondStockBook.stock3 m
  · exact NativeSecondStockBook.stock4 m

def Fit (b c : ℕ) : Prop :=
  Floor LowDonors c ∧ c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧ c<2^30*b

theorem all_z {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (z : ℕ)
    (fund : ∀ c,Fit (value buyer z) c→Q P c) : Q P (value buyer z) :=by
  have wallet : ∀ x,x=z→Wallet pool P x :=by
    intro x eq
    subst x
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
  have answer:=NativeSecondForest.all inv wallet z
  rw [Nat.one_mul,Nat.zero_add] at answer
  have pos : 0<buyer.a :=by decide +kernel
  simpa only [Q,NativeUpperPathAPI.upper_value pos] using answer rfl
#print axioms eligible
#print axioms all_z
end CollatzConjecture.NativeSecondRealization
