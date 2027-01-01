import Collatz.Community.Ledger.WalletCutBuyer
import Collatz.Community.Ledger.RayPackedTarget
import Collatz.Community.Ledger.Row314CertifiedBudgetRank
namespace CollatzConjecture.WalletOriginalCutCriterion
open WalletCutBuyer (Family Edges)
open RayPackedForms (buyer forms)
open RayComponentCore (link)
open NativeUpperPathAPI (Form value)
open Row314CertifiedBudgetRank (Supports)
open Row314PrepaidFrontier (old)

def Good (b : Form) (H : List Form) :=Family (link b).1 (link b).2 (Edges (H.map link)) id

theorem rank {W : ℕ→ℕ} {b : Form} (pos : 0<b.a) {H : List Form} (g : Good b H)
    (price : ∀ f∈H,∀ t,0<value f t ∧ value f t%9=1 ∧ W (value f t)<W (value b t))
    (t : ℕ) : Supports W (value b t) (W (value b t)) :=by
  intro P inv low
  have hp (f : Form) (mem : f∈H) : 0<f.a :=by simpa [value] using (price f mem 0).1
  apply WalletCutBuyer.original_comparisons b H pos hp g inv t
  intro f mem
  obtain ⟨ok,unit,cheap⟩:=price f mem t
  exact low _ ok unit cheap

theorem original {H : List Form} (inside : ∀ f∈H,f∈forms) (g : Good buyer H) (t : ℕ) :
    Supports old (value buyer t) (old (value buyer t)) :=by
  refine rank (by decide +kernel) g ?_ t
  intro f hf R
  exact Ray40HelperPrice.old_priced (t:=R) (c:=value f R) (RayPackedForms.eligible (inside f hf) R)
#print axioms rank
#print axioms original
end CollatzConjecture.WalletOriginalCutCriterion
