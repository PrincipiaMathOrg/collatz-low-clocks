import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparse18777Trit
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def buyer (u : ℕ) := 1613641895138763658+1752976676930715648*u
def helper0 (u : ℕ) := 8096938425343+8796093022208*u
def helper1 (u : ℕ) := 6831791796383+7421703487488*u

theorem helper0_path (u : ℕ) :
    shortcutStep^[43] (helper0 u) = 21058438037153+22876792454961*u := by
  exact row _ _ 43 _ _ u (by decide +kernel) (by decide +kernel)

theorem helper1_path (u : ℕ) :
    shortcutStep^[38] (helper1 u) = 63175314111461+68630377364883*u := by
  exact row _ _ 38 _ _ u (by decide +kernel) (by decide +kernel)

theorem paid {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer u)) : Q P (buyer u) := by
  have lower : shortcutStep^[40] (buyer u) = 63175314111461+68630377364883*u := by
    exact row _ _ 40 _ _ u (by decide +kernel) (by decide +kernel)
  have upper : shortcutStep^[40] (9*buyer u-1) = 21058438037153+22876792454961*u := by
    have eq : 9*buyer u-1=14522777056248872921+15776790092376440832*u := by dsimp [buyer]; omega
    rw [eq]
    exact row _ _ 40 _ _ u (by decide +kernel) (by decide +kernel)
  have fund : buyer u ≤ V (buyer u) := by unfold V rank; split <;> omega
  have c0 : 196609*helper0 u ≤ buyer u := by unfold helper0 buyer; omega
  have p0 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (by unfold helper0; omega : 0<helper0 u) (c0.trans fund)
  have link0 := move inv (h := 43) (j := 0) (helper0_path u)
  have c1 : 196609*helper1 u ≤ buyer u := by unfold helper1 buyer; omega
  have p1 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (by unfold helper1; omega : 0<helper1 u) (c1.trans fund)
  have link1 := move inv (h := 38) (j := 0) (helper1_path u)
  have left := move inv (h := 40) (j := 0) lower
  have right := move inv (h := 40) (j := 0) upper
  exact left.trans (link1.symm.trans (p1.trans (p0.symm.trans (link0.trans right.symm))))

theorem original_jacobi_paid {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) {b : ℕ}
    (hit : HeightOneSparseJacobiOriginal.Accepts b 1613641895138763658 (2^40*3^13))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨u,h⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 40 13).mp hit
  have he : b=buyer u := by unfold buyer; omega
  rw [he] at below ⊢
  exact paid inv u below

end CollatzConjecture.OneFamilySparse18777Trit

#print axioms CollatzConjecture.OneFamilySparse18777Trit.helper0_path
#print axioms CollatzConjecture.OneFamilySparse18777Trit.helper1_path
#print axioms CollatzConjecture.OneFamilySparse18777Trit.original_jacobi_paid
