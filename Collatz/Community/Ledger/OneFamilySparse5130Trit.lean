import Collatz.Community.Ledger.OneFamilySparse5130Reduced
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
namespace CollatzConjecture.OneFamilySparse5130
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

def tritIndex (u : ℕ) := 1081516315337306482845038315960372727751149876181995168807446+1310020508637620352391208095712502073964245732475093456566329*u

def helper0 (u : ℕ) := 398757516704546535384554395860728718599671701333231083745968127+483007530675524645371699051733276941570223080900798705934794752*u

theorem helper0_path (u : ℕ) :
    shortcutStep^[64] (helper0 u) = x (tritIndex u) := by
  have eqn : x (tritIndex u) = 574762112139173494549650007672296442808798841348035694506198948494+696198609130885597695136021593547814689632716312296141651066450089*u := by dsimp [x,tritIndex]; omega
  rw [eqn]
  exact row _ _ 64 _ _ u (by decide +kernel) (by decide +kernel)

def helper1 (u : ℕ) := 339620642190469481297504332224851700643935570391782057756852223+411376139330301510538742295639337626245683966408394965837152256*u

theorem helper1_path (u : ℕ) :
    shortcutStep^[208] (helper1 u) = 9*x (tritIndex u)-8 := by
  have eqn : 9*x (tritIndex u)-8 = 5172859009252561450946850069050667985279189572132321250555790536438+6265787482177970379256224194341930332206694446810665274859598050801*u := by dsimp [x,tritIndex]; omega
  rw [eqn]
  exact row _ _ 208 _ _ u (by decide +kernel) (by decide +kernel)


theorem trit_paid {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (below : TriplingAgreementBelowWith V P (B (tritIndex u))) : Q P (B (tritIndex u)) := by
  apply (original_iff inv _ below).mpr
  have fund : B (tritIndex u) ≤ V (B (tritIndex u)) := by unfold V rank; split <;> omega
  have c0 : 196609*helper0 u ≤ B (tritIndex u) := by unfold helper0 B tritIndex; omega
  have pay0 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (by unfold helper0; omega : 0 < helper0 u) (c0.trans fund)
  have label0 := move inv (h := 64) (j := 0) (helper0_path u)
  have c1 : 196609*helper1 u ≤ B (tritIndex u) := by unfold helper1 B tritIndex; omega
  have pay1 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (by unfold helper1; omega : 0 < helper1 u) (c1.trans fund)
  have label1 := move inv (h := 208) (j := 0) (helper1_path u)
  exact label1.symm.trans (pay1.trans (pay0.symm.trans label0))

theorem trit_jacobi_paid {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) {b : ℕ}
    (hit : HeightOneSparseJacobiOriginal.Accepts b 87193541160076097543532090052804675175734816820798303877681144186202 (2^12*3^135))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨u,eqn⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 12 135).mp hit
  have rep : b = B (tritIndex u) := by unfold B tritIndex; omega
  rw [rep] at below ⊢
  exact trit_paid inv u below

end CollatzConjecture.OneFamilySparse5130
#print axioms CollatzConjecture.OneFamilySparse5130.helper0_path
#print axioms CollatzConjecture.OneFamilySparse5130.helper1_path
#print axioms CollatzConjecture.OneFamilySparse5130.trit_jacobi_paid
