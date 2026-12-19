import Collatz.Community.Ledger.OneFamilySparse5130Reduced
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
namespace CollatzConjecture.OneFamilySparse5130MinimalTrit
open OneFamilySparse5130
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

def tritIndex (u : ℕ) := 27300816305712+205891132094649*u

def helper0 (u : ℕ) := 8061790986436607+60798594969501696*u

theorem helper0_path (u : ℕ) :
    shortcutStep^[51] (helper0 u) = x (tritIndex u) := by
  have eqn : x (tritIndex u) = 14508773118324929800+109418989131512359209*u := by dsimp [x,tritIndex]; omega
  rw [eqn]
  exact row _ _ 51 _ _ u (by decide +kernel) (by decide +kernel)

def helper1 (u : ℕ) := 9554715243184127+72057594037927936*u

theorem helper1_path (u : ℕ) :
    shortcutStep^[56] (helper1 u) = 9*x (tritIndex u)-8 := by
  have eqn : 9*x (tritIndex u)-8 = 130578958064924368192+984770902183611232881*u := by dsimp [x,tritIndex]; omega
  rw [eqn]
  exact row _ _ 56 _ _ u (by decide +kernel) (by decide +kernel)


theorem trit_paid {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (below : TriplingAgreementBelowWith V P (B (tritIndex u))) : Q P (B (tritIndex u)) := by
  apply (original_iff inv _ below).mpr
  have fund : B (tritIndex u) ≤ V (B (tritIndex u)) := by unfold V rank; split <;> omega
  have c0 : 196609*helper0 u ≤ B (tritIndex u) := by unfold helper0 B tritIndex; omega
  have pay0 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (by unfold helper0; omega : 0 < helper0 u) (c0.trans fund)
  have label0 := move inv (h := 51) (j := 0) (helper0_path u)
  have c1 : 196609*helper1 u ≤ B (tritIndex u) := by unfold helper1 B tritIndex; omega
  have pay1 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (by unfold helper1; omega : 0 < helper1 u) (c1.trans fund)
  have label1 := move inv (h := 56) (j := 0) (helper1_path u)
  exact label1.symm.trans (pay1.trans (pay0.symm.trans label0))

theorem trit_jacobi_paid {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) {b : ℕ}
    (hit : HeightOneSparseJacobiOriginal.Accepts b 2201034618246626387290 (2^12*3^39))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨u,eqn⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 12 39).mp hit
  have rep : b = B (tritIndex u) := by unfold B tritIndex; omega
  rw [rep] at below ⊢
  exact trit_paid inv u below

end CollatzConjecture.OneFamilySparse5130MinimalTrit
#print axioms CollatzConjecture.OneFamilySparse5130MinimalTrit.helper0_path
#print axioms CollatzConjecture.OneFamilySparse5130MinimalTrit.helper1_path
#print axioms CollatzConjecture.OneFamilySparse5130MinimalTrit.trit_jacobi_paid
