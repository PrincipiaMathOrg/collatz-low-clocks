import Collatz.Community.Ledger.TernaryBothEvenFrontier
namespace CollatzConjecture.TernaryOriginal35Purchase
open Finset TriplingNineStackedThree EvenCoverActualParent IndependentParentFrontier
open PositiveReversalCells
open FundedParentGeometry (outer height)
open TernaryReversal36Address (K)
open private cycle reduce from Collatz.Community.Ledger.TernaryReversal36Address
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
set_option exponentiation.threshold 1200
def M := 847288609443
def cell : Cell := ⟨(62549774974,M),(22828992283,309237645312),35⟩
theorem checked : good cell=true := by decide +kernel
def fits (b : ℕ) := decide (b%M=62549774974)
theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (b : ℕ) (bot : Bottom b)
    (below : TriplingAgreementBelowWith W P b) (hit : fits b=true) : Q P b := by
  have addr:=decompose (w:=cell) (of_decide_eq_true hit)
  rw [←addr]
  apply discharge checked _ inv
  intro c pos row unit cash
  apply below _ pos unit
  rw [MersenneAdjacentPrice.exact_fee row]
  rw [addr] at cash
  exact cash.trans_le (ScaledOuterWallet.floor bot)
def sub (u : ℕ) := 37001380+43046721*u
def idx (u : ℕ) := 81*sub u
theorem phase (u : ℕ) : fits (outer (idx u))=true := by
  let z:=K*2^300*2^height (idx u)
  have e : 300+height (idx u)=161844036906+188286357654*u := by unfold height idx sub;omega
  have eq : z=K*2^161844036906*(2^188286357654)^u := by
    dsimp only [z];rw [Nat.mul_assoc,←pow_add,e,pow_add,pow_mul,Nat.mul_assoc]
  have initial : (K*2^161844036906)%M=62549775075 := reduce _ _ _ _ (by decide +kernel)
  have step : (62549775075*2^188286357654)%M=62549775075 := reduce _ _ _ _ (by decide +kernel)
  have ph : z%M=62549775075 := by rw [eq];exact cycle _ _ _ _ initial step u
  apply decide_eq_true
  change (z-101)%M=62549774974
  clear_value z
  clear * - ph
  have tot:=Nat.mod_add_div z M
  unfold M at *;omega

def covers (b : ℕ) := TernaryReversal36Frontier.covers b || (PureOriginalGuard.covered b || (TernaryEvenDonorBook.covers b || (TernaryRow82Book.covers b || fits b)))
def frontier := TernaryReversal33Frontier.frontierOf covers

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  TernaryBothEvenFrontier.extend inv fits (fun b bot below h=>pay inv b bot below h)

theorem gain (u : ℕ) :
    (∃ w∈TernaryBothEvenFrontier.frontier (outer (idx u)),outer (idx u)≤w ∧
      w<2*outer (idx u)+1430 ∧ w%3456=2026) ∧ frontier (outer (idx u))=∅ := by
  refine ⟨TernaryBothEvenFrontier.remaining (sub u),?_⟩
  simp [frontier,TernaryReversal33Frontier.frontierOf,covers,phase]
theorem cofinal (N : ℕ) : ∃ b,N<b ∧ (TernaryBothEvenFrontier.frontier b).Nonempty ∧ frontier b=∅ := by
  have large:=(TernaryReversal33Strict.growth (idx N)).2
  have gt : N<outer (idx N) := by unfold idx sub at large ⊢;omega
  obtain ⟨⟨w,keep,_⟩,empty⟩:=gain N
  exact ⟨outer (idx N),gt,⟨w,keep⟩,empty⟩
#print axioms pay
#print axioms phase
#print axioms criterion
#print axioms gain
#print axioms cofinal
end CollatzConjecture.TernaryOriginal35Purchase
