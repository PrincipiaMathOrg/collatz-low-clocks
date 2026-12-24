import Collatz.Community.Ledger.TernaryDonorPurchase
import Collatz.Community.Ledger.TernaryDonorPhases
import Collatz.Community.Ledger.MixedPredecessorGuard
namespace CollatzConjecture.TernaryDonorGuard
open Function Finset TriplingNineStackedThree EvenCoverActualParent TernaryDonorWords
open IndependentParentFrontier (Q)
open MixedNamedEvenHelper (a B)
open private cases_strip from Collatz.Community.Ledger.TernaryDonorWords
set_option maxHeartbeats 2400000

def covered (b : ℕ) : Bool := strips.any fun s => decide (b%s.span=s.base)

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (below : TriplingAgreementBelowWith W P b) (hit : covered b=true) : Q P b := by
  obtain ⟨s,mem,e⟩:=List.any_eq_true.mp hit
  have mod : b%s.span=s.base:=of_decide_eq_true e
  let i:=b/s.span
  have form : b=source s i := by
    unfold source;rw [←mod];exact (Nat.mod_add_div ..).symm
  rw [form] at below ⊢
  exact TernaryDonorPurchase.pay mem i inv below

theorem hit_strip {s : Strip} (mem : s∈strips) (i : ℕ) : covered (source s i)=true := by
  apply List.any_eq_true.mpr
  refine ⟨s,mem,decide_eq_true ?_⟩
  have lim : s.base<s.span := by
    rcases cases_strip mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  unfold source;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lim]

def root (b : ℕ) := MixedPredecessorGuard.root b || covered b
def frontier := ReverseTypedFrontier.guarded root

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) := by
  apply ReverseTypedFrontier.guarded_criterion inv root
  intro b bot below yes
  rcases Bool.or_eq_true_iff.mp yes with old|fresh
  · rcases Bool.or_eq_true_iff.mp old with prior|ter
    · exact ExactEvenGateCriterion.paid inv bot below prior
    exact CommonPredecessorWallet.sound inv bot below ter
  exact pay inv below fresh

theorem subset (b : ℕ) : frontier b ⊆ MixedPredecessorGuard.frontier b := by
  by_cases h : covered b=true
  · simp [frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,root,h]
  simp [frontier,MixedPredecessorGuard.frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,root,h]

theorem empty_strip {s : Strip} (mem : s∈strips) (i : ℕ) : frontier (source s i)=∅ := by
  simp [frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,root,hit_strip mem]

theorem empty_mixed {s : Strip} (mem : s∈strips) {t : ℕ} (p : t%s.modulus=s.phase) :
    frontier (B t)=∅ := by
  have row : B t%288=244 := by
    have f:=MixedPhysicalMember.chart t;unfold HeightThreeNormalForm.source at f;omega
  obtain ⟨i,eq⟩:=TernaryDonorPhases.mixed mem p row
  rw [eq];exact empty_strip mem i

private theorem oldCap {t : ℕ} (p : t%27=25) :
    ReverseTypedFrontier.size (B t)=IndependentParentEndpoints.cap (B t) := by
  have limit : 4 ≤ IndependentParentEndpoints.horizon (B t) := by unfold IndependentParentEndpoints.horizon;omega
  have small:=IndependentParentEndpoints.minimal (9*B t-1) _ 4 limit
  unfold ReverseTypedFrontier.size ReverseTypedFrontier.upper IndependentParentEndpoints.cap
  rw [TernaryDonorPhases.missing_words p,min_eq_left small]

/-- An actual unpaid 2026 callback survives the preceding full guard; the
single row303 comparison removes it together with every other callback. -/
theorem gain (u : ℕ) :
    let t:=106+297*u
    frontier (B t)=∅ ∧ ReverseTypedFrontier.witness t∈MixedPredecessorGuard.frontier (B t) := by
  let t:=106+297*u
  have phase : t%27=25 := by dsimp [t];omega
  have eleven : t%11=7 := by dsimp [t];omega
  have empty:=empty_mixed (s:=primary) primary_mem (t:=t) (by exact phase)
  have no : CommonPredecessorWallet.hit (B t)=false := decide_eq_false (TernaryDonorPhases.missing_ternary phase)
  have guard : MixedPredecessorGuard.root (B t)=false := by
    simp [MixedPredecessorGuard.root,MixedPredecessorGuard.old_false eleven,no]
  have old:=ReverseTypedFrontier.old t
  refine ⟨empty,?_⟩
  change ReverseTypedFrontier.witness t∈MixedPredecessorGuard.frontier (B t)
  simpa [MixedPredecessorGuard.frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,
    BoundedRepresentativePurchase.cut,IndependentTypedFrontier.frontier,IndependentParentFrontier.frontier,
    guard,oldCap phase] using old

/-- Preserve any newer root receipts and any newer pointwise callback
purchases while taking the shorter positive-representative interval. -/
def combined (F : IndependentParentFrontier.Menu) (previous : ℕ→Bool) :=
  BoundedRepresentativePurchase.guarded (fun b => previous b || root b) F ReverseTypedFrontier.size

theorem combined_criterion {F : IndependentParentFrontier.Menu}
    (receipts : IndependentParentFrontier.Refines ScaledResidualRecursion.frontier F)
    {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (previous : ℕ→Bool)
    (old : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → previous b=true → Q P b) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈combined F previous b,Q P d) := by
  apply BoundedRepresentativePurchase.criterion receipts (fun b _ => ReverseTypedFrontier.short b)
    ReverseTypedFrontier.supports inv
  intro b bot below hit
  rcases Bool.or_eq_true_iff.mp hit with yes|yes
  · exact old b bot below yes
  rcases Bool.or_eq_true_iff.mp yes with earlier|fresh
  · rcases Bool.or_eq_true_iff.mp earlier with exactGate|ternary
    · exact ExactEvenGateCriterion.paid inv bot below exactGate
    exact CommonPredecessorWallet.sound inv bot below ternary
  exact pay inv below fresh

theorem combined_empty {s : Strip} (mem : s∈strips) (i : ℕ)
    (F : IndependentParentFrontier.Menu) (previous : ℕ→Bool) : combined F previous (source s i)=∅ := by
  simp [combined,BoundedRepresentativePurchase.guarded,root,hit_strip mem]

#print axioms combined_criterion
#print axioms combined_empty
#print axioms pay
#print axioms criterion
#print axioms empty_mixed
#print axioms gain
end CollatzConjecture.TernaryDonorGuard
