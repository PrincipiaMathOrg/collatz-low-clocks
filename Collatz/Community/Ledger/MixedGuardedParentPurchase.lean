import Collatz.Community.Ledger.MixedForwardWall
import Collatz.Community.Ledger.MixedAllElevenPurchase
import Collatz.Community.Ledger.IndependentTypedFrontier
namespace CollatzConjecture.MixedGuardedParentPurchase
open Finset Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open MixedNamedEvenHelper (B a)
open MixedSecondTrajectory (d m)
open private size_fails from Collatz.Community.Ledger.IndependentParentStrict
set_option maxRecDepth 36000
set_option maxHeartbeats 2000000

/-- The specific second physical callback stays after the independently optimal
forward cap, the direct exact-clock test, and all the typed callback receipts. -/
theorem survivor (t : ℕ) (late : 20≤t) :
    d (7+11*t)∈IndependentTypedFrontier.guarded (CommonRankMixedCentre.B t) := by
  let j:=7+11*t
  have shape:=MixedForwardWall.shape t
  change CommonRankMixedCentre.B t=B j at shape
  obtain ⟨bot,_,floor⟩:=MixedForwardWall.bounds t
  have reject:=MixedForwardWall.rejected t late
  rw [shape] at bot floor reject ⊢
  change d j∈IndependentRootGuard.guarded ExactEvenGateCriterion.accepts SingleBottomPrice.frontier (B j)
  simp only [IndependentRootGuard.guarded,reject,Bool.false_eq_true,ite_false]
  have eqn : B j=2*2^(m j)-12 := by
    unfold B;rw [show a j=m j+1 by unfold a m;omega,pow_succ];omega
  have big:=Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 16 ≤ m j by unfold m;omega)
  have small : d j<196609*IndependentParentEndpoints.cap (B j) := by unfold d;omega
  have top:=IndependentParentFrontier.cap_le_top bot
  have row:=MixedSecondPhysical.phase j
  obtain ⟨_,_,h1,h2⟩:=MixedSecondPhysical.ascending j
  have mem:=MixedPhysicalMember.membership (by omega : d j%288=10)
    (show d j<196609*ScaledOuterTrajectories.top (B j) by omega)
    (h1.trans h2).le (MixedSecondPhysical.paid_false j)
  exact mem_filter.mpr ⟨IndependentTypedFrontier.keep _ _ (mem_filter.mpr ⟨mem.2,size_fails j⟩) (by omega),small⟩

def root (b : ℕ) := (ExactEvenGateCriterion.accepts b || OriginalPaidCallers.bought b) || MixedAllElevenPurchase.covered b
def guarded := IndependentRootGuard.guarded root SingleBottomPrice.frontier

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈guarded b,Q P d) := by
  apply IndependentRootGuard.criterion IndependentTypedFrontier.receipts inv
  intro b bot below ok
  rcases Bool.or_eq_true_iff.mp ok with prior|last
  · rcases Bool.or_eq_true_iff.mp prior with exactHit|bought
    · exact ExactEvenGateCriterion.paid inv bot below exactHit
    rcases OriginalPaidCallers.recognize bought with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact ActualMixedParentClosure.closes inv u below
    exact MixedAlternativePurchase.closes inv u below
  exact MixedAllElevenPurchase.pay inv last below

theorem old_paid (u : ℕ) : OriginalPaidCallers.bought (B (9*MixedOriginalWallPurchase.index u))=true := by
  let i:=9*MixedOriginalWallPurchase.index u
  have big:=Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 4≤a i by unfold a;omega)
  have eqn : B i+12=2^(a i) := by unfold B;omega
  change OriginalPaidCallers.bought (B i)=true
  unfold OriginalPaidCallers.bought
  simp only [eqn,Nat.log2_two_pow]
  apply decide_eq_true
  exact ⟨by trivial,Or.inl (by unfold i a MixedOriginalWallPurchase.index;omega)⟩

theorem emptied (u : ℕ) :
    let b:=B (9*MixedOriginalWallPurchase.index u)
    (IndependentTypedFrontier.guarded b).Nonempty ∧ guarded b=∅ := by
  dsimp only
  have wall:=(ActualMixedParentClosure.original u).1.trans (MixedLateSquare.origin _).2
  constructor
  · rw [wall]
    exact ⟨_,survivor _ (by unfold ActualMixedParentClosure.oldIndex;omega)⟩
  unfold guarded IndependentRootGuard.guarded root
  simp [old_paid u]

/-- Uniform separation from the long shared positive inverse anchor. -/
theorem anchor (s : ℕ) : (32*B (9*s)-5)%81=72 := by
  have phase : (2:ℕ)^(a (9*s))%81=22 := by
    induction s with
    | zero => decide +kernel
    | succ s ih =>
      rw [show a (9*(s+1))=a (9*s)+54 by unfold a;omega,pow_add,Nat.mul_mod,ih]
      decide +kernel
  have big:=Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 4≤a (9*s) by unfold a;omega)
  unfold B;omega

#print axioms criterion
#print axioms emptied
#print axioms anchor
end CollatzConjecture.MixedGuardedParentPurchase
