import Collatz.Community.Ledger.Row314PairedLabelCuts

namespace CollatzConjecture.Row314PairedLabelCutsClient
open Row314PairedLabelCuts
open Row314InvariantMixedPath (ThreeCandidate SparseCandidate)
open Row314CriticalOriginal (old)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q parent)

/-- All four quantities are bounded at a fixed prefix. The exact Sparse issuing
source and both original price windows are retained. -/
structure Candidate (N H m x s d : ℕ) : Prop where
  positive : 1 < m
  bound : m ≤ N
  odd : m % 2 = 1
  low : ThreeCandidate m x
  high : SparseCandidate H m d
  ps : 0 < s
  live : S s
  fourth : Residual4 s
  rank : V s = s
  near : m ≤ 4*s-1
  size : s < 196609*m
  order : s ≤ d
  other : old x < old s
  strict : old x < old d

def Passed (N H : ℕ) := ∀ m x s d, Candidate N H m x s d →
    ∀ u v w, Crosses m x s d u v w

theorem prefix_iff (N H : ℕ) :
    Passed N H ↔ ∀ n, 0 < n → n ≤ N → ReachesOne n := by
  constructor
  · intro checked n pn upto
    classical
    by_contra missing
    have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
    have diff : ¬(ReachesOne n ↔ ReachesOne 1) := fun e => missing (e.mpr ⟨0,rfl⟩)
    obtain ⟨x,s,m,p,first,mn,odd,price,upper,scap,supper,r,mem,t,src,noDrop,
      pd,sd,rd,rank,strict,order,cap,sharp,bad,du,_⟩ :=
      Row314InvariantMinimaClient.witnesses inv pn diff
    have pm : 1 < m := by
      by_contra! h
      have pos := first.1
      have eqn : m = 1 := by omega
      exact first.2.1 (eqn ▸ Iff.rfl)
    have can : Candidate N H m x s (parent r t) :=
      ⟨pm,mn.trans upto,odd,⟨p.three.fail.1,p.raw,Row314InvariantMinima.three_floor p,upper,price⟩,
       ⟨pd,sd,rd,rank,du,cap,sharp,r,mem,t,src,rfl,noDrop H⟩,
       p.sparse.fail.1,p.live,p.fourth,p.physical,supper,scap,order,p.strictThree,strict⟩
    have opposite : Disagrees m x s (parent r t) :=
      ⟨ReachesOne,inv,first,Row314InvariantMinima.below p.three,Row314InvariantMinima.below p.sparse,
        p.three.fail.2.2,p.sparse.fail.2.2,bad⟩
    obtain ⟨u,v,w,miss⟩ := (cut_iff first.1).mp opposite
    exact miss (checked _ _ _ _ can u v w)
  · intro roots m x s d can u v w
    obtain ⟨i,hit⟩ := (reachesOne_iff_shortcut m).mp
      (roots _ (Nat.zero_lt_of_lt can.positive) can.bound)
    exact smaller_contact (y := 1) (j := 0) (by decide) can.positive hit u v w

theorem original_interfaces (H : ℕ) :
    (∀ N, Passed N H) ↔ Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
      OneFamilyResidual.StepOn Residual4 := by
  constructor
  · intro allCheck
    have roots (n : ℕ) (pn : 0 < n) := (prefix_iff n H).mp (allCheck n) n pn le_rfl
    apply Row314CoupledMinimaClient.either_tied_payer
    intro x s p _ _
    exact Or.inr ⟨fun _ => roots (9*s-1) (by have := p.sparse.fail.1; omega),
      fun _ => roots s p.sparse.fail.1⟩
  · rintro ⟨_,step⟩ N
    apply (prefix_iff N H).mpr
    intro n pn _
    by_contra missing
    obtain ⟨x,s,p⟩ := Row314CoupledMinima.witnesses pn missing
    exact p.sparse.fail.2.2 (step ReachesOne OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
      s p.sparse.fail.1 p.live p.fourth (Row314CoupledMinima.below p.sparse))

#print axioms prefix_iff
#print axioms original_interfaces
end CollatzConjecture.Row314PairedLabelCutsClient
