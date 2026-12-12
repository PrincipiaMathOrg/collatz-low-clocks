import Collatz.Community.Ledger.MixedCurrentParentUnion
namespace CollatzConjecture.MixedCurrentStrict
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open MixedNamedEvenHelper (a B c)
open MixedSecondTrajectory (d m)
open private progression from Collatz.Community.Ledger.EightGateOuterPurchase
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem unrelated (s : ℕ) :
    CommonPredecessorWallet.hit (B (9*s))=false ∧ TernaryDonorGuard.covered (B (9*s))=false := by
  have power : (2:ℕ)^(a (9*s))%81=22 := by
    induction s with
    | zero => decide +kernel
    | succ s ih =>
      rw [show a (9*(s+1))=a (9*s)+54 by unfold a;omega,pow_add,Nat.mul_mod,ih]
      decide +kernel
  have big:=Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 4 ≤ a (9*s) by unfold a;omega)
  have phase : B (9*s)%81=10 := by unfold B;omega
  constructor
  · apply Bool.eq_false_iff.mpr
    intro yes
    have dvd : 3^171 ∣ 32*B (9*s)-5 := of_decide_eq_true yes
    have sub:=(by decide +kernel : (81:ℕ)∣3^171).trans dvd
    have u:=MixedGuardedParentPurchase.anchor s
    have off:=Nat.mod_eq_zero_of_dvd sub
    omega
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨w,mem,ok⟩:=List.any_eq_true.mp yes
  have mismatch : TernaryDonorWords.strips.all (fun z=>decide (81∣z.span ∧ z.base%81≠10))=true := by decide +kernel
  obtain ⟨dv,ne⟩:=of_decide_eq_true (List.all_eq_true.mp mismatch w mem)
  apply ne
  have eq : B (9*s)%w.span=w.base := of_decide_eq_true ok
  rw [←eq,Nat.mod_mod_of_dvd _ dv];exact phase

theorem remaining {n b : ℕ} (member : n∈SingleBottomPrice.frontier b) (row : n%3456≠298) :
    n∈MixedCurrentParentUnion.callbacks b := by
  apply mem_filter.mpr
  constructor
  · apply mem_filter.mpr
    refine ⟨member,?_⟩
    intro h
    obtain ⟨_,eq,_⟩:=h
    exact row (eq ▸ progression _)
  intro h
  obtain ⟨_,eq,_⟩:=h
  exact row (eq ▸ progression _)

theorem physical (t : ℕ) (late : 20≤t) :
    let j:=7+11*t
    d j∈BoundedRepresentativePurchase.cut MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size (B j) := by
  let j:=7+11*t
  change d j∈BoundedRepresentativePurchase.cut MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size (B j)
  have sh:=MixedForwardWall.shape t
  change CommonRankMixedCentre.B t=B j at sh
  have h:=MixedGuardedParentPurchase.survivor t late
  have no:=MixedForwardWall.rejected t late
  rw [sh] at h no
  change d j∈IndependentRootGuard.guarded ExactEvenGateCriterion.accepts SingleBottomPrice.frontier (B j) at h
  simp only [IndependentRootGuard.guarded,no,Bool.false_eq_true,ite_false] at h
  have mem:=(mem_filter.mp h).1
  have row:=MixedSecondPhysical.phase j
  obtain ⟨i,li,eq⟩:=IndependentParentEndpoints.attains (B j) (IndependentParentEndpoints.horizon (B j))
  have room:=(MixedForwardWall.bounds t).2.1
  rw [sh] at room
  have stub:=(CommonRankMixedCentre.stubborn t i (li.trans room)).1
  rw [sh,eq] at stub
  have low : IndependentParentEndpoints.least (B j) (IndependentParentEndpoints.horizon (B j))≤
      ReverseTypedFrontier.size (B j) := le_max_left .. 
  have eqn : B j=2*2^(m j)-12 := by unfold B;rw [show a j=m j+1 by unfold a m;omega,pow_succ];omega
  have big:=Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 16 ≤ m j by unfold m;omega)
  refine mem_filter.mpr ⟨remaining mem (by omega),?_⟩
  change d j<196609*ReverseTypedFrontier.size (B j);unfold d;omega

/-- The same concrete 2026 member survives all independent ordinary and reverse
caps, both earlier named receipts, the common predecessor, and the six donor strips.
The two-donor original parent receipt empties the whole menu. -/
theorem emptied (u : ℕ) :
    let b:=B (9*MixedOriginalWallPurchase.index u)
    (BoundedRepresentativePurchase.guarded TernaryDonorGuard.root MixedCurrentParentUnion.callbacks
      ReverseTypedFrontier.size b).Nonempty ∧ MixedCurrentParentUnion.frontier b=∅ := by
  let s:=MixedOriginalWallPurchase.index u
  let t:=ActualMixedParentClosure.oldIndex u
  have late : 20≤t := by unfold t ActualMixedParentClosure.oldIndex;omega
  have sh : B (9*s)=CommonRankMixedCentre.B t :=
    (ActualMixedParentClosure.original u).1.trans (MixedLateSquare.origin _).2
  have same : 9*s=7+11*t := by unfold s t MixedOriginalWallPurchase.index ActualMixedParentClosure.oldIndex;omega
  have guardOff:=MixedForwardWall.rejected t late
  rw [←sh] at guardOff
  obtain ⟨noInverse,noStrips⟩:=unrelated s
  have previous : TernaryDonorGuard.root (B (9*s))=false := by
    simp only [TernaryDonorGuard.root,MixedPredecessorGuard.root,guardOff,noInverse,noStrips,Bool.false_or]
  change (BoundedRepresentativePurchase.guarded _ _ _ (B (9*s))).Nonempty ∧ MixedCurrentParentUnion.frontier (B (9*s))=∅
  constructor
  · simp only [BoundedRepresentativePurchase.guarded,previous,Bool.false_eq_true,ite_false]
    rw [same];exact ⟨_,physical t late⟩
  have orig : OriginalPaidCallers.bought (B (9*s))=true := MixedGuardedParentPurchase.old_paid u
  simp [MixedCurrentParentUnion.frontier,BoundedRepresentativePurchase.guarded,MixedCurrentParentUnion.root,orig]

#print axioms unrelated
#print axioms physical
#print axioms emptied
end CollatzConjecture.MixedCurrentStrict
