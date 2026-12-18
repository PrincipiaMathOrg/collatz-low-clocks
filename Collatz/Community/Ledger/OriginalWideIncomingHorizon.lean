import Collatz.Community.Ledger.OriginalWideRowZeroIncoming
import Collatz.Community.Ledger.OriginalRowZeroOddTowerClock
import Collatz.Community.Ledger.OriginalWideRowZeroLateClock
import Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
import Collatz.Community.Ledger.OriginalFiniteGateReduction

/-! # Smaller incoming trajectories across a live source's entire bit horizon

On each sufficiently large published wide block, every smaller positive
ordinary source meeting the row-zero trajectory inside its bit horizon
uses a linearly growing number of odd steps. A source using fewer than
10m odd steps can only enter after the parent's horizon by a further
324m+7 clocks. Both conclusions permit arbitrary incoming path heights.
-/
namespace CollatzConjecture.OriginalWideIncomingHorizon

open Function WidePaidProgression WidePaidInfinitude
open WidePaidEnumeration (term count member_iff parent_gt_parameter)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OriginalWideRowZeroIncoming (Source)
open OriginalFiniteGateReduction (paperGates tip original)
open OriginalSinglePairReduction (upper)
local notation "T" => shortcutStep

structure ClockBound (B m : ℕ) : Prop where
  inside : ∀ {p t j : ℕ}, 0<p → p<4*B-1 → t≤(4*B-1).size →
    T^[j] p=T^[t] (4*B-1) →
      10*m ≤ shortcutOddCount j p ∧ (4*B-1).size<126*shortcutOddCount j p
  low_cost : ∀ {p t j : ℕ}, 0<p → p<4*B-1 → T^[j] p=T^[t] (4*B-1) →
    shortcutOddCount j p<10*m → (4*B-1).size+324*m+7<t

/-- The early estimate comes from the rational-center tower. Beyond the
tower crest the competing growth rates give a second estimate. -/
theorem block {m t : ℕ} (hm : 4≤ m) (ht : t<count m) : ClockBound (parent m (term m t)) m := by
  let w:=term m t
  let k:=index m w
  let B:=parent m w
  have profile : B=10+288*k := rfl
  obtain ⟨_,cap,ph⟩ := (member_iff hm).mpr ⟨t,ht,rfl⟩
  change w<2^(250*m+1) at cap
  change Phase m w at ph
  obtain ⟨eqn,address⟩:=WidePaidProgression.address (by omega : 1≤ m) ph
  have row : 77+2187*k=2^(1000*m)*w := eqn.symm
  have raw : 4*B-1=39+1152*k := by omega
  have phase : 6*B-1 ≡ 32 [MOD 3^((10*m-2)+2)] := by
    rw [Nat.sub_add_cancel (by omega : 2≤10*m)]
    exact address
  have early {p a j : ℕ} (pos : 0<p) (small : p<4*B-1) (initial : a≤7+1000*m)
      (hit : T^[j] p=T^[a] (4*B-1)) : 10*m ≤ shortcutOddCount j p := by
    obtain ⟨_,cost⟩:=OriginalRowZeroOddTowerClock.wide_bounds profile row phase pos small initial hit
    omega
  change ClockBound B m
  constructor
  · intro p a j pos small clock hit
    have bound : 10*m ≤ shortcutOddCount j p := by
      by_cases initial : a≤7+1000*m
      · exact early pos small initial hit
      · rw [raw] at small clock hit
        have late := OriginalWideRowZeroLateClock.wide_horizon (by omega : 1≤ m) cap row small
          (by omega) clock hit
        omega
    have width:=OriginalWideRowZeroLateClock.source_size row cap
    rw [←raw] at width
    exact ⟨bound,by omega⟩
  · intro p a j pos small hit budget
    have later : 7+1000*m≤a := by
      by_contra! impossible
      exact budget.not_ge (early pos small impossible.le hit)
    rw [raw] at small hit ⊢
    have time:=OriginalWideRowZeroLateClock.beyond_size (by omega : 1≤ m) cap row small later hit
    omega

/-- This statement applies to every residual member counted by
WidePaidSeparation in a whole block. -/
theorem every_miss {m B : ℕ} (hm : 13≤ m) (member : B∈paidMisses m) :
    S B ∧ Residual4 B ∧ Source B m ∧ ClockBound B m := by
  classical
  obtain ⟨sp,res,src,_⟩:=OriginalWideRowZeroIncoming.every_miss hm member
  have pop : B∈population m := (Finset.mem_filter.mp member).1
  obtain ⟨t,ht,eqn⟩:=Finset.mem_image.mp pop
  have bound:=block (by omega : 4≤ m) (Finset.mem_range.mp ht)
  rw [eqn] at bound
  exact ⟨sp,res,src,bound⟩

/-- Any endpoint that can precede the last ordinary meeting in a finite
certificate of original, strictly cheaper gate crossings. -/
def GateEnd (B p : ℕ) : Prop := p=B ∨ ∃ c∈paperGates B, ∃ side, p=tip original side c

private theorem gate_source {B p : ℕ} (large : 6≤B) (sparse : S B) (endpt : GateEnd B p) :
    ∃ q d : ℕ, 0<q ∧ q<4*B-1 ∧ d≤2 ∧ T^[d] q=p := by
  rcases endpt with rfl|⟨c,mem,side,rfl⟩
  · exact ⟨_,0,by omega,by omega,by decide,rfl⟩
  have ok := OriginalFiniteGateReduction.mem_paperGates.mp mem
  have cp:=ok.1
  have rank : OneFamilyChainEndToEnd.V B=B := TriplingOneFamilySparseRequests.rank_at_sparse sparse
  have bound:=List.mem_range.mp (List.mem_filter.mp mem).1
  change c<OneFamilyChainEndToEnd.V B at bound
  rw [rank] at bound
  cases side with
  | false => exact ⟨c,0,cp,by omega,by decide,rfl⟩
  | true => exact ⟨4*c-1,2,by omega,by omega,le_rfl,OriginalRowZeroInheritedCallback.source_upper c⟩

/-- This lower bound applies to each possible last meeting in the paper's
finite original-gate certificates, including a direct meeting from B. -/
theorem ClockBound.gate {B m p j t : ℕ} (h : ClockBound B m) (large : 6≤B) (sparse : S B)
    (endpt : GateEnd B p) (hit : T^[j] p=T^[t] (upper B)) :
    (t+2≤(4*B-1).size → 10*m ≤ shortcutOddCount j p+2) ∧
    (shortcutOddCount j p+2<10*m → (4*B-1).size+324*m+5<t) := by
  obtain ⟨q,d,pos,small,extra,src⟩:=gate_source large sparse endpt
  have incoming : T^[d+j] q=T^[t+2] (4*B-1) := by
    rw [Nat.add_comm d j,iterate_add_apply,src,iterate_add_apply,
      show T^[2] (4*B-1)=upper B from OriginalRowZeroInheritedCallback.source_upper B,hit]
  have sum := shortcutOddCount_add d j q
  rw [src] at sum
  have delay := shortcutOddCount_le d q
  constructor
  · intro early
    have floor:=(h.inside pos small early incoming).1
    omega
  · intro budget
    have time:=h.low_cost pos small incoming (by omega)
    omega

/-- Genuine fourth-residual examples beyond arbitrary source and odd-step
cutoffs. Their specific row-zero sources satisfy the full live test. -/
theorem cofinal (H L : ℕ) : ∃ m≥max 13 H, ∃ B>L, S B ∧ Residual4 B ∧ Source B m ∧ ClockBound B m := by
  classical
  obtain ⟨m₀,counts⟩:=WidePaidSeparation.full_clock_separation.2.2.1
  let m:=max (max 13 H) (max m₀ L)
  have left : max 13 H≤ m := le_max_left ..
  have right : max m₀ L≤ m := le_max_right ..
  have large := (le_max_left 13 H).trans left
  have lower := (counts m ((le_max_left m₀ L).trans right)).2.2
  have positive : 0<(paidMisses m).card := by omega
  obtain ⟨B,mem⟩:=Finset.card_pos.mp positive
  have pop : B∈population m := (Finset.mem_filter.mp mem).1
  obtain ⟨t,_,eqn⟩:=Finset.mem_image.mp pop
  have size := parent_gt_parameter (m:=m) (by omega) t
  rw [eqn] at size
  exact ⟨m,left,B,((le_max_right m₀ L).trans right).trans_lt size,every_miss large mem⟩

#print axioms block
#print axioms ClockBound.gate
#print axioms cofinal
end CollatzConjecture.OriginalWideIncomingHorizon
