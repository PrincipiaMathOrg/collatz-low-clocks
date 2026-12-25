import Collatz.Community.Ledger.SparseRowZeroReverseLift
import Collatz.Community.Ledger.OriginalTwoDonorInterval
import Collatz.Community.Ledger.OriginalSparseMeetingResidualWitness

/-! # Inheriting the row-zero source horizon and using one cheaper original gate

Fable supplied the shared-tail survival criterion, the two-affordable-component
callback and the eight numerical inputs below. The published row-zero ray
turns the inherited source survival into the smaller parent's literal sparse
membership. The earlier shared-tail proof on rows 12210 and 262 is
`OriginalPairSparseInheritance.smaller_survival_pulls_back`. The row-zero
construction `SparseRowZeroReverseLift.reverse_lift` creates sources by
copying a congruent tail with a slope reserve.
-/
namespace CollatzConjecture.OriginalRowZeroInheritedCallback

open Function
open TriplingOneFamilySparseRequests (drops rank_at_sparse)
open TriplingMersenneSupport (S)
open OriginalTwoDonorInterval (Affordable)
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper Q Invariant)
open OneFamilyChainEndToEnd (V)
open private drops_false_iff_stays from Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
open private physical from Collatz.Community.Ledger.SparseRowZeroReverseLift
open private residual_of_upper from Collatz.Community.Ledger.OriginalSparseMeetingResidualWitness
open private of_meet component sym trans from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep
set_option Elab.async false

/-- Fable's inclusive bit-horizon transfer along an actual shared tail. -/
theorem inherited {p n j t : ℕ} (smaller : p<n)
    (old : drops n n.size n=false) (meet : T^[j] p=T^[t] n)
    (head : ∀ i≤j, p≤T^[i] p) (horizon : t+p.size≤j+n.size) :
    drops p p.size p=false := by
  by_cases zero : p=0
  · subst p
    decide
  have pos:=Nat.pos_of_ne_zero zero
  have safe:=(drops_false_iff_stays n n.size n (pos.trans smaller)).mp old
  apply (drops_false_iff_stays p p.size p pos).mpr
  intro i scope
  by_cases early : i≤j
  · exact head i early
  · calc
      p ≤ n := smaller.le
      _ ≤ T^[(i-j)+t] n := safe _ (by omega)
      _ = T^[i] p := by
        rw [iterate_add_apply,←meet,←iterate_add_apply,Nat.sub_add_cancel (by omega : j ≤ i)]

/-- Fable's original-rank callback. Affordability of B and C supplies
their common invariant label. The lower rank at C then supplies its
own gate, and the ordinary upper-arm meeting finishes the gate at B. -/
theorem affordable_step {B C : ℕ} (sB : S B) (sC : S C) (smaller : C<B)
    (positive : 0<C) (admitted : C%9=1) (upperHit : Meet (upper C) (upper B))
    (childCash : Affordable B C) (parentCash : Affordable B B) {P : ℕ→Prop}
    (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  have rankC : V C=C := rank_at_sparse sC
  have rankB : V B=B := rank_at_sparse sB
  have cheaper : V C<V B := by rw [rankC,rankB];exact smaller
  calc
    P B ↔ P 1 := parentCash.label sB inv below
    _ ↔ P C := (childCash.label sB inv below).symm
    _ ↔ P (upper C) := below C positive admitted cheaper
    _ ↔ P (upper B) := of_meet inv upperHit

def rowSource (B : ℕ) := 4*B-1

theorem source_upper (B : ℕ) : T^[2] (rowSource B)=upper B := by
  cases B with
  | zero => decide
  | succ b =>
    have start : rowSource (b+1)=3+2^2*b := by unfold rowSource;omega
    rw [start,shortcutIterate_add_pow,show T^[2] 3=8 by decide,show shortcutSlope 2 3=9 by decide]
    unfold upper
    omega

/-- A live row-zero source keeps the upper arm above the literal source
through the whole published forward search horizon. -/
theorem upper_floor {B i : ℕ} (low : 154≤B) (phase : B%144=10)
    (live : drops (rowSource B) (rowSource B).size (rowSource B)=false)
    (clock : i≤B.log2+1) : rowSource B≤T^[i] (upper B) := by
  have pos : 0<B := by omega
  have wide : 2≤B.log2 := (Nat.le_log2 pos.ne').mpr (by omega : 2^2≤B)
  have lo := (Nat.le_log2 pos.ne').mp (le_rfl : B.log2≤B.log2)
  have four : 4∣2^B.log2 := pow_dvd_pow 2 wide
  have strict : 2^B.log2<B := by
    by_contra! bad
    have same := Nat.le_antisymm lo bad
    rw [same] at four
    omega
  have room : 2^(B.log2+2)≤rowSource B := by rw [pow_add];unfold rowSource;omega
  have bits:=Nat.lt_size.mpr room
  have sp : 0<rowSource B := by unfold rowSource;omega
  have top:=(drops_false_iff_stays (rowSource B) (rowSource B).size (rowSource B) sp).mp live (i+2) (by omega)
  rw [iterate_add_apply,source_upper] at top
  exact top

theorem forward_miss {B : ℕ} (low : 154≤B) (phase : B%144=10)
    (live : drops (rowSource B) (rowSource B).size (rowSource B)=false) :
    ResistantTwoBlockNative.forwardCheck B (upper B)=false := by
  cases flag : ResistantTwoBlockNative.forwardCheck B (upper B) with
  | false => rfl
  | true =>
    simp only [ResistantTwoBlockNative.forwardCheck,List.any_eq_true,List.mem_range,decide_eq_true_eq] at flag
    obtain ⟨i,hi,_,cost⟩:=flag
    have floor:=upper_floor low phase live (by omega : i≤B.log2+1)
    have larger : B<rowSource B := by unfold rowSource;omega
    omega

private theorem membership {C : ℕ} (low : 154≤C) (profile : C%144=10)
    (live : drops (rowSource C) (rowSource C).size (rowSource C)=false) : S C := by
  have large : 576≤rowSource C := by unfold rowSource;omega
  have inc : rowSource C ≡ 39 [MOD 576] := by
    change (4*C-1)%576=39
    omega
  have ph:= (physical large inc live).2
  have label : (rowSource C+1)/4=C := by unfold rowSource;omega
  rwa [label] at ph

private theorem upper_meeting {B C j t : ℕ} (meet : T^[j] (rowSource C)=T^[t] (rowSource B)) :
    Meet (upper C) (upper B) := by
  refine ⟨j,t,?_⟩
  calc
    T^[j] (upper C) = T^[2] (T^[j] (rowSource C)) := by
      rw [←source_upper C,←iterate_add_apply,Nat.add_comm j 2,iterate_add_apply]
    _ = T^[2] (T^[t] (rowSource B)) := by rw [meet]
    _ = T^[t] (upper B) := by
      rw [←source_upper B,←iterate_add_apply,Nat.add_comm 2 t,iterate_add_apply]

/-- For Fable's t=1 source returns, the child upper arm hits the
literal parent upper arm after j−1 steps. -/
theorem direct_upper {B C j : ℕ} (clock : 1≤j)
    (meet : T^[j] (rowSource C)=T^[1] (rowSource B)) : T^[j-1] (upper C)=upper B := by
  calc
    T^[j-1] (upper C) = T^[(j-1)+2] (rowSource C) := by rw [←source_upper C,iterate_add_apply]
    _ = T^[1] (T^[j] (rowSource C)) := by rw [←iterate_add_apply,show j-1+2=1+j by omega]
    _ = T^[2] (rowSource B) := by rw [meet];rfl
    _ = upper B := source_upper B

/-- The original row-zero source's explicit survival is required.
The paper's row-zero theorem certifies both sparse parents from their
positive ray parameters and the two full source horizons. -/
theorem row_zero {B C j t : ℕ} (low : 154≤C) (smaller : C<B)
    (phaseB : B%144=10) (phaseC : C%144=10)
    (old : drops (rowSource B) (rowSource B).size (rowSource B)=false)
    (meet : T^[j] (rowSource C)=T^[t] (rowSource B))
    (head : ∀ i≤j, rowSource C≤T^[i] (rowSource C))
    (horizon : t+(rowSource C).size≤j+(rowSource B).size) :
    drops (rowSource C) (rowSource C).size (rowSource C)=false ∧ S B ∧ S C ∧
    Meet (upper C) (upper B) := by
  have ordered : rowSource C<rowSource B := by unfold rowSource;omega
  have young:=inherited ordered old meet head horizon
  exact ⟨young,membership (low.trans smaller.le) phaseB old,membership low phaseC young,upper_meeting meet⟩

theorem row_callback {B C j t : ℕ} (low : 154≤C) (smaller : C<B)
    (phaseB : B%144=10) (phaseC : C%144=10)
    (old : drops (rowSource B) (rowSource B).size (rowSource B)=false)
    (meet : T^[j] (rowSource C)=T^[t] (rowSource B))
    (head : ∀ i≤j, rowSource C≤T^[i] (rowSource C))
    (horizon : t+(rowSource C).size≤j+(rowSource B).size)
    (childCash : Affordable B C) (parentCash : Affordable B B)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  obtain ⟨_,sb,sc,high⟩:=row_zero low smaller phaseB phaseC old meet head horizon
  exact affordable_step sb sc smaller (by omega) (by omega) high childCash parentCash inv below

/-- An ordinary forward visit to the interval gives an affordable
component at the original parent rank. -/
theorem affordable_of_forward {B X i z : ℕ} (hit : T^[i] X=z) (pos : 0<z) (cost : 196609*z≤B) :
    Affordable B X :=
  ⟨z,pos,cost,0,i,hit.symm⟩

structure Sample where
  B : ℕ
  C : ℕ
  joinClock : ℕ
  parentClock : ℕ
  childClock : ℕ
  parentValue : ℕ
  childValue : ℕ
deriving DecidableEq

/-- Fable's eight row-zero inputs and their forward interval values. -/
def samples : List Sample := [
  ⟨329914,274618,15,139,77,1,1⟩,
  ⟨1071658,1003546,12,75,59,5,5⟩,
  ⟨1631674,1191034,37,67,64,7,5⟩,
  ⟨1936090,1788634,31,136,120,5,5⟩,
  ⟨2016442,1888282,12,80,127,7,10⟩,
  ⟨2037178,475930,94,97,33,10,10⟩,
  ⟨2525914,2102554,15,69,62,8,11⟩,
  ⟨3045466,1335322,22,32,99,14,14⟩]

private def Checked (x : Sample) : Prop :=
  154≤x.C ∧ x.C<x.B ∧ x.B%144=10 ∧ x.C%144=10 ∧ 1≤x.joinClock ∧
  drops (rowSource x.B) (rowSource x.B).size (rowSource x.B)=false ∧
  drops (rowSource x.C) x.joinClock (rowSource x.C)=false ∧
  T^[x.joinClock] (rowSource x.C)=T^[1] (rowSource x.B) ∧
  1+(rowSource x.C).size≤x.joinClock+(rowSource x.B).size ∧
  T^[x.parentClock] x.B=x.parentValue ∧ 0<x.parentValue ∧ 196609*x.parentValue≤x.B ∧
  T^[x.childClock] x.C=x.childValue ∧ 0<x.childValue ∧ 196609*x.childValue≤x.B ∧ x.parentValue≤14 ∧ x.childValue≤14
private instance (x : Sample) : Decidable (Checked x) := by unfold Checked;infer_instance

set_option maxRecDepth 8000 in
private theorem tested : samples.all (fun x=>decide (Checked x))=true := by decide +kernel

private theorem small_meets_one {z : ℕ} (zp : 0<z) (small : z≤14) : Meet z 1 := by
  have finite : ∀ n : Fin 15, n.val=0 ∨ T^[24] n.val=1 ∨ T^[24] n.val=2 := by decide +kernel
  rcases finite ⟨z,by omega⟩ with zero|one|two
  · exact False.elim (zp.ne' zero)
  · exact ⟨24,0,one⟩
  · exact ⟨24,1,two⟩

private theorem original_from_labels {B C : ℕ} (sb : S B) (sc : S C) (smaller : C<B)
    (pos : 0<C) (ad : C%9=1) (high : Meet (upper C) (upper B)) (b1 : Meet B 1) (c1 : Meet C 1)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  have rb : V B=B := rank_at_sparse sb
  have rc : V C=C := rank_at_sparse sc
  have cv := below C pos ad (by rw [rb,rc];exact smaller)
  exact (of_meet inv b1).trans ((of_meet inv c1).symm.trans (cv.trans (of_meet inv high)))

/-- Both genuine sparse memberships, the literal upper hit, both
forward interval witnesses and the original induction step hold on
each listed pair. -/
theorem sample (x : Sample) (mem : x∈samples) :
    drops (rowSource x.B) (rowSource x.B).size (rowSource x.B)=false ∧
    drops (rowSource x.C) (rowSource x.C).size (rowSource x.C)=false ∧
    S x.B ∧ S x.C ∧ T^[x.joinClock-1] (upper x.C)=upper x.B ∧
    T^[x.parentClock] x.B=x.parentValue ∧ T^[x.childClock] x.C=x.childValue ∧
    Affordable x.B x.C ∧ Affordable x.B x.B ∧
    ∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith V P x.B → Q P x.B := by
  obtain ⟨low,smaller,pb,pc,clock,old,init,meet,horizon,hitB,posB,costB,hitC,posC,costC,tinyB,tinyC⟩:=
    of_decide_eq_true (List.all_eq_true.mp tested x mem)
  have sp : 0<rowSource x.C := by unfold rowSource;omega
  have pre:=(drops_false_iff_stays (rowSource x.C) x.joinClock (rowSource x.C) sp).mp init
  obtain ⟨live,sB,sC,hi⟩:=row_zero low smaller pb pc old meet pre horizon
  have walletB:=affordable_of_forward hitB posB costB
  have walletC:=affordable_of_forward hitC posC costC
  have b1 : Meet x.B 1 := trans (show Meet x.B x.parentValue from ⟨x.parentClock,0,hitB⟩) (small_meets_one posB tinyB)
  have c1 : Meet x.C 1 := trans (show Meet x.C x.childValue from ⟨x.childClock,0,hitC⟩) (small_meets_one posC tinyC)
  exact ⟨old,live,sB,sC,direct_upper clock meet,hitB,hitC,walletC,walletB,
    fun _ inv below=>original_from_labels sB sC smaller (by omega) (by omega) hi b1 c1 inv below⟩

private def UpperMiss (x : ℕ) : Prop :=
  TriplingSymmetricResidual.clock x=x.log2+1 ∧
  TriplingExactWordDecision.bank x (6*x-1)=false ∧
  TriplingResidual4Witness.prunedSearch x (x.log2+1) (upper x)=false
private instance (x : ℕ) : Decidable (UpperMiss x) := by unfold UpperMiss;infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem tested_residual : samples.all (fun x=>decide (UpperMiss x.B ∧ UpperMiss x.C))=true := by
  decide +kernel

private theorem residual {x : ℕ} (low : 154≤x) (phase : x%144=10)
    (live : drops (rowSource x) (rowSource x).size (rowSource x)=false) (miss : UpperMiss x) :
    TriplingFullHorizonResidual.Residual4 x := by
  obtain ⟨clk,bank,inverse⟩:=miss
  exact residual_of_upper (k:=x/144) (by have := Nat.mod_add_div x 144;omega) clk (forward_miss low phase live) bank inverse

/-- Both endpoints of every listed example also lie in the historical
fourth residual. This uses its separate forward, bank and ancestor tests. -/
theorem sample_residual (x : Sample) (mem : x∈samples) :
    TriplingFullHorizonResidual.Residual4 x.B ∧ TriplingFullHorizonResidual.Residual4 x.C := by
  have pre:=of_decide_eq_true (List.all_eq_true.mp tested x mem)
  obtain ⟨hb,hc⟩:=of_decide_eq_true (List.all_eq_true.mp tested_residual x mem)
  have sources:=sample x mem
  exact ⟨residual (pre.1.trans pre.2.1.le) pre.2.2.1 sources.1 hb,
    residual pre.1 pre.2.2.2.1 sources.2.1 hc⟩

/-- The sparse parent at the previously published row-12210 anchor has
a row-zero source that drops at tick eight. Thus its sparse membership
alone cannot supply the row-specific survival premise. -/
theorem sparse_row_zero_drop :
    S 752650655633290 ∧ TriplingFullHorizonResidual.Residual4 752650655633290 ∧
    T^[8] (rowSource 752650655633290)=2857720458107648 ∧
    drops (rowSource 752650655633290) (rowSource 752650655633290).size (rowSource 752650655633290)=true := by
  exact ⟨OriginalSparseMeetingResidualWitness.base_meeting.1,OriginalSparseMeetingResidualWitness.base_residual,
    by decide +kernel,by decide +kernel⟩

#print axioms sparse_row_zero_drop
#print axioms upper_floor
#print axioms forward_miss
#print axioms sample_residual
#print axioms inherited
#print axioms affordable_step
#print axioms row_zero
#print axioms row_callback
#print axioms sample
end CollatzConjecture.OriginalRowZeroInheritedCallback
