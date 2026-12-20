import Collatz.Community.Ledger.OriginalIntrinsicThreeDonorDepth
import Collatz.Community.Ledger.OriginalDecreasingBlockTree
import Collatz.Community.Ledger.OriginalTwoDonorInterval
import Collatz.Community.Ledger.OriginalPositiveCenterAdvancedDonorBarrier

/-! # The minimum number of decreasing blocks at a genuine sparse terminal

The full clock-labelled tree at the positive center has one child at each
of its first two levels. On the genuine sparse realization this determines
the least source through each of those levels. A third block funds the lower
component, and an independent ordinary path funds the upper component.
-/
namespace CollatzConjecture.OriginalIntrinsicThreeDonorInduction

open Function
open OriginalOddEvenDonorTree (Walk)
open OriginalIntrinsicThreeDonorDepth (b Payment)
open OriginalSinglePairReduction (upper Coupled Invariant Q)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalDecreasingBlockTree (State)
open OriginalParentReturnWords (Meet)
open OriginalTwoDonorInterval (Affordable)
open TriplingMersenneSupport (S)
open TriplingPhysicalBitHorizonWords (itinerary)
open OneFamilyChainEndToEnd (V)
local notation "T" => shortcutStep

/-- A Boolean check at any positive center gives a homogeneous bound on
all physical competitors through that depth when the clock labels project.
The source values themselves may be arbitrarily far apart. -/
theorem finite_floor {b Y K depth : ℕ} (bp : 0<b) (scope : b≤Y) (kp : 0<K)
    (check : OriginalOddEvenDonorTree.allAbove depth (b/K) b=true)
    (labels : ∀ {w c}, Walk Y w c → w.length≤depth → ∃ u, Walk b w u)
    {w c} (path : Walk Y w c) (short : w.length≤depth) : Y<K*c := by
  obtain ⟨u,center⟩:=labels path short
  have floor:=(OriginalOddEvenDonorTree.allAbove_iff depth (b/K) b bp).mp check center short
  have strict : b<K*u := by simpa only [Nat.mul_comm u K] using (Nat.div_lt_iff_lt_mul kp).mp floor
  have ratio:=OriginalDecreasingBlockTree.Path.ratio center path scope
  have bound : b*Y<b*(K*c) := calc
    _ = Y*b := Nat.mul_comm ..
    _ < Y*(K*u) := Nat.mul_lt_mul_of_pos_left strict (bp.trans_le scope)
    _ = K*(Y*u) := by ring
    _ ≤ K*(b*c) := Nat.mul_le_mul_left _ ratio
    _ = b*(K*c) := by ring
  exact Nat.lt_of_mul_lt_mul_left bound

/-- A representative in the paper interval reached by running at most `n`
strictly decreasing inverse blocks from the terminal's lower endpoint. -/
def PaidAt (B Y n : ℕ) : Prop :=
  ∃ word Z, Walk Y word Z ∧ word.length≤n ∧ 196609*Z≤B

structure Prices (B Y A C : ℕ) : Prop where
  zero : PaidAt B Y 0 ↔ 196609*Y≤B
  one : PaidAt B Y 1 ↔ 196609*A≤B
  two : PaidAt B Y 2 ↔ 196609*C≤B
  three : PaidAt B Y 3

private theorem routes {Y A C D U : ℕ} (p : Payment Y A C D U) :
    Walk Y [(26,15)] A ∧ Walk Y [(26,15),(26,15)] C ∧ Walk Y [(26,15),(26,15),(35,3)] D :=
  ⟨.cons p.positive.1 p.decreases.1 p.first_block (.nil A),
   .cons p.positive.1 p.decreases.1 p.first_block
     (.cons p.positive.2.1 p.decreases.2.1 p.second_block (.nil C)),
   .cons p.positive.1 p.decreases.1 p.first_block
     (.cons p.positive.2.1 p.decreases.2.1 p.second_block
       (.cons p.positive.2.2.1 p.decreases.2.2 p.third_block (.nil D)))⟩

private theorem choices {Y A C D U Z : ℕ} (p : Payment Y A C D U) {w : List (ℕ×ℕ)}
    (path : Walk Y w Z) (depth : w.length≤2) (labels : ∃ z, Walk b w z) :
    (w=[] ∧ Z=Y) ∨ (w=[(26,15)] ∧ Z=A) ∨ (w=[(26,15),(26,15)] ∧ Z=C) := by
  obtain ⟨z,hw⟩:=labels
  rcases OriginalIntrinsicThreeDonorDepth.short_labels hw depth with rfl|rfl|rfl
  · exact .inl ⟨rfl,path.unique (.nil Y)⟩
  · exact .inr (.inl ⟨rfl,path.unique (routes p).1⟩)
  · exact .inr (.inr ⟨rfl,path.unique (routes p).2.1⟩)

theorem prices {B Y A C D U : ℕ} (p : Payment Y A C D U) (yb : Y≤B)
    (labels : ∀ {w Z}, Walk Y w Z → w.length≤2 → ∃ z, Walk b w z) : Prices B Y A C := by
  have ha : 196609*A≤196609*Y := Nat.mul_le_mul_left _ p.decreases.1.le
  have hc : 196609*C≤196609*A := Nat.mul_le_mul_left _ p.decreases.2.1.le
  constructor
  · constructor
    · rintro ⟨w,Z,h,len,cash⟩
      have two := len.trans (by decide : 0≤2)
      rcases choices p h two (labels h two) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact cash
      · simp at len
      · simp at len
    · exact fun cash=>⟨[],Y,.nil Y,le_rfl,cash⟩
  · constructor
    · rintro ⟨w,Z,h,len,cash⟩
      have two := len.trans (by decide : 1≤2)
      rcases choices p h two (labels h two) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ha.trans cash
      · exact cash
      · simp at len
    · exact fun cash=>⟨_,_,(routes p).1,le_rfl,cash⟩
  · constructor
    · rintro ⟨w,Z,h,len,cash⟩
      rcases choices p h len (labels h len) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hc.trans (ha.trans cash)
      · exact hc.trans cash
      · exact cash
    · exact fun cash=>⟨_,_,(routes p).2.1,le_rfl,cash⟩
  · exact ⟨_,_,(routes p).2.2,le_rfl,p.paid.1.trans yb⟩

private theorem affordable {B Y A C D U : ℕ} (p : Payment Y A C D U)
    (yb : Y≤B) (connected : Coupled B Y) : Affordable B B ∧ Affordable B (upper B) := by
  have first : T^[41] A=Y := (itinerary p.first_block).1
  have second : T^[41] C=A := (itinerary p.second_block).1
  have third : T^[38] D=C := (itinerary p.third_block).1
  have path : T^[41+(41+38)] D=Y := by rw [iterate_add_apply,iterate_add_apply,third,second,first]
  exact OriginalTwoDonorInterval.transport_pair connected
    ⟨D,p.positive.2.2.1,p.paid.1.trans yb,⟨_,0,path⟩⟩
    ⟨U,p.positive.2.2.2,p.paid.2.trans yb,⟨_,0,p.upper_path⟩⟩

structure Funding (B Y A C D U : ℕ) : Prop where
  payment : Payment Y A C D U
  prices : Prices B Y A C
  floor : ∀ {w Z}, Walk Y w Z → w.length≤2 → Y<2*Z
  both : Affordable B B ∧ Affordable B (upper B)

theorem Funding.exactly_three {B Y A C D U : ℕ} (f : Funding B Y A C D U) (ratio : B≤98304*Y) :
    PaidAt B Y 3 ∧ ¬PaidAt B Y 2 :=
  ⟨f.prices.three,fun h=>by have h₁:=f.prices.two.mp h;have h₂:=f.payment.floor;omega⟩

theorem Funding.callback {B Y A C D U : ℕ} (f : Funding B Y A C D U) (sB : S B) {P : ℕ→Prop}
    (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) :
    (P B ↔ P 1) ∧ (P (upper B) ↔ P 1) ∧ Q P B := by
  have l:=f.both.1.label sB inv below
  have r:=f.both.2.label sB inv below
  exact ⟨l,r,l.trans r.symm⟩

theorem Funding.ordinary {B Y A C D U : ℕ} (f : Funding B Y A C D U) (sB : S B)
    (earlier : ∀ a, 0<a → a%9=1 → V a<V B → Meet a (upper a)) :
    Meet 1 B ∧ Meet 1 (upper B) ∧ Meet B (upper B) :=
  OriginalTwoDonorInterval.ordinary sB f.both.1 f.both.2 earlier

/-- The full physical price at depths zero, one and two is determined by
three explicit representatives for every pair of earlier run lengths. -/
theorem cofinal (d k r N L h₀ : ℕ) (deep : 244≤d) :
    ∃ H≥h₀, ∃ w B C₀ Z Y A C D U, L<w ∧ L<Y ∧ Y<B ∧ S B ∧ S C₀ ∧
      ExactChain d k w B C₀ Z ∧ Apart B N ∧ TerminalRun r Z Y ∧ State b H b Y ∧
      Funding B Y A C D U := by
  obtain ⟨H,large,w,B,C₀,Z,Y,wp,yp,less,sB,sC,chain,late,last,state,tree⟩:=
    OriginalDecreasingBlockTree.cofinal d k r b N L (max h₀ 139) deep
      OriginalIntrinsicThreeDonorDepth.positive OriginalIntrinsicThreeDonorDepth.grade_two
  have prec := (le_max_right h₀ 139).trans large
  have near:=state.near.of_dvd (pow_dvd_pow 3 (by omega : 139≤H+b*b+2))
  obtain ⟨A,C,D,U,p⟩:=OriginalIntrinsicThreeDonorDepth.cylinder near state.scope
  have labels {word z} (h : Walk Y word z) : ∃ v, Walk b word v := by
    obtain ⟨v,hv,_⟩:=(tree word).1 h
    exact ⟨v,hv⟩
  exact ⟨H,(le_max_left ..).trans large,w,B,C₀,Z,Y,A,C,D,U,wp,yp,less,sB,sC,chain,late,last,state,
    p,prices p less.le (fun h _=>labels h),finite_floor OriginalIntrinsicThreeDonorDepth.positive state.scope (by decide)
      OriginalIntrinsicThreeDonorDepth.center_floor (fun h _=>labels h),
    affordable p less.le (last.original chain).1⟩

/-- With no optional earlier repetitions, no decreasing inverse sequence
of length zero, one or two funds the original physical wallet at the
terminal's lower endpoint. Three blocks do, and both original orbit
components have positive ordinary representatives in that wallet. -/
theorem baseline (d N L h₀ : ℕ) (deep : 244≤d) :
    ∃ H≥h₀, ∃ w B C₀ Z Y A C D U, L<w ∧ L<Y ∧ Y<B ∧ S B ∧ S C₀ ∧
      ExactChain d 0 w B C₀ Z ∧ Apart B N ∧ TerminalRun 0 Z Y ∧ State b H b Y ∧
      Funding B Y A C D U ∧ PaidAt B Y 3 ∧ ¬PaidAt B Y 2 := by
  obtain ⟨H,large,w,B,C₀,Z,Y,A,C,D,U,wp,yp,less,sB,sC,chain,late,last,state,f⟩:=
    cofinal d 0 0 N L h₀ deep
  have size:=OriginalPositiveCenterAdvancedDonorBarrier.original_size chain last
  exact ⟨H,large,w,B,C₀,Z,Y,A,C,D,U,wp,yp,less,sB,sC,chain,late,last,state,f,f.exactly_three (by omega)⟩

#print axioms finite_floor
#print axioms prices
#print axioms cofinal
#print axioms baseline
#print axioms Funding.callback
end CollatzConjecture.OriginalIntrinsicThreeDonorInduction
