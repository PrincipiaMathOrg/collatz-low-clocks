import Collatz.Community.Ledger.OriginalOptimalDonorTransfer
import Collatz.Community.Ledger.OriginalIntrinsicTwoDonorDepth
import Collatz.Community.Ledger.OriginalTwoDonorInterval
import Collatz.Community.Ledger.OriginalSignedWallInversePrice

/-! # Exact zero-, one- or two-block funding for every earlier pair of run lengths

At a fixed positive terminal center the globally least ordinary block
ancestor is explicit. On cofinally many genuine parents both original
orbit components are funded. Two integer inequalities decide exactly
whether the lower component at its literal endpoint can be funded with
zero or one ordinary block; two always suffice. The original delays
and both earlier run lengths can be prescribed independently.
-/
namespace CollatzConjecture.OriginalIntrinsicDonorInduction

open Function
open OriginalAffineReturnPrice (Affine compose compose_balance)
open OriginalSignedWallInversePrice (whole whole_balance)
open OriginalIntrinsicTwoDonorDepth (b A₁ Payment)
open OriginalPositiveCenterTwoBlock (word word_counts)
open OriginalPositiveCenterTwoBlockBarrier (block_iff)
open OriginalSinglePairReduction (upper Invariant Q)
open OriginalParentReturnWords (Meet)
open OriginalTwoDonorInterval (Affordable)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open TriplingMersenneSupport (S)
open TriplingPhysicalBitHorizonWords (Route itinerary)
open OneFamilyChainEndToEnd (V)
local notation "T" => shortcutStep

/-- At large inputs the inclusive paper price depends exactly on the
ratio of the two integer coefficients of any affine balance. -/
theorem large_price {f : Affine} {M B c : ℕ} (balance : f.Balance B c) (large : M*f.K < B) :
    M*c ≤ B ↔ M*f.A ≤ f.Q := by
  have eqn : f.Q*(M*c)+M*f.K=(M*f.A)*B := calc
    _ = M*(f.Q*c+f.K) := by ring
    _ = _ := by rw [show f.Q*c+f.K=f.A*B from balance];ring
  constructor
  · intro paid
    by_contra! costly
    have below := Nat.mul_le_mul_left f.Q paid
    have above := Nat.mul_le_mul_right B (show f.Q+1 ≤ M*f.A from costly)
    rw [Nat.add_mul,one_mul] at above
    omega
  · intro rate
    exact Nat.le_of_mul_le_mul_left
      ((Nat.le_add_right (f.Q*(M*c)) _).trans (eqn.le.trans (Nat.mul_le_mul_right B rate))) f.posQ

/-- The affine balance for the lifted globally smallest block. -/
def firstBlock : Affine := ⟨2^30,3^21,3^21-2^21,by decide,by decide⟩

private theorem first_balance {A Y : ℕ} (path : Route (word 21 9) A Y) : firstBlock.Balance Y A := by
  obtain ⟨v,_,atA,atY⟩ := block_iff.mp path
  change 10460353203*A+10458256051=1073741824*Y
  change A+1=2097152*v at atA
  change 10460353203*v=512*Y+1 at atY
  omega

/-- A positive source of any one odd block followed by a halving tail,
subject only to the actual wallet at the original sparse parent. -/
def OneBlock (B Y : ℕ) : Prop := ∃ c>0, 196609*c ≤ B ∧ ∃ n m, Route (word n m) c Y

/-- All parts of a positive certificate, including the ordinary meeting
consequence under the paper's precise earlier comparisons. -/
theorem cofinal (d k r N L h₀ : ℕ) (deep : 244 ≤ d) :
    let f := whole k r []
    ∃ H ≥ h₀, ∃ w B C Z Y A G U, L < w ∧ L < Y ∧ Y < B ∧ S B ∧ S C ∧
      ExactChain d k w B C Z ∧ TerminalRun r Z Y ∧ Apart B N ∧ Y ≡ b [MOD 3^(H+2)] ∧
      Payment Y A G U ∧ (∀ {c n m}, 0 < c → Route (word n m) c Y → A ≤ c) ∧
      (196609*Y ≤ B ↔ 196609*f.A ≤ f.Q) ∧
      (OneBlock B Y ↔ 196609*2^30*f.A ≤ 3^21*f.Q) ∧
      Affordable B B ∧ Affordable B (upper B) ∧
      (∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith V P B → Q P B) ∧
      ((∀ a, 0 < a → a%9=1 → V a < V B → Meet a (upper a)) → Meet B (upper B)) := by
  let f:=whole k r []
  let g:=compose f firstBlock
  let cutoff:= max L (max (196609*f.K) (196609*g.K))
  obtain ⟨H,lim,w,B,C,Z,Y,large,big,less,sB,sC,start,delay,last,near,scope,short⟩ :=
    OriginalOddEvenDonorCenterTransfer.cofinal_short d k r b N cutoff (max h₀ 99) deep
      OriginalIntrinsicTwoDonorDepth.positive OriginalIntrinsicTwoDonorDepth.unit OriginalIntrinsicTwoDonorDepth.grade_two
  have enough : 99 ≤ H := (le_max_right ..).trans lim
  obtain ⟨A,G,U,paid⟩ := OriginalIntrinsicTwoDonorDepth.cylinder
    (near.of_dvd (pow_dvd_pow 3 (by omega : 101 ≤ H+2))) scope
  have select {v i j : ℕ} (vp : 0 < v) (path : Route (word i j) v b) : A₁ < v ∨ (A₁=v ∧ 21 ≤ i) := by
    rcases (OriginalIntrinsicTwoDonorDepth.minimum vp path).lt_or_eq with smaller|same
    · exact Or.inl smaller
    · exact Or.inr ⟨same,(OriginalIntrinsicTwoDonorDepth.unique_first (same.symm ▸ path)).1.ge⟩
  have least {c n m : ℕ} (cp : 0 < c) (path : Route (word n m) c Y) : A ≤ c :=
    OriginalOptimalDonorTransfer.least OriginalIntrinsicTwoDonorDepth.positive scope near
      OriginalIntrinsicTwoDonorDepth.first_center (fun h e=>select h e) paid.first_block
      (fun h e=>short h e) cp path
  have bal : f.Balance B Y := whole_balance start last (word:=[]) (.nil Y)
  have comp : g.Balance B A := compose_balance bal (first_balance paid.first_block)
  have enoughB : cutoff < B := big.trans less
  have original := large_price (M:=196609) bal ((le_max_left ..).trans_lt ((le_max_right ..).trans_lt enoughB))
  have compare := large_price (M:=196609) comp ((le_max_right ..).trans_lt ((le_max_right ..).trans_lt enoughB))
  have one : OneBlock B Y ↔ 196609*A ≤ B := by
    constructor
    · rintro ⟨c,cp,price,n,m,path⟩
      exact (Nat.mul_le_mul_left _ (least cp path)).trans price
    · exact fun pay => ⟨A,paid.middle_pos,pay,21,9,paid.first_block⟩
  have final : OneBlock B Y ↔ 196609*2^30*f.A ≤ 3^21*f.Q := by
    apply (one.trans compare).trans
    change (196609*(f.A*2^30) ≤ f.Q*3^21) ↔ _
    rw [Nat.mul_comm f.Q,Nat.mul_comm f.A,Nat.mul_assoc]
  have gl : Affordable B Y := by
    have inner : T^[33] G=A := (itinerary paid.second_block).1
    have outer : T^[30] A=Y := (itinerary paid.first_block).1
    exact ⟨G,paid.lower_pos,paid.lower_paid.trans less.le,30+33,0,by rw [iterate_add_apply,inner,outer];rfl⟩
  have ur : Affordable B (upper Y) := ⟨U,paid.upper_pos,paid.upper_paid.trans less.le,135,0,paid.upper_path⟩
  obtain ⟨left,right⟩ := OriginalTwoDonorInterval.transport_pair (last.original start).1 gl ur
  exact ⟨H,(le_max_left ..).trans lim,w,B,C,Z,Y,A,G,U,(le_max_left ..).trans_lt large,
    (le_max_left ..).trans_lt big,less,sB,sC,start,last,delay,near,paid,fun h e=>least h e,
    original,final,left,right,fun _ inv below=>(left.label sB inv below).trans (right.label sB inv below).symm,
    fun earlier=>(OriginalTwoDonorInterval.ordinary sB left right earlier).2.2⟩

#print axioms large_price
#print axioms cofinal
end CollatzConjecture.OriginalIntrinsicDonorInduction
