import Collatz.Community.Ledger.AdjacentReversePhase
import Collatz.Community.Ledger.AdjacentReverseWords
import Collatz.Community.Ledger.MersenneNamedReceipt
import Collatz.Community.Ledger.CommonPredecessorWallet
namespace CollatzConjecture.AdjacentReversePurchase
open Function Finset MixedNamedEvenHelper EvenCoverActualParent TriplingNineStackedThree
open IndependentParentFrontier (Menu Q Refines)
open private lab from Collatz.Community.Ledger.MersenneFiveWords
open CommonPredecessorWallet (endpointPrice)
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000

def ternary (s : ℕ) : Prop := 3^172 ∣ (2:ℕ)^(781+54*s)-70247

private theorem amount_bound (X : ℕ) (large : 65536≤X) : 65536*X-70247≤2048*(32*X-12) := by omega

private theorem finish_edge {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (j : ℕ)
    (link : P (2^(a j-5)-1) ↔ P (4*2^(a j-5)-1)) :
    P (2^(a j-4)-1) ↔ P (2^(a j-3)-1) := by
  have next:=TriplingProfile214MersennePurchase.odd_mersenne_successor
    (TriplingProfile214LowFive.ordinary_of_hp inv) (a j-5) (by unfold a;omega)
  rw [show a j-5+1=a j-4 by unfold a;omega] at next
  have scale : (2:ℕ)^(a j-3)=4*2^(a j-5) := by
    calc _=2^(2+(a j-5)) := congrArg (fun n:ℕ=>2^n) (by unfold a;omega)
         _=_ := by rw [pow_add];rfl
  rw [scale];exact next.symm.trans link

theorem actual {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ)
    (hit : ternary s) (below : TriplingAgreementBelowWith W P (B (9*s))) : Q P (c (9*s)) := by
  let b:=B (9*s)
  let e:=a (9*s)
  let X:=(2:ℕ)^(e-5)
  have big : 770≤e := by unfold e a;omega
  have ex : 781+54*s=16+(e-5) := by unfold e a;omega
  have expo : 2^(781+54*s)=65536*X := by rw [ex,pow_add];rfl
  have scale32 : (2:ℕ)^e=32*X := by rw [show e=5+(e-5) by omega,pow_add];rfl
  have xmin : 65536≤X := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : 16≤e-5)
  obtain ⟨v,h⟩:=hit
  rw [expo] at h
  have eq : 65536*X=3^(164+8)*v+70247 := by omega
  have pos : 0<v := by by_contra! z;rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at eq;omega
  have amount : 3^172*v≤2048*b := by
    rw [←h]
    change _≤2048*(2^e-12)
    rw [scale32]
    exact amount_bound X xmin
  have price : W b=81000*b := MixedPhysicalMember.price _
  have numeric : 2048*(endpointPrice*2^168)≤81000*3^172 := by decide +kernel
  have both : 2048*(endpointPrice*(2^168*v))≤2048*(81000*b) := by
    calc
      _=(2048*(endpointPrice*2^168))*v := by simp only [Nat.mul_assoc]
      _≤(81000*3^172)*v := Nat.mul_le_mul_right v numeric
      _=81000*(3^172*v) := Nat.mul_assoc ..
      _≤81000*(2048*b) := Nat.mul_le_mul_left 81000 amount
      _=_ := by rw [Nat.mul_left_comm]
  have cash : endpointPrice*(2^168*v)≤W b := by
    rw [price];exact Nat.le_of_mul_le_mul_left both (by decide : 0<(2048:ℕ))
  have buy (x : ℕ) (positive : 0<x) (limit : x≤2^168*v) : P x ↔ P 1 := by
    apply wallet inv below positive
    intro k inside
    rw [ExactEvenGatePrice.price]
    exact (Nat.mul_lt_mul_of_pos_left inside (by decide +kernel : 0<ExactEvenGatePrice.rate)).trans_le
      (by rw [←Nat.mul_assoc];exact (Nat.mul_le_mul_left endpointPrice limit).trans cash)
  have loPos : 1<(2:ℕ)^164*v := (by decide +kernel : 1<(2:ℕ)^164).trans_le (Nat.le_mul_of_pos_right _ pos)
  have hi:=Nat.mul_le_mul_right v (by decide +kernel : (2:ℕ)^164≤2^168)
  obtain ⟨lo,up⟩:=AdjacentReverseWords.returns (k:=164) pos eq
  have left:=lab inv (16+(164+4)) (2^(164+4)*v-1)
  have right:=lab inv (14+164) (2^164*v-1)
  rw [lo] at left;rw [up] at right
  have boughtLarge:=buy (2^168*v-1) (Nat.sub_pos_of_lt (loPos.trans_le hi)) (Nat.sub_le _ _)
  have boughtSmall:=buy (2^164*v-1) (Nat.sub_pos_of_lt loPos) ((Nat.sub_le _ _).trans hi)
  have link : P (X-1) ↔ P (4*X-1) := (left.symm.trans boughtLarge).trans (right.symm.trans boughtSmall).symm
  exact (MersenneAdjacentPrice.source inv s below).mpr (finish_edge inv (9*s) link)

/-- In each of the dyadic exponent classes the reverse-word purchase
closes arbitrarily large actual named comparisons at their original caller. -/
theorem each {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (r : Fin 32768) (N : ℕ) :
    ∃ s,N<s ∧ s%32768=r.val ∧ (TriplingAgreementBelowWith W P (B (9*s)) → Q P (c (9*s))) := by
  obtain ⟨i,large,cell⟩:=AdjacentReversePhase.every r N
  exact ⟨_,large,cell,actual inv _ (AdjacentReversePhase.divides i)⟩

def test (b d : ℕ) : Prop :=
  let s:=((b+12).log2-770)/54
  b=B (9*s) ∧ d=c (9*s) ∧ Nat.powMod 2 (781+54*s) (3^172)=70247

instance (b d : ℕ) : Decidable (test b d) := by unfold test;infer_instance

def menu (F : Menu) (b : ℕ) := (F b).filter fun d=>¬test b d

theorem receipts (F : Menu) : Refines F (menu F) := by
  apply IndependentParentFrontier.filter_paid F test
  intro P inv b below d hit
  let s:=((b+12).log2-770)/54
  obtain ⟨hb,hd,ok⟩:=hit
  change b=B (9*s) at hb
  change d=c (9*s) at hd
  change Nat.powMod 2 (781+54*s) (3^172)=70247 at ok
  rw [hd];rw [hb] at below
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 17≤781+54*s by omega)
  apply actual inv s _ below
  apply (Nat.modEq_iff_dvd' (show 70247≤(2:ℕ)^(781+54*s) by omega)).mp
  change 70247%(3^172)=2^(781+54*s)%(3^172)
  rw [Nat.mod_eq_of_lt (by decide +kernel : 70247<(3:ℕ)^172),←Nat.powMod_def,ok]

theorem strict (u : ℕ) :
    let s:=AdjacentReversePhase.wall u
    let b:=B (9*s)
    let d:=c (9*s)
    d∈IndependentRootGuard.guarded ExactEvenGateCriterion.accepts
      (MersenneNamedReceipt.menu SingleBottomPrice.frontier) b ∧
    d∉IndependentRootGuard.guarded ExactEvenGateCriterion.accepts
      (menu (MersenneNamedReceipt.menu SingleBottomPrice.frontier)) b := by
  let s:=AdjacentReversePhase.wall u
  let t:=(9*s-7)/11
  obtain ⟨_,res,large⟩:=AdjacentReversePhase.wall_row u
  change s%11=2 at res
  change 112 ≤ s at large
  have eq : 9*s=7+11*t := by unfold t;omega
  have late : 20≤t := by unfold t;omega
  have no:=MixedForwardWall.rejected t late
  rw [MixedForwardWall.shape,←eq] at no
  have old:=MersenneNamedReceipt.survives t late
  change c (7+11*t)∈IndependentRootGuard.guarded ExactEvenGateCriterion.accepts SingleBottomPrice.frontier (B (7+11*t)) at old
  rw [←eq] at old
  have huge:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 4 ≤ a (9*s) by unfold a;omega)
  have addr : B (9*s)+12=2^(a (9*s)) := by unfold B;omega
  have ix : (a (9*s)-770)/54=s := by unfold a;omega
  change _∈IndependentRootGuard.guarded _ _ (B (9*s)) ∧ _∉IndependentRootGuard.guarded _ _ (B (9*s))
  simp only [IndependentRootGuard.guarded,no,Bool.false_eq_true,ite_false] at old ⊢
  obtain ⟨oldMember,short⟩:=mem_filter.mp old
  constructor
  · apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨oldMember,?_⟩,short⟩
    intro hit
    unfold MersenneNamedReceipt.test at hit
    simp only [addr,Nat.log2_two_pow,ix] at hit
    exact Bool.noConfusion ((AdjacentReversePhase.misses u).symm.trans hit.2.2)
  intro keep
  apply (mem_filter.mp (mem_filter.mp keep).1).2
  change test (B (9*s)) (c (9*s))
  unfold test
  simp only [addr,Nat.log2_two_pow,ix]
  refine ⟨True.intro,True.intro,?_⟩
  rw [Nat.powMod_def]
  have phase:=AdjacentReversePhase.residue (334834+360448*u)
  change 2^(781+54*s)%(3^172)=70247%(3^172) at phase
  rwa [Nat.mod_eq_of_lt (by decide +kernel : 70247<(3:ℕ)^172)] at phase

#print axioms strict
#print axioms actual
#print axioms each
#print axioms receipts
end CollatzConjecture.AdjacentReversePurchase
