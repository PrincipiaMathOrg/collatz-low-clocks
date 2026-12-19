import Collatz.Community.Ledger.HeightTwoChainFrontier

namespace CollatzConjecture.HeightTwoWideStrict
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private book from Collatz.Community.Ledger.HeightTwoLargeWall

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 50000

def exponent (k : ℕ) := 2758+39366*k
def source (k : ℕ) := 2^(exponent k)-78
def witness (k : ℕ) := AllDyadicPhysicalGates.gate (exponent k-10)

private theorem shape (k : ℕ) : source k+78=2^(exponent k) := by
  have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤exponent k by unfold exponent;omega)
  unfold source
  omega

private theorem ternary_power (k : ℕ) : (2:ℕ)^(exponent k) ≡ 12709888 [MOD 59049] := by
  have base : (2:ℕ)^2758 ≡ 12709888 [MOD 59049] := by decide +kernel
  have period : (2:ℕ)^39366 ≡ 1 [MOD 59049] := by decide +kernel
  unfold exponent
  rw [pow_add,pow_mul]
  simpa only [one_pow,Nat.mul_one] using base.mul (period.pow k)

private theorem physical_power (k : ℕ) : (2:ℕ)^(exponent k)%30233088=12709888 := by
  have even : (2:ℕ)^(exponent k) ≡ 12709888 [MOD 512] := by
    change (2:ℕ)^(exponent k)%512=0
    exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (show 9≤exponent k by unfold exponent;omega))
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (512:ℕ).Coprime 59049)).mp
    ⟨even,ternary_power k⟩

private theorem legacy_power (k : ℕ) : (2:ℕ)^(exponent k)%147456=65536 := by
  have even : (2:ℕ)^(exponent k) ≡ 65536 [MOD 16384] := by
    change (2:ℕ)^(exponent k)%16384=0
    exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (show 14≤exponent k by unfold exponent;omega))
  have odd : (2:ℕ)^(exponent k) ≡ 65536 [MOD 9] := by
    exact ((ternary_power k).of_dvd (by decide : (9:ℕ)∣59049)).trans (by decide +kernel)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (16384:ℕ).Coprime 9)).mp ⟨even,odd⟩

theorem residues (k : ℕ) :
    source k%1152=946 ∧ (source k/1152)%13122=11032 ∧
    (source k/1152)%972=340 ∧ source k%147456=65458 := by
  have a := physical_power k
  have b := legacy_power k
  have s := shape k
  omega

theorem parent_form (k : ℕ) : source k=HeightTwoLiteralPrice.parent (source k/1152) := by
  have r := (residues k).1
  unfold HeightTwoLiteralPrice.parent
  omega

private theorem bot (k : ℕ) : Bottom (source k) := by
  have r := (residues k).1
  exact Or.inr (Or.inr (by omega))

private theorem budget (k : ℕ) : W (source k)=16384000*source k := by
  conv_lhs => rw [parent_form,HeightTwoLiteralPrice.price]
  rw [←parent_form]

private theorem not_mixed (k e : ℕ) : source k+12≠2^e := by
  have cap := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (show 30≤exponent k-1 by unfold exponent;omega)
  have half : (2:ℕ)^(exponent k)=2*2^(exponent k-1) := by
    calc
      _ = 2^(1+(exponent k-1)) := congrArg (fun z : ℕ => (2:ℕ)^z) (by unfold exponent;omega)
      _ = _ := by rw [pow_add];rfl
  intro same
  have s := shape k
  have small : (2:ℕ)^e < 2^(exponent k) := by omega
  have less := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp small
  have upper := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show e≤exponent k-1 by omega)
  omega

private theorem horizon (k : ℕ) : IndependentParentEndpoints.horizon (source k)<exponent k := by
  have eq := shape k
  have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (show 32≤exponent k by unfold exponent;omega)
  have log : (source k).log2<exponent k := (Nat.log2_lt (by omega)).mpr (by omega)
  unfold IndependentParentEndpoints.horizon exponent at *
  omega

private theorem reflected (k j : ℕ) (lim : j≤exponent k) :
    source k≤78*shortcutStep^[j] (source k) := by
  apply ExactGateReflection.bound (d:=78) (by decide)
  rw [shape]
  exact pow_dvd_pow 2 lim

private theorem apart (k j : ℕ) (lim : j≤exponent k) :
    shortcutStep^[j] (source k)≠shortcutStep^[j] (9*source k-1) := by
  obtain ⟨lo,hi,sep⟩ := SignedPairSeparation.orbit (book:=book) (M:=1054)
    (s:=78) (z:=703) (by decide +kernel) (by decide +kernel) (exponent k)
  have eq := shape k
  have pp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (show 32≤exponent k by unfold exponent;omega)
  exact SignedPairSeparation.apart (by decide : 0<78) eq (by omega) lo hi sep lim

theorem exact_rejected (k : ℕ) : ExactEvenGateCriterion.accepts (source k)=false := by
  let b:=source k
  have huge : 156 < b := by
    have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤exponent k by unfold exponent;omega)
    have eq := shape k
    change 156<source k
    omega
  have cutoff : max 768 b.log2 < exponent k := horizon k
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (ExactEvenGateCriterion.normal (bot k)).mp yes with contact|pair
  · obtain ⟨j,mem,hit⟩ := List.any_eq_true.mp contact
    have lim : j ≤ max 768 b.log2 := by
      have h := List.mem_range.mp mem
      change j < max 768 b.log2+1 at h
      omega
    have floor : b≤78*shortcutStep^[j] b := reflected k j (lim.trans cutoff.le)
    have sep : shortcutStep^[j] b≠shortcutStep^[j] (9*b-1) := apart k j (lim.trans cutoff.le)
    rcases of_decide_eq_true hit with eq|⟨one,_⟩|⟨two,_⟩
    · exact sep eq
    · change shortcutStep^[j] b=1 at one
      omega
    · change shortcutStep^[j] b=2 at two
      omega
  obtain ⟨j,lim,pos,cheap⟩ := (ExactEvenGateCriterion.arm_iff _ _).mp pair.1
  let x := shortcutStep^[j] b
  have floor : b≤78*x := reflected k j (lim.trans cutoff.le)
  have posx : 0<x := pos
  change ExactEvenGatePrice.rate*ExactEvenGatePrice.last x<W b at cheap
  have inside : 10+288*x<196609*x := by omega
  have gate := ((ExactEvenGatePrice.maximum posx).2 x).mp inside
  have factor := Nat.mul_le_mul_right (ExactEvenGatePrice.last x)
    (by decide +kernel : 16384000*78≤ExactEvenGatePrice.rate)
  have fee : W b=16384000*b := budget k
  omega

theorem old_root_false (k : ℕ) : HeightTwoLargeFrontier.root (source k)=false := by
  let b := source k
  let q := b/1152
  obtain ⟨row,qmod,_,res⟩ := residues k
  have physical : b=HeightTwoLiteralPrice.parent q := parent_form k
  have power := not_mixed k (b+12).log2
  have first : OriginalPaidCallers.bought b=false := by
    unfold OriginalPaidCallers.bought;apply decide_eq_false;intro ok;exact power ok.1
  have second : MixedAllElevenPurchase.covered b=false := by
    unfold MixedAllElevenPurchase.covered;apply decide_eq_false;intro ok;exact power ok.1
  have third : OriginalSinglePurchase.covers b=false := by
    unfold OriginalSinglePurchase.covers;apply decide_eq_false;intro ok;exact power ok.1
  have zero : OriginalZeroFrontier.covers b=false := by
    unfold OriginalZeroFrontier.covers;apply decide_eq_false;intro ok;exact power ok.1
  have eligible : ¬3^171∣32*b-5 := by
    rintro bad
    obtain ⟨j,h⟩ := (by decide +kernel : (27:ℕ)∣3^171).trans bad
    change q%13122=11032 at qmod
    unfold HeightTwoLiteralPrice.parent at physical
    omega
  have anchor : CommonPredecessorWallet.hit b=false := decide_eq_false eligible
  have two : OriginalTwoRowDonation.covered b=false := by
    unfold OriginalTwoRowDonation.covered
    apply decide_eq_false
    change b%1152=946 at row
    change b%147456=65458 at res
    omega
  have six : TernaryDonorGuard.covered b=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨s,mem,h⟩ := List.any_eq_true.mp yes
    have rem : b%s.span=s.base := of_decide_eq_true h
    have eq : b=TernaryDonorWords.source s (b/s.span) := by
      unfold TernaryDonorWords.source
      rw [←rem]
      exact (Nat.mod_add_div ..).symm
    have other := (TernaryDonorWords.prices mem (b/s.span)).2.2.1
    rw [←eq] at other
    change b%1152=946 at row
    omega
  have oldBook : HeightTwoLargePurchase.covered b=false := by
    rw [physical,HeightTwoLargePurchase.covered_parent,←HeightTwoLargeBook.periodic q]
    have short : q%2187=97 := by omega
    rw [short]
    decide +kernel
  have exactOff : ExactEvenGateCriterion.accepts b=false := exact_rejected k
  change HeightTwoLargeFrontier.root b=false
  simp [HeightTwoLargeFrontier.root,HeightTwoLargeFrontier.previous,OriginalZeroFrontier.root,
    MixedCurrentParentUnion.root,TernaryDonorGuard.root,MixedPredecessorGuard.root,
    exactOff,anchor,six,two,first,second,third,zero,oldBook]

private theorem geometry (k : ℕ) : source k≤8*witness k ∧
    witness k<196609*ReverseTypedFrontier.size (source k) := by
  let b := source k
  let z := (2:ℕ)^(exponent k-10)
  have pp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (show 32≤exponent k-10 by unfold exponent;omega)
  have split : (2:ℕ)^(exponent k)=1024*z := by
    change (2:ℕ)^(exponent k)=2^10*2^(exponent k-10)
    rw [←pow_add]
    congr 1
    unfold exponent
    omega
  have eq := shape k
  have w : witness k=243*z-1430 := rfl
  obtain ⟨j,lim,small⟩ := IndependentParentEndpoints.attains b (IndependentParentEndpoints.horizon b)
  have upto : IndependentParentEndpoints.horizon b<exponent k := horizon k
  have floor : b≤78*shortcutStep^[j] b := reflected k j (lim.trans upto.le)
  rw [small] at floor
  have size : IndependentParentEndpoints.least b (IndependentParentEndpoints.horizon b)≤
      ReverseTypedFrontier.size b := le_max_left ..
  change b+78=2^(exponent k) at eq
  change b≤8*witness k ∧ witness k<196609*ReverseTypedFrontier.size b
  omega

theorem root_false (k : ℕ) : HeightTwoChainFrontier.root (source k)=false := by
  let q := source k/1152
  have oldChain : HeightTwoChainBook.covered (source k)=false := by
    rw [parent_form,HeightTwoChainBook.covered_parent,←HeightTwoChainBook.periodic q]
    change HeightTwoChainBook.accepts ((source k/1152)%13122)=false
    rw [(residues k).2.1]
    decide +kernel
  simp [HeightTwoChainFrontier.root,oldChain,old_root_false k]

theorem witness_remains (k : ℕ) : witness k∈HeightTwoChainFrontier.frontier (source k) := by
  let b:=source k
  let w:=witness k
  have small : 769≤exponent k-10 := by unfold exponent;omega
  obtain ⟨wide,short⟩:=geometry k
  change b≤8*w at wide
  change w<196609*ReverseTypedFrontier.size b at short
  have enough : W b≤ExactEvenGatePrice.rate*w := by
    have price : W b=16384000*b := budget k
    have fee := Nat.mul_le_mul_right w (by decide +kernel : 16384000*8≤ExactEvenGatePrice.rate)
    omega
  have top := (ReverseTypedFrontier.short b).trans (IndependentParentFrontier.cap_le_top (bot k))
  have raw := EveryHeightThreeCut.old (b:=b) (p:=exponent k-10) small enough (by
    change w<196609*ScaledOuterTrajectories.top b
    omega)
  have phase : w%3456=2026 := AllDyadicPhysicalGates.phase _ small
  have receipt := IndependentTypedFrontier.keep b w raw (by omega)
  have named : w∈MixedCurrentParentUnion.callbacks b := MixedCurrentStrict.remaining receipt (by omega)
  have cannot_buy : ¬MixedSecondGuardedCriterion.Buy W b w := by
    rintro ⟨e,_,_⟩
    let t := MixedSecondGuardedCriterion.index w
    change 243*2^(exponent k-10)-1430=243*2^(MixedSecondTrajectory.m t)-1430 at e
    have l := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤exponent k-10 by unfold exponent;omega)
    have r := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤MixedSecondTrajectory.m t by unfold MixedSecondTrajectory.m;omega)
    have same : (2:ℕ)^(exponent k-10)=2^(MixedSecondTrajectory.m t) := by omega
    have clocks := Nat.pow_right_injective (by decide : (2:ℕ)≤2) same
    unfold exponent MixedSecondTrajectory.m at clocks
    omega
  have guard := root_false k
  change w∈BoundedRepresentativePurchase.guarded HeightTwoChainFrontier.root
    HeightTwoChainWall.callbacks ReverseTypedFrontier.size b
  change HeightTwoChainFrontier.root b=false at guard
  simp only [BoundedRepresentativePurchase.guarded,guard,Bool.false_eq_true,ite_false]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨named,cannot_buy⟩,short⟩

/-- Every natural threshold is attained by this family. -/
theorem cofinal (n : ℕ) : n ≤ source n := by
  have h : n + 78 ≤ exponent n := by unfold exponent; omega
  have g : exponent n < 2 ^ exponent n := Nat.lt_pow_self (by decide)
  unfold source
  omega

#print axioms residues
#print axioms cofinal
#print axioms exact_rejected
#print axioms old_root_false
#print axioms witness_remains
end CollatzConjecture.HeightTwoWideStrict
