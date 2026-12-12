import Collatz.Community.Ledger.GrowingFourthWordGeometry
import Collatz.Community.Ledger.FundedPopulationLedger

namespace CollatzConjecture.GrowingFourthWordPairs
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open EvenCoverParentDensity (Accepted)
open GrowingFourthWordGeometry (exponent gate parent)
open IndependentParentFrontier (Q)
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1500

def scale (w : ℕ) := 1+81*w
def originalCoeff : ℕ := 23698162860765431943225
def parentCoeff (w k : ℕ) := originalCoeff*scale w+81*k

private theorem repeat_residue (A M B E : ℕ) (base : A%M=E) (step : E*B%M=E) (t : ℕ) :
    A*B^t%M=E := by
  induction t with
  | zero => simpa using base
  | succ t ih =>
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_mod, ih, Nat.mul_mod_mod]
    exact step

private theorem exponent_parts (s : ℕ) : 2^exponent s = 2^1110*(2^594)^s := by
  unfold exponent
  rw [pow_add, pow_mul]

theorem gate_address (s w : ℕ) :
    let g := gate s (scale w)
    g=298+3456*(g/3456) ∧ (g/3456)%9=4 ∧ (g/3456)%131072=87380 := by
  let n := 1584*2^exponent s
  let A := 4076863488
  have base : n%A=754974720 := by
    unfold n
    rw [exponent_parts, ← mul_assoc]
    exact repeat_residue _ _ _ _ (by decide +kernel) (by decide +kernel) s
  have phase : (n*scale w)%A=754974720 := by
    rw [← Nat.mod_mul_mod n (scale w) A, base]
    unfold scale
    rw [mul_add, mul_one, ← mul_assoc]
    rw [show (754974720:ℕ)*81*w=A*(15*w) by unfold A; ring]
    rw [Nat.add_mul_mod_self_left]
    decide +kernel
  have raw := Nat.mod_add_div (n*scale w) A
  rw [phase] at raw
  let z := n*scale w/A
  have form : gate s (scale w)=754970410+4076863488*z := by
    unfold gate
    change n*scale w-4310=754970410+4076863488*z
    change 754974720+4076863488*z=n*scale w at raw
    rw [← raw]; omega
  have idx (z : ℕ) : (754970410+4076863488*z)/3456=218452+1179648*z := by
    rw [show 754970410+4076863488*z=754970410+3456*(1179648*z) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0<3456)]
  dsimp only
  rw [form, idx]
  exact ⟨by omega, by omega, by omega⟩

theorem parent_address (s w k : ℕ) :
    ∃ z, parent s (parentCoeff w k)=2555803+5308416*z := by
  let A := 5308416
  let n := 2^exponent s
  have base : n%A=1441792 := by
    unfold n
    rw [exponent_parts]
    exact repeat_residue _ _ _ _ (by decide +kernel) (by decide +kernel) s
  have form : parentCoeff w k=originalCoeff+81*(originalCoeff*w+k) := by
    unfold parentCoeff scale
    ring
  have phase : (n*parentCoeff w k)%A=2555904 := by
    rw [← Nat.mod_mul_mod n (parentCoeff w k) A, base, form, mul_add, ← mul_assoc 1441792 81]
    rw [show (1441792:ℕ)*81*(originalCoeff*w+k)=A*(22*(originalCoeff*w+k)) by unfold A; ring]
    rw [Nat.add_mul_mod_self_left]
    decide +kernel
  have raw := Nat.mod_add_div (n*parentCoeff w k) A
  rw [phase] at raw
  let z := n*parentCoeff w k/A
  refine ⟨z,?_⟩
  unfold parent
  change n*parentCoeff w k-101=2555803+5308416*z
  change 2555904+5308416*z=n*parentCoeff w k at raw
  rw [← raw]; omega

/-- Both physical coordinates lie outside the literal row-314 caller class. -/
theorem addresses_off_row314 (s w k : ℕ) :
    gate s (scale w) % 288 = 10 ∧ parent s (parentCoeff w k) % 288 = 91 := by
  let g := gate s (scale w)
  have gd : g=298+3456*(g/3456) := (gate_address s w).1
  obtain ⟨z,bz⟩ := parent_address s w k
  constructor
  · change g%288=10
    omega
  · rw [bz]
    omega

private theorem rejectGate {g : ℕ}
    (inside : ∀ j ≤ max 768 g.log2, 2 < shortcutStep^[j] g ∧
      g+288 < 196609*shortcutStep^[j] g ∧ shortcutStep^[j] g ≠ shortcutStep^[j] (9*g-1)) :
    Accepted g≠true ∧ ScaledResidualRecursion.smaller g=false := by
  constructor
  · intro yes
    rcases Bool.or_eq_true_iff.mp yes with ready|meet
    · obtain ⟨j,mem,ok⟩ := List.any_eq_true.mp ready
      have lim := List.mem_range.mp mem
      change j < max 768 g.log2+1 at lim
      have wall := (inside j (by omega)).2.1
      obtain ⟨_,_,cash,_⟩ := of_decide_eq_true ok
      have coef := Nat.mul_le_mul_right (shortcutStep^[j] g)
        (by decide +kernel : 196609≤CommonRankParentTail.budget)
      omega
    obtain ⟨j,mem,ok⟩ := List.any_eq_true.mp meet
    have lim := List.mem_range.mp mem
    change j < max 768 g.log2+1 at lim
    obtain ⟨big,_,off⟩ := inside j (by omega)
    rcases of_decide_eq_true ok with eq|⟨low,_⟩|⟨low,_⟩
    · exact off eq
    · omega
    · omega
  apply Bool.eq_false_iff.mpr
  intro paid
  obtain ⟨j,mem,ok⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp paid).1
  have lim := List.mem_range.mp mem
  change j < max 768 g.log2+1 at lim
  have wall := (inside j (by omega)).2.1
  obtain ⟨_,cost⟩ := of_decide_eq_true ok
  unfold ExactEvenGatePrice.last at cost
  omega

theorem budget (s w k : ℕ) (within : 81*k ≤ originalCoeff*scale w) :
    let g := gate s (scale w)
    let b := parent s (parentCoeff w k)
    Bottom b ∧ W b=81000*b ∧ g<b ∧ 1460*W b<W g ∧ W g≤5462*W b := by
  let g := gate s (scale w)
  let b := parent s (parentCoeff w k)
  have addr := parent_address s w k
  obtain ⟨z,hz⟩ := addr
  change b=2555803+5308416*z at hz
  have bot : Bottom b := Or.inr (Or.inl (by rw [hz]; omega))
  have feeB : W b=81000*b := MersenneAdjacentPrice.exact_fee (by
    right
    refine ⟨by rw [hz]; omega, ?_, by rw [hz]; omega⟩
    rintro ⟨j,eq⟩
    norm_num at eq
    rw [hz] at eq
    omega)
  have src : g=EightGateMixedRow.source (g/3456) := (gate_address s w).1
  have feeG : W g=ExactEvenGatePrice.rate*g := by rw [src]; exact EightGateOuterPurchase.price _
  refine ⟨bot,feeB,?_⟩
  rw [feeB,feeG,show ExactEvenGatePrice.rate=4847351494247474857508864000 by decide +kernel]
  have band (x y : ℕ) (p : 4310<x)
      (lo : 23698162860765431943225*x ≤ y) (hi : y ≤ 47396325721530863886450*x) :
      let r := 1584*x-4310
      let z := y-101
      r<z ∧ 1460*(81000*z)<4847351494247474857508864000*r ∧
        4847351494247474857508864000*r≤5462*(81000*z) := by
    clear * - p lo hi
    dsimp
    omega
  let x := 2^exponent s*scale w
  let y := 2^exponent s*parentCoeff w k
  have big : 4310<x := calc
    _ < (2:ℕ)^13 := by decide
    _ ≤ 2^exponent s := Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)
    _ ≤ x := Nat.le_mul_of_pos_right _ (by unfold scale; omega)
  have left : originalCoeff*x≤y := by
    have lo : originalCoeff*scale w ≤ parentCoeff w k := by unfold parentCoeff; omega
    unfold x y
    rw [show originalCoeff*(2^exponent s*scale w)=2^exponent s*(originalCoeff*scale w) by ring]
    exact Nat.mul_le_mul_left _ lo
  have right : y≤(2*originalCoeff)*x := by
    have hi : parentCoeff w k ≤ (2*originalCoeff)*scale w := by
      rw [parentCoeff, mul_assoc]
      omega
    unfold x y
    rw [show (2*originalCoeff)*(2^exponent s*scale w)=2^exponent s*((2*originalCoeff)*scale w) by ring]
    exact Nat.mul_le_mul_left _ hi
  have sh : g=1584*x-4310 := by unfold g gate x; rw [mul_assoc]
  have bh : b=y-101 := rfl
  have left' : 23698162860765431943225*x≤y := left
  have right' : y≤47396325721530863886450*x := by
    rw [← show 2*originalCoeff=47396325721530863886450 by decide +kernel]
    exact right
  have funded := band x y big left' right'
  change (1584*x-4310)<(y-101) ∧
    1460*(81000*(y-101))<4847351494247474857508864000*(1584*x-4310) ∧
    4847351494247474857508864000*(1584*x-4310)≤5462*(81000*(y-101)) at funded
  rw [← sh, ← bh] at funded
  exact funded

/-- Payment holds for every cofactor at a fixed scale, including beyond the strict old-membership range. -/
theorem uniform_payment {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (s w k : ℕ) (within : 81*k≤originalCoeff*scale w)
    (below : TriplingAgreementBelowWith W P (parent s (parentCoeff w k))) :
    Q P (gate s (scale w)) := by
  let g := gate s (scale w)
  let b := parent s (parentCoeff w k)
  let q := g/3456
  have address := gate_address s w
  have shape : g=EightGateMixedRow.source q := address.1
  have ph : q%9=4 := address.2.1
  have rate : FourthWordBook.gain q=5462 := by unfold FourthWordBook.gain; split <;> omega
  have bounded : W g≤5462*W b := (budget s w k within).2.2.2.2
  have fits : W (EightGateMixedRow.source q)≤FourthWordBook.gain q*W b := by
    rw [← shape, rate]
    exact bounded
  change Q P g
  rw [shape]
  exact FourthWordPurchase.pay inv (B:=b) fits below

private theorem firstFrontier {g b : ℕ} (bot : Bottom b) (small : g<b)
    (low : 1460*W b<W g) (high : W g≤5462*W b)
    (address : g=298+3456*(g/3456) ∧ (g/3456)%9=4 ∧ (g/3456)%131072=87380)
    (off : Accepted g≠true ∧ ScaledResidualRecursion.smaller g=false) :
    g∈SingleBottomPrice.frontier b ∧ g∉FourthWordPurchase.frontier b := by
  let q := g/3456
  have phase : g%3456=298 := by have sh := address.1; change g=298+3456*q at sh; omega
  have d9 : q%9=4 := address.2.1
  have d131 : q%131072=87380 := address.2.2
  have d16 : q%16384=5460 := by omega
  have oneOff : ¬ OneBottomTransport.hit q := by
    unfold OneBottomTransport.hit
    rw [d131,d16]
    decide +kernel
  have deep : DeepTypedWords.gain q=576 := by unfold DeepTypedWords.gain; split <;> omega
  have prior : ThirdTypedWords.gain q=1460 := by unfold ThirdTypedWords.gain; split <;> omega
  have paid : FourthWordBook.gain q=5462 := by unfold FourthWordBook.gain; split <;> omega
  have top := (ScaledOuterTrajectories.compact bot).2.1
  change b≤ScaledOuterTrajectories.top b at top
  have cash : W b≤W g := by omega
  have initial : g∈ScaledResidualRecursion.frontier b := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,cash,off.1⟩,off.2⟩
  have past : g∈EightGateOuterPurchase.frontier b := mem_filter.mpr ⟨initial,by rintro ⟨_,bad⟩;omega⟩
  have old : g∈DeepTypedPurchase.frontier b := mem_filter.mpr ⟨past,by
    rintro ⟨_,bad⟩;change W g≤DeepTypedWords.gain q*W b at bad;rw [deep] at bad;omega⟩
  have third : g∈ThirdTypedPurchase.frontier b := mem_filter.mpr ⟨old,by
    rintro ⟨_,bad⟩;change W g≤ThirdTypedWords.gain q*W b at bad;rw [prior] at bad;omega⟩
  constructor
  · apply mem_filter.mpr
    refine ⟨third,?_⟩
    rintro ⟨_,hit,_⟩
    exact oneOff hit
  intro kept
  exact (mem_filter.mp kept).2 ⟨phase,by change W g≤FourthWordBook.gain q*W b;rw [paid];exact high⟩

theorem win (s w k : ℕ) (small : w<2^s) (within : 81*k≤originalCoeff*scale w) :
    let g := gate s (scale w)
    let b := parent s (parentCoeff w k)
    g∈HeightTwoLargeFrontier.frontier b ∧ g∉FundedFullFrontier.frontier b := by
  let g := gate s (scale w)
  let b := parent s (parentCoeff w k)
  have phase := gate_address s w
  have addr := parent_address s w k
  obtain ⟨bot,fee,less,low,high⟩ := budget s w k within
  change Bottom b at bot
  change g<b at less
  have pos : 0<scale w := by unfold scale; omega
  have short : scale w<2^(s+7) := by
    rw [pow_add]
    have p := Nat.two_pow_pos s
    unfold scale
    omega
  have kpos : 0<parentCoeff w k := by unfold parentCoeff; exact Nat.add_pos_left (Nat.mul_pos (by decide +kernel) pos) _
  have kshort : parentCoeff w k<2^(s+83) := by
    have near : parentCoeff w k≤(2*originalCoeff)*scale w := by
      rw [parentCoeff,mul_assoc]
      omega
    have lim := Nat.mul_lt_mul_of_pos_left short (by decide +kernel : 0<2*originalCoeff)
    have grow : (2*originalCoeff)*2^(s+7)≤2^(s+83) := by
      rw [show s+83=76+(s+7) by omega,pow_add (2:ℕ) 76 (s+7)]
      exact Nat.mul_le_mul_right _ (by decide +kernel : 2*originalCoeff≤2^76)
    exact near.trans_lt (lim.trans_le grow)
  have gInside := fun j lim => GrowingFourthWordGeometry.gate_inside s (scale w) j pos short lim
  have bInside := fun j lim => GrowingFourthWordGeometry.parent_inside s (parentCoeff w k) j kpos kshort lim
  obtain ⟨init,removed⟩ := firstFrontier bot less low high phase (rejectGate gInside)
  have unlike (p : ℕ) : b≠MixedNamedEvenHelper.B (9*p) := by
    have powLarge := Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
      (show 4≤MixedNamedEvenHelper.a (9*p) by unfold MixedNamedEvenHelper.a;omega)
    have no := FundedPopulationLedger.not_power addr (MixedNamedEvenHelper.a (9*p))
    unfold MixedNamedEvenHelper.B
    omega
  have named : g∈MixedCurrentParentUnion.callbacks b :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨init,fun h=>unlike _ h.1⟩,fun h=>unlike _ h.1⟩
  obtain ⟨i,lim,eq⟩ := IndependentParentEndpoints.attains b (IndependentParentEndpoints.horizon b)
  have bound := (bInside i lim).2.1
  change b+288<128*shortcutStep^[i] b at bound
  rw [eq] at bound
  have lower : IndependentParentEndpoints.least b (IndependentParentEndpoints.horizon b)≤
      ReverseTypedFrontier.size b := le_max_left ..
  have cap : g<196609*ReverseTypedFrontier.size b := by omega
  constructor
  · change g∈BoundedRepresentativePurchase.guarded HeightTwoLargeFrontier.root MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size b
    have off : HeightTwoLargeFrontier.root b=false :=
      FundedPopulationLedger.old_root_off addr (FundedPopulationLedger.exact_off bot fee bInside)
    simp only [BoundedRepresentativePurchase.guarded,off,Bool.false_eq_true,ite_false]
    exact mem_filter.mpr ⟨named,cap⟩
  intro kept
  exact removed (mem_filter.mpr ⟨init,(mem_filter.mp kept).2⟩)

/-- Every cofactor in the named multiplier class occurs after a sufficient binary scale. -/
theorem every_cofactor (w k : ℕ) (within : 81*k≤originalCoeff*scale w) :
    ∃ s, let g:=gate s (scale w); let b:=parent s (parentCoeff w k)
      g∈HeightTwoLargeFrontier.frontier b ∧ g∉FundedFullFrontier.frontier b := by
  exact ⟨w,win w w k (Nat.lt_two_pow_self (n:=w)) within⟩

#print axioms gate_address
#print axioms parent_address
#print axioms addresses_off_row314
#print axioms budget
#print axioms uniform_payment
#print axioms win
#print axioms every_cofactor
end CollatzConjecture.GrowingFourthWordPairs
