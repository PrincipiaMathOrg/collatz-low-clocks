import Collatz.Community.Ledger.FundedPopulationResidual

namespace CollatzConjecture.FundedPopulationCompanion
open Finset Function TriplingNineStackedThree EvenCoverActualParent
open FundedPopulationStrip (a E K b)
open AllDyadicPhysicalGates (gate)
open IndependentParentFrontier (Q)
open private cheap_actual224 from Collatz.Community.Ledger.ThreeExtendedSkipRank
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2500

def p (m : ℕ) := a m + E m + 67

def highBand (n : ℕ) :=
  (range (2^(MixedParityMesh.cut n))).filter fun v =>
    49 * 2^(MixedParityMesh.cut n) ≤ 64*v ∧ v%27 = 1

private theorem bandSize (n : ℕ) : 15*2^(MixedParityMesh.cut n) ≤ 1728*(highBand n).card+3456 := by
  let Y := 2^(MixedParityMesh.cut n)
  let M := (15*Y-1728)/1728
  let f (i : ℕ) := 1+27*((49*Y+1727)/1728+i)
  have inc : (range M).card ≤ (highBand n).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have sm := mem_range.mp hi
      apply mem_filter.mpr
      change f i∈range Y ∧ 49*Y≤64*f i ∧ f i%27=1
      dsimp [M] at sm
      dsimp [f]
      exact ⟨mem_range.mpr (by omega),by omega,by omega⟩
    · intro i _ j _ eq
      dsimp [f] at eq
      omega
  rw [card_range] at inc
  change 15*Y≤_
  dsimp [M] at inc
  omega

def retained (m : ℕ) := highBand (9*m) \
  MixedParityMesh.both (3^(FundedPopulationStrip.lower m)*K) 1
    (3^(FundedPopulationStrip.upper m)*K) 10 (9*m)

theorem retained_info {m v : ℕ} (mem : v∈retained m) :
    v∈FundedPopulationHorizon.good m ∧ 49*2^(E m)≤64*v := by
  have eq : MixedParityMesh.cut (9*m)=E m := by unfold MixedParityMesh.cut E;omega
  obtain ⟨inside,free⟩:=mem_sdiff.mp mem
  obtain ⟨upper,lower,phase⟩:=mem_filter.mp inside
  rw [eq] at lower
  refine ⟨?_,lower⟩
  apply mem_sdiff.mpr
  refine ⟨mem_filter.mpr ⟨upper,?_,phase⟩,free⟩
  rw [eq]
  omega

theorem many {m : ℕ} (large : 2^22≤9*m) : 2^(E m)≤4096*(retained m).card := by
  have k : Odd K := by decide
  have low : Odd (3^(FundedPopulationStrip.lower m)*K) := (Odd.pow (by decide : Odd (3:ℕ))).mul k
  have high : Odd (3^(FundedPopulationStrip.upper m)*K) := (Odd.pow (by decide : Odd (3:ℕ))).mul k
  have pop := bandSize (9*m)
  have loss := MixedParityMesh.total low high 1 10 large
  have subtotal : (highBand (9*m)).card ≤ (retained m).card+
      (MixedParityMesh.both (3^(FundedPopulationStrip.lower m)*K) 1
        (3^(FundedPopulationStrip.upper m)*K) 10 (9*m)).card := by
    rw [retained,card_sdiff_add_card]
    exact card_le_card (subset_union_left ..)
  have eq : MixedParityMesh.cut (9*m)=E m := by unfold MixedParityMesh.cut E;omega
  rw [eq] at pop loss
  have largePow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 20≤E m by unfold E;omega)
  omega

private theorem physical_linear (X Y : ℕ) (lower : 49*Y≤64*X) (upper : X<Y) (ybig : 1500<Y) :
    23698162860765431943225*X-101 ≤ 243*(147573952589676412928*Y)-1430 ∧
    243*(147573952589676412928*Y)-1430 < 2*(23698162860765431943225*X-101)+1430 ∧
    100*(147573952589676412928*Y) ≤ 23698162860765431943225*X-101 := by
  exact ⟨by omega,by omega,by omega⟩

theorem physical_window {m v : ℕ} (np : 0 < m) (mem : v∈retained m) :
    b m v≤gate (p m) ∧ gate (p m)<2*b m v+1430 ∧ 100*2^(p m)≤b m v := by
  obtain ⟨good,high⟩:=retained_info mem
  obtain ⟨hi,_,_,_⟩:=FundedPopulationHorizon.info np good
  let X:=2^(a m)*v
  let Y:=2^(a m+E m)
  have lower : 49*Y ≤ 64*X := by
    dsimp [X,Y]
    rw [pow_add]
    calc
      _ = 2^(a m)*(49*2^(E m)) := by ring
      _ ≤ 2^(a m)*(64*v) := Nat.mul_le_mul_left _ high
      _ = _ := by ring
  have upper : X < Y := by unfold X Y;rw [pow_add];exact Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos _)
  have ybig : 1500<Y := (by decide : 1500<(2:ℕ)^11).trans_le
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold a;omega : 11≤a m+E m))
  have hb : b m v=K*X-101 := by simp only [b,X,Nat.mul_assoc]
  have gp : (2:ℕ)^(p m)=147573952589676412928*Y := by
    change (2:ℕ)^(a m+E m+67)=147573952589676412928*2^(a m+E m)
    rw [pow_add,show (2:ℕ)^67=147573952589676412928 by decide +kernel,Nat.mul_comm]
  have gateForm : gate (p m)=243*(147573952589676412928*Y)-1430 :=
    congrArg (fun x : ℕ => 243*x-1430) gp
  have facts := physical_linear X Y lower upper ybig
  refine ⟨?_,?_,?_⟩
  · calc
      b m v = 23698162860765431943225*X-101 := hb
      _ ≤ 243*(147573952589676412928*Y)-1430 := facts.1
      _ = gate (p m) := gateForm.symm
  · calc
      gate (p m) = 243*(147573952589676412928*Y)-1430 := gateForm
      _ < 2*(23698162860765431943225*X-101)+1430 := facts.2.1
      _ = 2*b m v+1430 := congrArg (fun x : ℕ => 2*x+1430) hb.symm
  · calc
      100*2^(p m) = 100*(147573952589676412928*Y) := congrArg (fun x : ℕ => 100*x) gp
      _ ≤ 23698162860765431943225*X-101 := facts.2.2
      _ = b m v := hb.symm

private theorem member_of_window {B q : ℕ} (large : 769≤q) (bot : Bottom B) (fee : W B=81000*B)
    (off : HeightTwoLargeFrontier.root B=false)
    (bound : ∀ j ≤ max 768 B.log2,B+288<128*shortcutStep^[j] B)
    (above : B≤gate q) (upper : gate q<2*B+1430) : gate q∈FundedFullFrontier.frontier B := by
  let w:=gate q
  let h:=IndependentParentEndpoints.horizon B
  obtain ⟨j,lim,eq⟩:=IndependentParentEndpoints.attains B h
  have floor:=bound j lim
  change B+288<128*shortcutStep^[j] B at floor
  rw [eq] at floor
  have least : IndependentParentEndpoints.least B h ≤ ReverseTypedFrontier.size B := le_max_left ..
  have room : w<196609*ReverseTypedFrontier.size B := by omega
  have cap:=ReverseTypedFrontier.short B
  have cut:=IndependentParentFrontier.cap_le_top (b:=B) bot
  change IndependentParentEndpoints.cap B ≤ ScaledOuterTrajectories.top B at cut
  have cost : W B ≤ ExactEvenGatePrice.rate*w := by
    have k:=Nat.mul_le_mul_right w (by decide +kernel : 81000 ≤ ExactEvenGatePrice.rate)
    omega
  have raw:=EveryHeightThreeCut.old (b:=B) (p:=q) large cost (by change w<_;omega)
  have residue:=AllDyadicPhysicalGates.phase q large
  change w%3456=2026 at residue
  have named:=MixedCurrentStrict.remaining (IndependentTypedFrontier.keep B w raw (by omega)) (by omega)
  have old : w∈HeightTwoLargeFrontier.frontier B := by
    change w∈BoundedRepresentativePurchase.guarded HeightTwoLargeFrontier.root
      MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size B
    simp only [BoundedRepresentativePurchase.guarded,off,Bool.false_eq_true,ite_false]
    exact mem_filter.mpr ⟨named,room⟩
  refine mem_filter.mpr ⟨old,?_⟩
  rintro ⟨matchPhase,_⟩
  omega

theorem member {m v : ℕ} (np : 0 < m) (mem : v∈retained m) :
    gate (p m)∈FundedFullFrontier.frontier (b m v) := by
  obtain ⟨good,_⟩:=retained_info mem
  obtain ⟨hi,lo,phase,_⟩:=FundedPopulationHorizon.info np good
  obtain ⟨bot,fee,_,_,_⟩:=FundedPopulationFees.fees (m:=m) phase lo hi
  have inside := FundedPopulationHorizon.inside np good
  have off := FundedPopulationLedger.old_root_off (FundedPopulationStrip.address (m:=m) phase)
    (FundedPopulationLedger.exact_off bot fee inside)
  obtain ⟨above,upper,_⟩:=physical_window np mem
  exact member_of_window (by unfold p a;omega) bot fee off (fun j hj=>(inside j hj).2.1) above upper


/-- The original caller exponent that selects the class-2026 callback. -/
theorem exponent (m : ℕ) : p m=853+1512*m := by unfold p a E;omega

def paidExponent (j : ℕ) : ℕ := 53773+122472*j

theorem selected_exponent (j : ℕ) : p (35+81*j)=paidExponent j := by
  rw [exponent];unfold paidExponent;omega

private theorem modular_phase (j : ℕ) : (2:ℕ)^(paidExponent j-24)%6561=2162 := by
  have first : (2:ℕ)^53749%6561=2162 := by
    rw [←Nat.powMod_def]
    decide +kernel
  have period : (2:ℕ)^122472%6561=1 := by
    rw [←Nat.powMod_def]
    decide +kernel
  rw [show paidExponent j-24=53749+122472*j by unfold paidExponent;omega,pow_add,pow_mul,
    Nat.mul_mod,first,Nat.pow_mod,period,one_pow]
  decide

def donor (z : ℕ) := 530902733556+2^39*z

private theorem donor_price {z : ℕ} (phase : z%9=2) : W (donor z)=81000*donor z := by
  have row : donor z%1152=244 := by unfold donor;omega
  obtain ⟨k,h⟩ : ∃ k, donor z=244+288*k := ⟨donor z/288,by omega⟩
  have kfour : k%4=0 := by rw [h] at row;omega
  have low : ¬(2:ℕ)^39 ∣ 56+72*k := by
    rintro ⟨v,eq⟩
    norm_num at eq
    omega
  rw [h,show W (244+288*k)=ThreeLow224RankWindow.W 1 (244+288*k) from rfl,
    scaled224 1 k low,cheap_actual224 k (by omega) (by omega)]
  ring

private theorem contacts {j z : ℕ} (parameter : 2^(paidExponent j-24)=704+729*z) :
    shortcutStep^[34] (donor z)=shortcutStep^[19] (gate (paidExponent j)) ∧
    shortcutStep^[39] (9*donor z-1)=shortcutStep^[24] (9*gate (paidExponent j)-1) := by
  let t:=8834+20412*j
  have m_eq : MixedSecondTrajectory.m t=paidExponent j := by
    dsimp [t,MixedSecondTrajectory.m,paidExponent];omega
  have form : MixedSecondTrajectory.d t=gate (paidExponent j) := by
    unfold MixedSecondTrajectory.d gate;rw [m_eq]
  have low:=MixedSecondTrajectory.lower19 t
  have high:=MixedSecondTrajectory.upper24 t
  rw [form,m_eq] at low high
  have pow : 2^(paidExponent j-19)=32*2^(paidExponent j-24) := by
    rw [show paidExponent j-19=5+(paidExponent j-24) by unfold paidExponent;omega,pow_add]
    rfl
  have dlow : donor z=530902733556+2^34*(32*z) := by unfold donor;ring
  have dhigh : 9*donor z-1=4778124602003+2^39*(9*z) := by unfold donor;omega
  constructor
  · rw [low,pow,parameter,dlow,shortcutIterate_add_pow,
      show shortcutStep^[34] 530902733556=35916908527 by decide +kernel,
      show shortcutSlope 34 530902733556=1162261467 by decide +kernel]
    omega
  · rw [high,parameter,dhigh,shortcutIterate_add_pow,
      show shortcutStep^[39] 4778124602003=10101630523 by decide +kernel,
      show shortcutSlope 39 4778124602003=1162261467 by decide +kernel]
    omega

private theorem transfer {P : ℕ→Prop} (inv : ∀ n, P n↔P (shortcutStep n))
    {x y i j : ℕ} (eq : shortcutStep^[i] x=shortcutStep^[j] y) : P x↔P y := by
  have stable (n k : ℕ) : P n↔P (shortcutStep^[k] n) := by
    induction k with
    | zero => rfl
    | succ k step => rw [iterate_succ_apply'];exact step.trans (inv _)
  have right := (stable y j).symm
  rw [←eq] at right
  exact (stable x i).trans right

theorem single_donor {P : ℕ→Prop} (inv : ∀ n, P n↔P (shortcutStep n)) {B j : ℕ}
    (cash : 81000*(45*2^(paidExponent j))≤W B)
    (below : TriplingAgreementBelowWith W P B) : Q P (gate (paidExponent j)) := by
  let X := (2:ℕ)^(paidExponent j-24)
  let z := 2+9*(X/6561)
  have residue : X%6561=2162 := modular_phase j
  have parameter : X=704+729*z := by dsimp [z];omega
  have phase : z%9=2 := by dsimp [z];omega
  have caps : (2:ℕ)^(paidExponent j)=2^24*X := by
    change (2:ℕ)^(paidExponent j)=2^24*2^(paidExponent j-24)
    rw [←pow_add,Nat.add_sub_of_le (by unfold paidExponent;omega)]
  have price : donor z<45*2^(paidExponent j) := by rw [caps,parameter];unfold donor;omega
  have fee : W (donor z)<W B := by
    rw [donor_price phase]
    exact (Nat.mul_lt_mul_of_pos_left price (by decide : 0<(81000:ℕ))).trans_le cash
  have agree : Q P (donor z) := below _ (by unfold donor;omega) (by unfold donor;omega) fee
  obtain ⟨low,high⟩ := contacts parameter
  exact (transfer inv low).symm.trans (agree.trans (transfer inv high))

/-- Discount only the exact physical dyadic callback after its one-donor payment. -/
def Buy (B w : ℕ) : Prop :=
  let q:=((w+1430)/243).log2
  w=gate q ∧ q%122472=53773 ∧ 81000*(45*2^q)≤W B

instance (B w : ℕ) : Decidable (Buy B w) := by unfold Buy;infer_instance

theorem funded {P : ℕ→Prop} (inv : ∀ n, P n↔P (shortcutStep n))
    {B w : ℕ} (below : TriplingAgreementBelowWith W P B) (buy : Buy B w) : Q P w := by
  let q:=((w+1430)/243).log2
  change w=gate q ∧ q%122472=53773 ∧ 81000*(45*2^q)≤W B at buy
  obtain ⟨shape,phase,cash⟩:=buy
  have exp : q=paidExponent (q/122472) := by unfold paidExponent;omega
  rw [shape,exp] at ⊢
  rw [exp] at cash
  exact single_donor inv cash below

def frontier (B : ℕ) := (FundedFullFrontier.frontier B).filter fun w => ¬Buy B w

theorem refines : IndependentParentFrontier.Refines FundedFullFrontier.frontier frontier := by
  apply IndependentParentFrontier.filter_paid _ Buy
  intro P inv B below w buy
  exact funded inv below buy

theorem strict {j v : ℕ} (mem : v∈retained (35+81*j)) :
    let m:=35+81*j
    gate (p m)∈FundedFullFrontier.frontier (b m v) ∧
      gate (p m)∉frontier (b m v) ∧ gate (p m)%3456=2026 := by
  let m:=35+81*j
  change gate (p m)∈FundedFullFrontier.frontier (b m v) ∧
      gate (p m)∉frontier (b m v) ∧ gate (p m)%3456=2026
  have np : 0 < m := by unfold m;omega
  have first := member np mem
  obtain ⟨good,_⟩:=retained_info mem
  obtain ⟨hi,lo,phase,_⟩:=FundedPopulationHorizon.info np good
  obtain ⟨_,fee,_,_,_⟩:=FundedPopulationFees.fees (m:=m) phase lo hi
  obtain ⟨_,_,money⟩:=physical_window np mem
  have early : 769≤p m := by rw [exponent];omega
  have pos : 1430≤243*2^(p m) := by
    have pow:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤p m)
    omega
  have address : (gate (p m)+1430)/243=2^(p m) := by unfold gate;omega
  have buy : Buy (b m v) (gate (p m)) := by
    unfold Buy
    rw [address,Nat.log2_two_pow]
    have mod : p m%122472=53773 := by rw [selected_exponent];unfold paidExponent;omega
    exact ⟨rfl,mod,by rw [fee];omega⟩
  exact ⟨first,fun h=>(mem_filter.mp h).2 buy,AllDyadicPhysicalGates.phase _ early⟩

theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) := by
  constructor
  · intro all b bot below d mem
    exact (FundedFullFrontier.criterion inv).mp all b bot below d (refines.1 b mem)
  intro all
  apply (FundedFullFrontier.criterion inv).mpr
  intro b bot below d mem
  exact refines.2 inv below mem (all b bot below d)

theorem cofinal (N : ℕ) : ∃ j v, let m:=35+81*j
    v∈retained m ∧ N<b m v ∧ b m v≤gate (p m) ∧
      gate (p m)∈FundedFullFrontier.frontier (b m v) ∧ gate (p m)∉frontier (b m v) := by
  let j:=N+2^22
  let m:=35+81*j
  have large : 2^22≤9*m := by unfold m j;omega
  have np : 0 < m := by omega
  have nonempty : (retained m).Nonempty := by
    apply card_pos.mp
    have count:=many large
    have pos:=Nat.two_pow_pos (E m)
    omega
  obtain ⟨v,mem⟩:=nonempty
  obtain ⟨_,_,cash⟩:=physical_window np mem
  have p_big : N<100*2^(p m) := by
    have index : N<p m := by rw [exponent];dsimp [m,j];omega
    exact (index.trans (Nat.lt_two_pow_self (n:=p m))).trans_le
      (Nat.le_mul_of_pos_left _ (by decide))
  have window := physical_window np mem
  obtain ⟨before,after,_⟩:=strict mem
  exact ⟨j,v,mem,p_big.trans_le cash,window.1,before,after⟩

#print axioms retained_info
#print axioms many
#print axioms physical_window
#print axioms member
#print axioms single_donor
#print axioms funded
#print axioms refines
#print axioms strict
#print axioms criterion
#print axioms cofinal
end CollatzConjecture.FundedPopulationCompanion
