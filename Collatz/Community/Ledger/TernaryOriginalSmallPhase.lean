import Collatz.Community.Ledger.TernaryReversalResidual
import Collatz.Community.Ledger.FundedPopulationCompanionDonor

namespace CollatzConjecture.TernaryOriginalSmallPhase
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open FundedParentGeometry (outer)
open AllDyadicPhysicalGates (gate)
open private member_of_window from Collatz.Community.Ledger.FundedPopulationCompanionDonor

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2500

def K : ℕ := 23698162860765431943225
def primitive : ℕ := 7899387620255143981075
def a (u : ℕ) := 786+4374*u
def X (u : ℕ) := primitive*2^(a u-27)
def parent (u : ℕ) := outer (81*u)

theorem parent_shape (u : ℕ) : parent u=K*2^(a u)-101 := by
  have time : 300+FundedParentGeometry.height (81*u)=a u := by
    unfold FundedParentGeometry.height a
    omega
  change 23698162860765431943225*2^300*2^FundedParentGeometry.height (81*u)-101=K*2^(a u)-101
  rw [Nat.mul_assoc,←pow_add,time]
  rfl

private theorem split_parent (u : ℕ) : parent u=16777115+2^24*(24*X u-1) ∧
    9*parent u-1=134216818+2^27*(27*X u-1) := by
  have large : 27≤a u := by unfold a;omega
  have shape : K*2^(a u)=2^27*(3*X u) := by
    have split : (2:ℕ)^(a u)=2^27*2^(a u-27) := by rw [←pow_add,Nat.add_sub_of_le large]
    rw [split]
    unfold K X primitive
    ring
  have pos : 0<X u := by unfold X primitive;positivity
  rw [parent_shape,shape]
  omega

theorem parent_contacts (u : ℕ) :
    shortcutStep^[24] (parent u)=4251528*X u-1 ∧
    shortcutStep^[27] (9*parent u-1)=43046721*X u-10 := by
  obtain ⟨left,right⟩:=split_parent u
  have pos : 0<X u := by unfold X primitive;positivity
  constructor
  · rw [left,shortcutIterate_add_pow,
      show shortcutStep^[24] 16777115=177146 by decide +kernel,
      show shortcutSlope 24 16777115=177147 by decide +kernel]
    omega
  · rw [right,shortcutIterate_add_pow,
      show shortcutStep^[27] 134216818=1594313 by decide +kernel,
      show shortcutSlope 27 134216818=1594323 by decide +kernel]
    omega

private theorem x_phase {M u₀ stride j residue : ℕ}
    (h : primitive * Nat.powMod 2 (759+4374*u₀) M % M= residue)
    (per : Nat.powMod 2 (4374*stride) M=1) : X (u₀+stride*j)%M=residue := by
  rw [Nat.powMod_def] at h per
  have time : a (u₀+stride*j)-27=(759+4374*u₀)+(4374*stride)*j := by
    unfold a
    have calc₀ : 4374*(u₀+stride*j)=4374*u₀+(4374*stride)*j := by ring
    rw [calc₀]
    omega
  have stable : (2:ℕ)^((4374*stride)*j)%M=1%M := by
    rw [pow_mul,Nat.pow_mod,per,one_pow]
  have main : (2:ℕ)^((759+4374*u₀)+(4374*stride)*j)%M=2^(759+4374*u₀)%M := by
    rw [pow_add,Nat.mul_mod,stable,Nat.mul_mod_mod,Nat.mul_one,Nat.mod_mod]
  unfold X
  rw [time,Nat.mul_mod,main,←Nat.mul_mod]
  simpa only [Nat.mul_mod_mod] using h

private theorem xA (j : ℕ) : X (1+27*j)%177147=88712 :=
  x_phase (by decide +kernel) (by decide +kernel)
private theorem xB (j : ℕ) : X (19+81*j)%531441=324908 :=
  x_phase (by decide +kernel) (by decide +kernel)
private theorem xC (j : ℕ) : X (33+81*j)%531441=331469 :=
  x_phase (by decide +kernel) (by decide +kernel)

private theorem price303 {c : ℕ} (row : c%144=91) (small : ¬(2:ℕ)^23∣3*c-1) :
    W c≤122000*c := by
  have bot : Bottom c := Or.inr (Or.inl row)
  have no244 : c%288≠244 := by omega
  have no82 : c%288≠82 := by omega
  have out : ThreeExtendedSkipRank.W c≤122*c := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨_,big⟩|⟨bad,_⟩)
      · exact off bot
      · exact no244 bad
      · exact small big
      · exact no82 bad),ite_eq_right (by rintro ⟨bad,_,_⟩;exact no82 bad)]
    have form : c=91+144*(c/144) := by omega
    rw [form,residueRank_303]
    split <;> omega
  change ThreeLow224RankWindow.W 1 c≤122000*c
  unfold ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩;exact no244 bad),ite_eq_left (Or.inl ⟨row,small⟩)]
  omega

private theorem transfer {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {x y i j : ℕ} (eq : shortcutStep^[i] x=shortcutStep^[j] y) : P x↔P y := by
  have stable (n k : ℕ) : P n↔P (shortcutStep^[k] n) := by
    induction k with
    | zero => rfl
    | succ k step => rw [iterate_succ_apply'];exact step.trans (inv _)
  have right := (stable y j).symm
  rw [←eq] at right
  exact (stable x i).trans right

/-- A fixed signed-cycle splice, with the ordinary arms exchanged. -/
private theorem signed_donor {u L D C c₀ z : ℕ} (ge : 3≤L) (basePos : 0<c₀)
    (phase : X u=C+D*z)
    (low : shortcutStep^[L] c₀=43046721*C-10)
    (lowSlope : shortcutSlope L c₀=43046721*D)
    (high : shortcutStep^[L-3] (9*c₀-1)=4251528*C-1)
    (highSlope : 72*shortcutSlope (L-3) (9*c₀-1)=4251528*D)
    (sizeC : 10≤43046721*C) (_sizeH : 1≤4251528*C) :
    let c:=c₀+2^L*z
    shortcutStep^[L] c=shortcutStep^[27] (9*parent u-1) ∧
      shortcutStep^[L-3] (9*c-1)=shortcutStep^[24] (parent u) := by
  let c:=c₀+2^L*z
  have sp : (2:ℕ)^L=8*2^(L-3) := by
    change (2:ℕ)^L=2^3*2^(L-3)
    rw [←pow_add,Nat.add_sub_of_le ge]
  have upper : 9*c-1=9*c₀-1+2^(L-3)*(72*z) := by
    have pos : 1≤9*c₀ := by omega
    dsimp only [c]
    rw [sp]
    have poly : 9*(c₀+8*2^(L-3)*z)=9*c₀+2^(L-3)*(72*z) := by ring
    rw [poly]
    omega
  obtain ⟨first,last⟩:=parent_contacts u
  change shortcutStep^[L] c=shortcutStep^[27] (9*parent u-1) ∧
    shortcutStep^[L-3] (9*c-1)=shortcutStep^[24] (parent u)
  constructor
  · rw [last,phase]
    dsimp only [c]
    rw [shortcutIterate_add_pow,low,lowSlope]
    have poly : 43046721*(C+D*z)=43046721*C+43046721*D*z := by ring
    rw [poly]
    omega
  · rw [upper,shortcutIterate_add_pow,high,first,phase]
    have coefficients : shortcutSlope (L-3) (9*c₀-1)*(72*z)=4251528*D*z := by
      calc
        _ = (72*shortcutSlope (L-3) (9*c₀-1))*z := by ring
        _ = _ := by rw [highSlope]
    rw [coefficients]
    have poly : 4251528*(C+D*z)=4251528*C+4251528*D*z := by ring
    rw [poly]
    omega

private theorem parent_of_donor {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {u c i j : ℕ} (below : TriplingAgreementBelowWith W P (parent u)) (pos : 0<c)
    (phase : c%9=1) (fee : W c<W (parent u))
    (low : shortcutStep^[i] c=shortcutStep^[27] (9*parent u-1))
    (high : shortcutStep^[j] (9*c-1)=shortcutStep^[24] (parent u)) : Q P (parent u) := by
  have paid : Q P c := below c pos phase fee
  exact (transfer inv high).symm.trans (paid.symm.trans (transfer inv low))

private theorem parent_money (u : ℕ) : W (parent u)=81000*(402653184*X u-101) := by
  obtain ⟨_,fee,_⟩:=FundedParentCosts.costs (81*u)
  change W (parent u)=81000*parent u at fee
  rw [fee,parent_shape]
  have size : 27≤a u := by unfold a;omega
  have pow : (2:ℕ)^(a u)=2^27*2^(a u-27) := by rw [←pow_add,Nat.add_sub_of_le size]
  have h : K*2^(a u)=402653184*X u := by rw [pow];unfold K X primitive;ring
  rw [h]


/-- Uniform original-caller payment on `u = 1 mod 27`. -/
theorem payA {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (parent (1+27*j))) : Q P (parent (1+27*j)) := by
  let u:=1+27*j
  let z:=4+9*(X u/177147)
  let c:=139373139819+2^38*z
  have phase : X u%177147=88712 := xA j
  have shape : X u=9980+19683*z := by dsimp only [z];omega
  have row : c%1152=235 := by dsimp only [c,z];omega
  have lowHeight : ¬(2:ℕ)^23∣3*c-1 := by
    have addr : (3*c-1)%4096=1600 := by dsimp only [c];omega
    intro bad
    have fits : 4096 ∣ (2:ℕ)^23 := by decide +kernel
    have miss := Nat.mod_eq_zero_of_dvd (fits.trans bad)
    omega
  have parentFee := parent_money u
  have cash : 122000*c<W (parent u) := by
    rw [parentFee,shape]
    dsimp only [c]
    omega
  have tariff : W c<W (parent u) := (price303 (by omega) lowHeight).trans_lt cash
  have pair := signed_donor (L:=38) (c₀:=139373139819) (by decide) (by decide) shape
    (show shortcutStep^[38] 139373139819=429606275570 by decide +kernel)
    (show shortcutSlope 38 139373139819=847288609443 by decide +kernel)
    (show shortcutStep^[35] 1254358258370=42430249439 by decide +kernel)
    (show 72*shortcutSlope 35 1254358258370=4251528*19683 by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact parent_of_donor inv below (by dsimp only [c];omega) (by omega) tariff pair.1 pair.2

/-- Uniform original-caller payment on `u = 19 mod 81`. -/
theorem payB {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (parent (19+81*j))) : Q P (parent (19+81*j)) := by
  let u:=19+81*j
  let z:=5+9*(X u/531441)
  let c:=4418677832139+2^43*z
  have phase : X u%531441=324908 := xB j
  have shape : X u=29663+59049*z := by dsimp only [z];omega
  have row : c%1152=1099 := by dsimp only [c,z];omega
  have lowHeight : ¬(2:ℕ)^23∣3*c-1 := by
    have addr : (3*c-1)%4096=3424 := by dsimp only [c];omega
    intro bad
    have fits : 4096 ∣ (2:ℕ)^23 := by decide +kernel
    have miss := Nat.mod_eq_zero_of_dvd (fits.trans bad)
    omega
  have parentFee := parent_money u
  have cash : 122000*c<W (parent u) := by
    rw [parentFee,shape]
    dsimp only [c]
    omega
  have tariff : W c<W (parent u) := (price303 (by omega) lowHeight).trans_lt cash
  have pair := signed_donor (L:=43) (c₀:=4418677832139) (by decide) (by decide) shape
    (show shortcutStep^[43] 4418677832139=1276894885013 by decide +kernel)
    (show shortcutSlope 43 4418677832139=2541865828329 by decide +kernel)
    (show shortcutStep^[40] 39768100489250=126113075063 by decide +kernel)
    (show 72*shortcutSlope 40 39768100489250=4251528*59049 by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact parent_of_donor inv below (by dsimp only [c];omega) (by omega) tariff pair.1 pair.2

/-- Uniform original-caller payment on `u = 33 mod 81`. -/
theorem payC {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (parent (33+81*j))) : Q P (parent (33+81*j)) := by
  let u:=33+81*j
  let z:=5+9*(X u/531441)
  let c:=674502687659+2^40*z
  have phase : X u%531441=331469 := xC j
  have shape : X u=36224+59049*z := by dsimp only [z];omega
  have row : c%1152=811 := by dsimp only [c,z];omega
  have lowHeight : ¬(2:ℕ)^23∣3*c-1 := by
    have addr : (3*c-1)%4096=768 := by dsimp only [c];omega
    intro bad
    have fits : 4096 ∣ (2:ℕ)^23 := by decide +kernel
    have miss := Nat.mod_eq_zero_of_dvd (fits.trans bad)
    omega
  have parentFee := parent_money u
  have cash : 122000*c<W (parent u) := by
    rw [parentFee,shape]
    dsimp only [c]
    omega
  have tariff : W c<W (parent u) := (price303 (by omega) lowHeight).trans_lt cash
  have pair := signed_donor (L:=40) (c₀:=674502687659) (by decide) (by decide) shape
    (show shortcutStep^[40] 674502687659=1559324421494 by decide +kernel)
    (show shortcutSlope 40 674502687659=2541865828329 by decide +kernel)
    (show shortcutStep^[37] 6070524188930=154007350271 by decide +kernel)
    (show 72*shortcutSlope 37 6070524188930=4251528*59049 by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact parent_of_donor inv below (by dsimp only [c];omega) (by omega) tariff pair.1 pair.2

def Phase (u : ℕ) : Prop := u%27=1 ∨ u%81=19 ∨ u%81=33

instance (u : ℕ) : Decidable (Phase u) := by unfold Phase;infer_instance

theorem addresses : ((List.range 81).filter fun u=>decide (Phase u))=[1,19,28,33,55] := by
  decide +kernel

theorem new_phase {u : ℕ} (phase : Phase u) : u%43046721≠37001380 := by
  intro old
  have step (m : ℕ) (div : m∣43046721) : u%m=37001380%m := by
    rw [←Nat.mod_mod_of_dvd _ div,old]
  have h27 := step 27 (by decide +kernel)
  have h81 := step 81 (by decide +kernel)
  unfold Phase at phase
  omega

def covers (b : ℕ) : Bool :=
  let e:=((b+101)/K).log2
  decide (b+101=K*2^e ∧ 786≤e ∧ (e-786)%4374=0 ∧ Phase ((e-786)/4374))

theorem covers_parent {u : ℕ} (phase : Phase u) : covers (parent u)=true := by
  have time : 786≤a u := by unfold a;omega
  have large : 101≤K*2^(a u) := by
    have bound := Nat.le_mul_of_pos_right K (Nat.two_pow_pos (a u))
    exact (by decide +kernel : 101≤K).trans bound
  have h : parent u+101=K*2^(a u) := by rw [parent_shape,Nat.sub_add_cancel large]
  have exp : ((parent u+101)/K).log2=a u := by
    rw [h,show K*2^(a u)=2^(a u)*K by ring,Nat.mul_div_cancel _ (by decide +kernel : 0<K),Nat.log2_two_pow]
  unfold covers
  rw [exp,decide_eq_true_eq]
  have uform : (a u-786)/4374=u := by unfold a;omega
  exact ⟨h,time,by unfold a;omega,uform.symm ▸ phase⟩

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (b : ℕ) (below : TriplingAgreementBelowWith W P b) (hit : covers b=true) : Q P b := by
  let e:=((b+101)/K).log2
  change decide (b+101=K*2^e ∧ 786≤e ∧ (e-786)%4374=0 ∧ Phase ((e-786)/4374))=true at hit
  obtain ⟨form,early,residue,phase⟩:=of_decide_eq_true hit
  let u:=(e-786)/4374
  have height : e=a u := by unfold a u;omega
  have origin : b=parent u := by
    have shape:=parent_shape u
    rw [←height] at shape
    omega
  rw [origin] at below ⊢
  change Phase u at phase
  rcases phase with A|B|C
  · have equal : u=1+27*(u/27) := by omega
    rw [equal] at below ⊢
    exact payA inv _ below
  · have equal : u=19+81*(u/81) := by omega
    rw [equal] at below ⊢
    exact payB inv _ below
  · have equal : u=33+81*(u/81) := by omega
    rw [equal] at below ⊢
    exact payC inv _ below

def oldMenu (b : ℕ) := (TernaryReversal36Frontier.frontier b).filter fun w=>
  ¬FundedPopulationCompanion.Buy b w

def frontierWith (prior : ℕ→Bool) (b : ℕ) :=
  (TernaryReversal33Frontier.frontierOf
    (fun B=>TernaryReversal36Frontier.covers B || (prior B || covers B)) b).filter fun w=>
      ¬FundedPopulationCompanion.Buy b w

def frontier := frontierWith (fun _=>false)

/-- Retain the previous whole-caller guards and the same-caller callback payment. -/
theorem criterionWith {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (prior : ℕ→Bool)
    (previous : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → prior b=true → Q P b) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontierWith prior b,Q P d) := by
  have conditional := TernaryReversal36Frontier.extend inv (fun B=>prior B || covers B) (by
    intro b bot below hit
    rcases Bool.or_eq_true_iff.mp hit with old|fresh
    · exact previous b bot below old
    · exact pay inv b below fresh)
  constructor
  · intro all b bot below d mem
    exact conditional.mp all b bot below d (mem_filter.mp mem).1
  intro required
  apply conditional.mpr
  intro b bot below d mem
  by_cases bought : FundedPopulationCompanion.Buy b d
  · exact FundedPopulationCompanion.funded inv below bought
  · exact required b bot below d (mem_filter.mpr ⟨mem,bought⟩)

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  criterionWith inv (fun _=>false) (by simp)

private theorem gate_linear (y : ℕ) (big : 1500<y) :
    23698162860765431943225*y-101≤243*(147573952589676412928*y)-1430 ∧
    243*(147573952589676412928*y)-1430<2*(23698162860765431943225*y-101)+1430 := by
  exact ⟨by omega,by omega⟩

theorem live (u : ℕ) : gate (a u+67)∈oldMenu (parent u) ∧
    gate (a u+67)%3456=2026 := by
  let q:=a u+67
  have early : 769≤q := by unfold q a;omega
  have ybig : 1500<(2:ℕ)^(a u) :=
    (by decide : 1500<(2:ℕ)^11).trans_le
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold a;omega : 11≤a u))
  have pow : (2:ℕ)^q=147573952589676412928*2^(a u) := by
    unfold q
    rw [pow_add,show (2:ℕ)^67=147573952589676412928 by decide +kernel,Nat.mul_comm]
  have form : gate q=243*(147573952589676412928*2^(a u))-1430 :=
    congrArg (fun x : ℕ=>243*x-1430) pow
  have plain:=gate_linear (2^(a u)) ybig
  have hb:=parent_shape u
  have above : parent u≤gate q := hb.le.trans (plain.1.trans form.symm.le)
  have upper : gate q<2*parent u+1430 :=
    form.le.trans_lt (plain.2.trans_le (congrArg (fun x : ℕ=>2*x+1430) hb.symm).le)
  obtain ⟨bot,fee,_⟩:=FundedParentCosts.costs (81*u)
  have inside:=FundedParentGeometry.inside (81*u)
  have membership : gate q∈FundedFullFrontier.frontier (parent u) :=
    member_of_window early bot fee (FundedFullFrontier.previous_false (81*u))
      (fun j hj=>(inside j hj).2.1) above upper
  have oldOff := TernaryReversalResidual.off (TernaryReversalResidual.address u)
  have in36 : gate q∈TernaryReversal36Frontier.frontier (parent u) := by
    simpa only [TernaryReversal36Frontier.frontier,TernaryReversal33Frontier.frontierOf,
      parent,oldOff,Bool.false_eq_true,ite_false] using membership
  have lower : 1430≤243*2^q := by rw [pow];omega
  have log : ((gate q+1430)/243).log2=q := by
    unfold gate
    rw [Nat.sub_add_cancel lower,show 243*2^q=2^q*243 by ring,
      Nat.mul_div_cancel _ (by decide : 0<(243:ℕ)),Nat.log2_two_pow]
  have misses : ¬FundedPopulationCompanion.Buy (parent u) (gate q) := by
    unfold FundedPopulationCompanion.Buy
    rw [log]
    rintro ⟨_,hit,_⟩
    have div : 4374∣(122472:ℕ) := by decide
    have align : q%4374=53773%4374 := by rw [←Nat.mod_mod_of_dvd _ div,hit]
    unfold q a at align
    omega
  exact ⟨mem_filter.mpr ⟨in36,misses⟩,AllDyadicPhysicalGates.phase q early⟩

theorem strict {u : ℕ} (phase : Phase u) :
    (oldMenu (parent u)).Nonempty ∧ frontier (parent u)=∅ := by
  have hit := covers_parent phase
  exact ⟨⟨_,(live u).1⟩,by simp [frontier,frontierWith,TernaryReversal33Frontier.frontierOf,hit]⟩

theorem cofinal (N : ℕ) : ∃ u,Phase u ∧ N<parent u ∧
    (oldMenu (parent u)).Nonempty ∧ frontier (parent u)=∅ := by
  let u:=1+27*N
  have phase : Phase u := Or.inl (by unfold u;omega)
  have bound : 81*u<parent u := (TernaryReversal33Strict.growth (81*u)).2
  have first : N<81*u := by unfold u;omega
  exact ⟨u,phase,first.trans bound,strict phase⟩

#print axioms parent_contacts
#print axioms payA
#print axioms payB
#print axioms payC
#print axioms addresses
#print axioms new_phase
#print axioms criterionWith
#print axioms criterion
#print axioms live
#print axioms strict
#print axioms cofinal
end CollatzConjecture.TernaryOriginalSmallPhase
