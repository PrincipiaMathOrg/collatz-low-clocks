import Collatz.Community.Ledger.TriplingClockNineTriplingOne
import Collatz.Community.Ledger.TriplingClockNineWeakTwoForms

/-! The three-gate relay through two signed cycles at the depth-one clock-nine
tripling centre. All comparisons use the original physical budget. -/
namespace CollatzConjecture.TriplingClockNineSignedThird
open TriplingAffineRoute TriplingAffinePairRoute TriplingClockNineWeakPriceBank
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private coordinates avoid from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

private theorem origin {u v : ℕ} (adm : (2*u)%9=1) (shape : 27*u=1+512*v)
    (deep : 1073741824∣3*v+1) :
    ∃ k,v=130280674645+260919263232*k ∧ 2*u=4941015216166+9895604649984*k := by
  have small : 2*u ≡ 2*5 [MOD 9] := adm
  have um : u%9=5 := small.cancel_left_of_coprime (by decide)
  let l:=u/9
  have ul : u=5+9*l := by dsimp [l];rw [←um,Nat.mod_add_div]
  have vr : 512*v ≡ 512*130280674645 [MOD 243] := by
    have e : 512*v=134+243*l := by clear * -ul shape;omega
    change (512*v)%243=134;rw [e,Nat.add_mul_mod_self_left]
  obtain ⟨j,hj⟩:=deep
  have vb : 3*v ≡ 3*130280674645 [MOD 1073741824] := by
    cases j with
    | zero => simp at hj
    | succ t =>
      have e : 3*v+1=(1073741823+1073741824*t)+1 := by rw [hj];ring
      change (3*v)%1073741824=1073741823
      rw [Nat.add_right_cancel e,Nat.add_mul_mod_self_left]
  obtain ⟨k,hk⟩ := coordinates (q:=v) (r:=130280674645) (M:=1073741824) (N:=243)
    (by decide) (by decide) (vb.cancel_left_of_coprime (by decide)) (vr.cancel_left_of_coprime (by decide))
  change v=130280674645+260919263232*k at hk
  exact ⟨k,hk,by clear * -hk shape;omega⟩

private theorem pole_index {k : ℕ} (h : (3705761412127+7421703487488*k)%4782969=4782952) :
    k%177147=133138 := by
  let j:=(3705761412127+7421703487488*k)/4782969
  have e : 137250422672+274877906944*k=177147*(j+1) := by dsimp [j];omega
  have x : 274877906944*k ≡ 274877906944*133138 [MOD 177147] := by
    have eq : 274877906944*k=61429+177147*(j-774782) := by clear * -e;omega
    change (274877906944*k)%177147=61429
    rw [eq,Nat.add_mul_mod_self_left]
  exact x.cancel_left_of_coprime (by decide)

private theorem odd_cost {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    {n : ℕ} (bi : n%64=31) (tr : n%27=10) (off : n%4782969≠4782952) :
    rank base n≤n := by
  have b (m r : ℕ) (dvd : 64∣m) (h : r%64≠31) : n%m≠r :=
    avoid dvd (by rw [bi];exact Ne.symm h)
  have four : n%4≠1 := by clear * -bi;omega
  have sixteen : n%16≠1 := by clear * -bi;omega
  have plus : n%4782969≠1 := avoid (by decide : 27∣4782969) (by rw [tr];decide)
  have light : extendedTriplingWeight n=n := by
    simp only [extendedTriplingWeight,ite_eq_right (b 8192 2031 (by decide) (by decide)),
      ite_eq_right sixteen,ite_eq_right plus,ite_eq_right off,
      ite_eq_right (b 1099511627776 0 (by decide) (by decide)),
      ite_eq_right (b 1099511627776 1099511627775 (by decide) (by decide)),
      ite_eq_right (b 1099511627776 1099511627768 (by decide) (by decide)),
      ite_eq_right (b 1099511627776 1099511627759 (by decide) (by decide)),one_mul]
  have baseFee := hb.2.2 n light (Or.inl four) (b _ _ (by decide) (by decide))
  have mask : ¬TriplingAffinePriceBank.mask n := by
    simp only [TriplingAffinePriceBank.mask,not_or]
    exact ⟨b _ _ (by decide) (by decide),b _ _ (by decide) (by decide),four⟩
  have sp : ¬(n%TriplingAffinePriceBank.sparseMod=TriplingAffinePriceBank.sparseResidue ∨ n%512=384) := by
    simp only [not_or];exact ⟨b _ _ (by decide) (by decide),b _ _ (by decide) (by decide)⟩
  simpa only [rank,TriplingClockTenPolePriceBank.rank,TriplingClockElevenPriceBank.rank,
    TriplingClockTwelvePriceBank.rank,TriplingClockTwelvePriceBank.raiseRank,TriplingAffinePriceBank.rank,
    ite_eq_right (b 20266198323167232 5912132844161260 (by decide) (by decide)),
    ite_eq_right (b 9795520512 5385623059 (by decide) (by decide)),
    ite_eq_right (b 36864 4627 (by decide) (by decide)),
    ite_eq_right (b 73728 59923 (by decide) (by decide)),ite_eq_right (b 512 192 (by decide) (by decide)),
    ite_eq_right sp,ite_eq_right mask] using baseFee

private def rare : Route := .interval [] (decode "ODGOHHIDIIDDDIDDIIIRHHHII")
private theorem rare_ok : accepts rule rare (1317485952904785958,1752976676930715648)
    (1,0) (104215197446569983,138663194171277312)=true := by decide +kernel

private abbrev parent : Form := (4941015216166,9895604649984)
private abbrev goal : Form := (390842023935,782757789696)
private abbrev g : Form := (1172526071806,2348273369088)
private abbrev a : Form := (3705761412127,7421703487488)
private abbrev b : Form := (1852880706064,3710851743744)
private abbrev Qg : Form := (10552734646253,21134460321792)
private abbrev Qa : Form := (33351852709142,66795331387392)
private abbrev Qb : Form := (16675926354575,33397665693696)
private abbrev term : Form := (115805044129,231928233984)
private theorem regular_g : rule.permit g=true ∧ rule.fee g=1 := by decide +kernel
private theorem regular_b : rule.permit b=true ∧ rule.fee b=1 := by decide +kernel

/-- The two fixed raw-price gates and the exceptional original-budget route. -/
def Checks (r : TriplingAffinePriceBank.Rule) : Prop :=
  (r.permit g=true ∧ r.fee g=1) ∧ (r.permit b=true ∧ r.fee b=1) ∧
  accepts r rare (1317485952904785958,1752976676930715648) (1,0)
    (104215197446569983,138663194171277312)=true
instance (r : TriplingAffinePriceBank.Rule) : Decidable (Checks r) := by unfold Checks;infer_instance

/-- Only the off-pole middle gate needs a pointwise ceiling. -/
def MiddlePrice (V : ℕ → ℕ) : Prop := ∀ k,value a k%4782969≠4782952 → V (value a k)≤value a k

theorem middle_of_weak {base V : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (off : ∀ n,n%64=31 → V n≤rank base n) : MiddlePrice V := by
  intro k h
  have bi : value a k%64=31 := by dsimp only [a,value];clear * -k;omega
  have tr : value a k%27=10 := by dsimp only [a,value];clear * -k;omega
  exact (off _ bi).trans (odd_cost hb bi tr h)

/-- The complete depth-one centre has a funded upper cofactor at the original rank. -/
theorem paid3v_via {P : ℕ → Prop} {V : ℕ → ℕ} {r : TriplingAffinePriceBank.Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (price : TriplingAffinePriceBank.Prices r V)
    (check : Checks r) (middlePrice : MiddlePrice V)
    {u v : ℕ} (adm : (2*u)%9=1) (shape : 27*u=1+512*v) (deep : 1073741824∣3*v+1)
    (raw : 2*u≤V (2*u)) (pay : ∀ n,0<n → 38*n<V (2*u) → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P (2*u)) : P (3*v) ↔ P 1 := by
  obtain ⟨k,vk,uk⟩:=origin adm shape deep
  have target : value goal k=3*v := by dsimp only [goal,value];clear * -vk;omega
  by_cases pole : (3705761412127+7421703487488*k)%4782969=4782952
  · have res:=pole_index pole
    let j:=k/177147
    have kj : k=133138+177147*j := by dsimp [j];rw [←res,Nat.mod_add_div]
    have wallet : value (1317485952904785958,1752976676930715648) j=2*u := by
      dsimp only [value];clear * -kj uk;omega
    have endpt : value (104215197446569983,138663194171277312) j=3*v := by
      dsimp only [value];clear * -kj vk;omega
    have z:=sound hp price below pay rare (1317485952904785958,1752976676930715648)
      (1,0) (104215197446569983,138663194171277312) j (wallet ▸ raw) check.2.2
    rw [endpt] at z
    simpa only [value,Nat.zero_mul,Nat.add_zero] using z.symm
  have cheap (f : Form) (ok : r.permit f=true ∧ r.fee f=1) : V (value f k)≤value f k := by
    simpa only [ok.2,one_mul] using price f k ok.1
  have buy (f qf : Form) (pc : V (value f k)≤value f k)
      (dataOk : 0<f.1 ∧ f.1%9=1 ∧ f.2%9=0 ∧ f.1<parent.1 ∧ f.2≤parent.2 ∧ 9*f.1-1=qf.1 ∧ 9*f.2=qf.2) :
      P (value f k) ↔ P (value qf k) := by
    obtain ⟨pos,ad,st,lo,sl,qa,qs⟩:=dataOk
    have p : 0<value f k := pos.trans_le (Nat.le_add_right ..)
    have dm : value f k%9=1 := by unfold value;rw [Nat.add_mod,Nat.mul_mod,ad,st];simp
    have bound : value f k<value parent k := Nat.add_lt_add_of_lt_of_le lo (Nat.mul_le_mul_right k sl)
    have tt:=below (value f k) p dm (pc.trans_lt (bound.trans_le (uk ▸ raw)))
    have z : 9*value f k-1=value qf k := by
      dsimp only [value];rw [←qa,←qs,Nat.mul_add,Nat.mul_assoc];clear * -pos;omega
    rwa [z] at tt
  have e₁:=buy g Qg (cheap _ check.1) (by decide)
  have e₃:=buy b Qb (cheap _ check.2.1) (by decide)
  have middle := middlePrice k pole
  have e₂:=buy a Qa middle (by decide)
  have h₁:=link hp goal g 1 1 (by decide) k
  have h₂:=link hp Qg Qa 0 8 (by decide) k
  have h₃:=link hp a Qb 7 6 (by decide) k
  have h₄:=link hp b term 4 0 (by decide) k
  have done:=pay (value term k) (by dsimp only [term,value];positivity)
    ((show 38*value term k<2*u by dsimp only [term,value];clear * -uk;omega).trans_le raw)
  rw [←target]
  exact h₁.trans (e₁.trans (h₂.trans (e₂.symm.trans (h₃.trans (e₃.symm.trans (h₄.trans done))))))

theorem paid3v {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (adm : (2*u)%9=1) (shape : 27*u=1+512*v) (deep : 1073741824∣3*v+1)
    (below : TriplingAgreementBelowWith (rank base) P (2*u)) : P (3*v) ↔ P 1 :=
  paid3v_via hp (prices hb) ⟨regular_g,regular_b,rare_ok⟩ (middle_of_weak hb (fun _ _ => le_rfl))
    adm shape deep ((extendedTriplingWeight_ge _).trans ((hb.1 _).trans (bounds hb _).1))
    (fun _ p v => initial_interval hp (prices hb) below p v) below

/-- The full depth-one tripling comparison at clock nine. -/
theorem depth_one {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (odd : Odd v) (adm : (2*u)%9=1) (shape : 27*u=1+512*v)
    (below : TriplingAgreementBelowWith (rank base) P (2*u)) : P (3*v) ↔ P v :=
  (TriplingClockNineTriplingOne.tripling_iff hp hb odd adm shape below).mpr
    (fun d => paid3v hp hb adm shape d below)

/-- The entire clock now has just the zero-depth, third-exponent cofactor
comparison as its pointwise condition. -/
theorem clock_nine_iff_zero {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+512*v) (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (d=0 → D=3 → (P (3*v) ↔ P v)) := by
  rw [TriplingClockNineWeakTwoForms.clock_nine_iff_tripling hp hb odd adm phase shape below]
  constructor
  · exact fun h _ d3 => h d3
  intro cb d3
  by_cases z : d=0
  · exact cb z d3
  obtain ⟨rfl,rfl⟩ : d=1 ∧ D=3 := by clear * -phase d3 z;omega
  exact depth_one hp hb odd adm shape below

#print axioms depth_one
#print axioms clock_nine_iff_zero

#print axioms paid3v_via
#print axioms paid3v
end CollatzConjecture.TriplingClockNineSignedThird
