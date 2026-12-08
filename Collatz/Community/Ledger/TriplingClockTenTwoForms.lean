import Collatz.Community.Ledger.TriplingAffineElevenReduction
import Collatz.Community.Ledger.TriplingEvenPrefixFold

/-! The two ordinary forms at clock ten and the original-price routes for the
higher exponents. The remaining comparison is taken at its physical parent. -/
namespace CollatzConjecture.TriplingClockTenTwoForms
open Function TriplingAffinePriceBank TriplingAffineRoute TriplingDescentWords
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private prefix5 from Collatz.Community.Ledger.TriplingOddZeroFold
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private large from Collatz.Community.Ledger.TriplingAffineTwelveReduction
open private masked_budget from Collatz.Community.Ledger.TriplingAffineElevenReduction
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def leaf (s : String) : Tree := .leaf (decode s)
private structure Row where
  seed : ℕ
  lower : Tree
  upper : Tree

private def rows : Array Row := #[
  ⟨11795,leaf "",leaf ""⟩,
  ⟨5297,leaf "",leaf ""⟩,
  ⟨13489,leaf "",leaf ""⟩,
  ⟨17467,leaf "",leaf ""⟩,
  ⟨3131,leaf "",leaf "I"⟩,
  ⟨10601,leaf "OHOOOOHHHHH",leaf "DDIDDDIRHOOHOHHH"⟩,
  ⟨12649,leaf "OHOOOOHHHH",leaf "DDIDDDIRHI"⟩,
  ⟨8995,leaf "OOHHH",.two (leaf "DGOHHIDIIDIDIDDDIDIRHOHOHHOR") (leaf "DDIDIDIIGHOHOHOHHHODDIIDIDIDDDIDIRHOHOHHOR")⟩,
  ⟨803,leaf "I",leaf "DDIDDDIRHOOHOHH"⟩,
  ⟨11873,leaf "I",leaf "DDIDDDIRHORH"⟩,
  ⟨7777,leaf "",leaf "DDIDDDIRHOOHOHHH"⟩,
  ⟨11467,leaf "",leaf "DDIDDDIRHORH"⟩,
  ⟨9419,leaf "",leaf "DDIDDDIRHOR"⟩,
  ⟨4505,leaf "",leaf "DDIDDDIRHORHI"⟩
]
private def row (d e : ℕ) : Row := (rows[(d-1)*2+(e-2)]?).getD ⟨0,leaf "",leaf ""⟩
private def stride (g : ℕ) := 9*2^(g+1)
private def upperSeed (g d e : ℕ) := (3^(d+e)*(row d e).seed-1)/2^g
private def upperStride (d e : ℕ) := 18*3^(d+e)
private def upperFee (g d e : ℕ) := 2^(g+d)/3^(d+e)
private def check (r : Rule) (a s fee : ℕ) (path : List ℕ) := checkExit r a s fee 38 path
private def Good (rule : Rule) (g d e : ℕ) : Prop :=
  let r := row d e
  0<r.seed ∧ r.seed<stride g ∧ (3^(d+e)*r.seed)%2^(g+1)=1+2^g ∧
  Nat.Coprime (2^(g+1)) (3^(d+e)) ∧ (2^d*r.seed)%9=1 ∧ Nat.Coprime 9 (2^d) ∧
  3^(d+e)*r.seed=1+2^g*upperSeed g d e ∧
  upperFee g d e*upperSeed g d e≤2^d*r.seed ∧
  upperFee g d e*upperStride d e≤2^d*stride g ∧
  accepts (check rule) (2^d) r.lower r.seed (stride g)=true ∧
  accepts (check rule) (upperFee g d e) r.upper (upperSeed g d e) (upperStride d e)=true
private instance (rule : Rule) (g d e : ℕ) : Decidable (Good rule g d e) := by unfold Good; infer_instance

private def Certified (r : Rule) : Prop :=
  ∀ d : Fin 7, ∀ e : Fin 2, 6≤(d.val+1)+(e.val+2) → Good r 10 (d.val+1) (e.val+2)
private instance (r : Rule) : Decidable (Certified r) := by unfold Certified; infer_instance
private theorem checked : Certified TriplingClockElevenPriceBank.rule := by decide +kernel

private theorem paidTree {P : ℕ → Prop} {V : ℕ → ℕ} {rule : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices rule V)
    {B a s j F : ℕ} {t : Tree} (pass : accepts (check rule) F t a s=true)
    (interval : ∀ y, 0<y → 38*y<V B → (P y ↔ P 1))
    (budget : F*(a+s*j)≤V B) (below : TriplingAgreementBelowWith V P B) : P (a+s*j) ↔ P 1 := by
  obtain ⟨ax,sx,k,path,physical,test⟩ := covers_tree t a s j pass
  rw [physical] at budget ⊢
  obtain ⟨y,pos,small,link⟩ := exit_sound hp price test k budget below
  exact link.trans (interval y pos (small.trans_le budget))

private theorem paid_row {P : ℕ → Prop} {V : ℕ → ℕ} {rule : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices rule V)
    (cert : Certified rule) {d D u v : ℕ} (pos : 1≤d) (hd : d≤7) (hv : Odd v) (proper : 6≤D)
    (phase : D=d+2 ∨ D=d+3) (adm : (2^d*u)%9=1) (physical : 3^D*u=1+2^10*v)
    (rank : 2^d*u≤V (2^d*u))
    (interval : ∀ n, 0<n → 38*n<V (2^d*u) → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P (2^d*u)) : (P u ↔ P 1) ∧ (P v ↔ P 1) := by
  let e := D-d
  have he : e=2 ∨ e=3 := by dsimp [e]; omega
  have hD : D=d+e := by dsimp [e];omega
  have ok := cert ⟨d-1,by omega⟩ ⟨e-2,by omega⟩ (by dsimp;omega)
  dsimp only at ok
  rw [show d-1+1=d by omega,show e-2+2=e by omega] at ok
  obtain ⟨_,small,r2,gcd2,r9,gcd9,seedShape,fee0,feeStep,lower,upper⟩ := ok
  let a := (row d e).seed
  have hbin : 3^(d+e)*u ≡ 3^(d+e)*a [MOD 2^(10+1)] := by
    change (3^(d+e)*u)%2^(10+1)=(3^(d+e)*a)%2^(10+1)
    rw [←hD,physical, hD, r2]
    obtain ⟨k,hk⟩ := hv
    have form : 1+2^10*v=(1+2^10)+2^(10+1)*k := by rw [hk,pow_succ];ring
    have large : 1<2^10 := by decide
    rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by rw [pow_succ];omega)]
  have h9 : 2^d*u ≡ 2^d*a [MOD 9] := adm.trans r9.symm
  have congr := (Nat.modEq_and_modEq_iff_modEq_mul
    (show Nat.Coprime 9 (2^(10+1)) from (by decide : Nat.Coprime 9 2).pow_right _)).mp
      ⟨h9.cancel_left_of_coprime gcd9,hbin.cancel_left_of_coprime gcd2⟩
  change u%stride 10=a%stride 10 at congr
  rw [Nat.mod_eq_of_lt small] at congr
  let k := u/stride 10
  have origin : a+stride 10*k=u := by change (row d e).seed+stride 10*(u/stride 10)=u;rw [←congr];exact Nat.mod_add_div _ _
  have vOrigin : upperSeed 10 d e+upperStride d e*k=v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 10)
    apply Nat.add_left_cancel (n:=1)
    calc
      1+2^10*(upperSeed 10 d e+upperStride d e*k) =
          (1+2^10*upperSeed 10 d e)+(3^(d+e))*(stride 10*k) := by
            unfold upperStride stride;rw [pow_succ];ring
      _ = 3^(d+e)*(a+stride 10*k) := by rw [←seedShape];dsimp [a];ring
      _ = 1+2^10*v := by rw [origin,←hD,physical]
  have budget : upperFee 10 d e*(upperSeed 10 d e+upperStride d e*k)≤2^d*u := by
    rw [←origin]
    have h := Nat.add_le_add fee0 (Nat.mul_le_mul_right k feeStep)
    simpa only [Nat.mul_add,Nat.mul_assoc,a] using h
  have l := paidTree hp price (j:=k) lower interval (origin ▸ rank) below
  have r := paidTree hp price (j:=k) upper interval (budget.trans rank) below
  exact ⟨by change P (a+stride 10*k) ↔ P 1 at l; rwa [origin] at l,
    by rwa [vOrigin] at r⟩


/-- The two exponents have a common ninth iterate in their physical coordinates. -/
theorem prefix_nine {D u t : ℕ} (phase : D=4 ∨ D=5) (shape : 3^D*u=1+512*t) :
    shortcutStep^[9] u=1+t := by
  rcases phase with rfl|rfl
  · change 81*u=1+512*t at shape
    have form : u=177+512*(u/512) := by omega
    have h := shortcutIterate_add_pow 9 177 (u/512)
    rw [show (2:ℕ)^9=512 by decide,←form,show shortcutStep^[9] 177=29 by decide,
      show shortcutSlope 9 177=81 by decide] at h
    omega
  · change 243*u=1+512*t at shape
    have form : u=59+512*(u/512) := by omega
    have h := shortcutIterate_add_pow 9 59 (u/512)
    rw [show (2:ℕ)^9=512 by decide,←form,show shortcutStep^[9] 59=29 by decide,
      show shortcutSlope 9 59=243 by decide] at h
    omega

private theorem fold_three {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {u v : ℕ} (shape : 27*u=1+1024*v) : P u ↔ P (18*v+1) := by
  have start := prefix5 (b:=u) (t:=2^(1+2*2)*v) (by omega)
  have h := (TriplingEvenPrefixFold.even_fold (L:=5) (h:=2) start).1
  exact labels hp (h.trans (by omega))

private theorem fold_four_five {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {D u v : ℕ} (phase : D=4 ∨ D=5) (shape : 3^D*u=1+1024*v) : P u ↔ P (2*v+1) :=
  labels hp ((prefix_nine (t:=2*v) phase (by omega)).trans (by omega))

/-- The parent comparison at clock ten is equivalent to the indicated
comparison at the same physical upper cofactor in exponents three to five.
All other physical exponents close under the original parent hypothesis. -/
theorem clock_ten_iff {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P (2^d*u)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔
      ((D=3 → (P v ↔ P (18*v+1))) ∧ ((D=4 ∨ D=5) → (P v ↔ P (2*v+1)))) := by
  have pos : 0<u := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at shape;omega
  have lower := labels hp (shortcutFork_halvings d u)
  have upper := triplingUpperHalving_upperLabel hp pos (by decide : 2≤10) phase shape
  have eqv := iff_congr lower upper
  constructor
  · intro parent
    have h := eqv.mp parent
    exact ⟨fun ht => h.symm.trans (fold_three hp (by simpa only [ht,show (3:ℕ)^3=27 by decide] using shape)),
      fun ht => h.symm.trans (fold_four_five hp ht shape)⟩
  rintro ⟨three,four⟩
  have price := TriplingClockElevenPriceBank.prices hb
  by_cases mark : mask (2^d*u)
  · exact large hp (TriplingClockElevenPriceBank.initial_interval hp price)
      (by positivity) (masked_budget base _ mark) below
  apply eqv.mpr
  by_cases d3 : D=3
  · exact (fold_three hp (by simpa only [d3,show (3:ℕ)^3=27 by decide] using shape)).trans (three d3).symm
  by_cases d45 : D=4 ∨ D=5
  · exact (fold_four_five hp d45 shape).trans (four d45).symm
  have depth : d≤7 := by
    by_contra! hi
    exact mark (Or.inl (Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 hi).trans (dvd_mul_right _ _))))
  have high : 6≤D := by
    by_contra! small
    obtain ⟨rfl,rfl⟩ : d=0 ∧ D=2 := by clear * -phase d3 d45 small;omega
    change 9*u=1+1024*v at shape
    exact mark (Or.inr (Or.inr (show (2^0*u)%4=1 by simp only [pow_zero,one_mul];clear * -shape;omega)))
  have raw := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (TriplingClockElevenPriceBank.bounds hb _).1)
  obtain ⟨l,r⟩ := paid_row hp price checked (by omega) depth odd high phase adm shape raw
    (fun _ pn fee => TriplingClockElevenPriceBank.initial_interval hp price below pn fee) below
  exact l.trans r.symm

open private reachesStep phase from Collatz.Community.Ledger.TriplingDyadicRankReduction

/-- The global hypothesis at clock ten consists of one comparison for the two
physical exponent-three profiles and one for the four exponent-four/five
profiles. Both callbacks use the cofactor and budget of the current parent. -/
theorem collatz_of_two_forms_and_lower {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (three : ∀ {d u v : ℕ}, (3=d+2 ∨ 3=d+3) → Odd v → (2^d*u)%9=1 →
      27*u=1+1024*v → TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) ReachesOne (2^d*u) →
      (ReachesOne v ↔ ReachesOne (18*v+1)))
    (fourFive : ∀ {d D u v : ℕ}, (D=4 ∨ D=5) → (D=d+2 ∨ D=d+3) → Odd v → (2^d*u)%9=1 →
      3^D*u=1+1024*v → TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) ReachesOne (2^d*u) →
      (ReachesOne v ↔ ReachesOne (2*v+1)))
    (low : ∀ b d u g v, 0<b → b%9=1 → b%4≠1 → b%512≠192 → d≤7 →
      TriplingFiniteUpperParameters b d u g v → g≤9 → (d=7 → triplingFiniteUpperPhase d u=9 ∧ g≤7) →
      TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) ReachesOne b →
      (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingAffineElevenReduction.collatz_of_clocks_to_ten hb _ n pos
  intro b d u g v pb adm off narrow depth pr cap seven below
  by_cases isTen : g=10
  · subst g
    have input := pr.upper
    have ph := phase d u
    have adm' : (2^d*u)%9=1 := pr.base ▸ adm
    have original : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) ReachesOne (2^d*u) := pr.base ▸ below
    have solved := (clock_ten_iff reachesStep hb pr.odd_v adm' ph input original).mpr
      ⟨fun h => three (by simpa only [h] using ph) pr.odd_v adm' (by simpa only [h,show (3:ℕ)^3=27 by decide,show (2:ℕ)^10=1024 by decide] using input) original,
       fun h => fourFive h ph pr.odd_v adm' input original⟩
    exact (triplingFiniteUpper_comparison reachesStep pr).mp (by simpa only [pr.base] using solved)
  exact low b d u g v pb adm off narrow depth pr (by omega) seven below

#print axioms collatz_of_two_forms_and_lower
#print axioms prefix_nine
#print axioms clock_ten_iff
end CollatzConjecture.TriplingClockTenTwoForms
