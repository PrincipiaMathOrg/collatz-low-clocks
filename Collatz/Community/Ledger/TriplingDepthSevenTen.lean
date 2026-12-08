import Collatz.Community.Ledger.TriplingClockSevenFourthTen
import Collatz.Community.Ledger.TriplingClockTenFivefoldHalfParent
import Collatz.Community.Ledger.TriplingClockTenFivefoldSecondForm
import Collatz.Community.Ledger.TriplingDepthSevenPricePorts
import Collatz.Community.Ledger.TriplingClockNineZeroTen
import Collatz.Community.Ledger.TriplingDepthSevenHigher
import Collatz.Community.Ledger.TriplingClockTenFivefoldFirstValuation
import Collatz.Community.Ledger.TriplingClockTenPoleFirstValuation
import Collatz.Community.Ledger.TriplingClockTenPoleDepthOne
import Collatz.Community.Ledger.TriplingClockTenPoleSecondForm
import Collatz.Community.Ledger.TriplingClockTenPoleTwoForms

/-! Retention of every physical clock-ten comparison under the clamped
depth-seven rank. -/
namespace CollatzConjecture.TriplingDepthSevenTen
open TriplingDepthSevenPriceBank
open TriplingAffineRoute
open private coordinate from Collatz.Community.Ledger.TriplingClockTenZeroRawReturn
open private price47 from Collatz.Community.Ledger.TriplingClockTenPoleFirstValuation
open private avoid from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open private even_bound from Collatz.Community.Ledger.TriplingClockSevenFourthTen
private abbrev prior_even_bound := @even_bound
private theorem even_bound (base : ℕ→ℕ) (n : ℕ) (ev : n%2=0)
    (old : TriplingClockElevenPriceBank.rank base n≤n) (site : n%9216≠550) :
    rank base n≤5*n ∧ (n%8≠4 → rank base n≤n) := by
  have no : n%512≠384 := by
    intro hit
    have charged : 4*n≤TriplingAffinePriceBank.rank base n := by
      unfold TriplingAffinePriceBank.rank
      split
      · exact (Nat.mul_le_mul_right n (by decide : 4≤152)).trans (le_max_right ..)
      · rw [ite_eq_left (Or.inr hit)]
        exact le_max_right ..
    have strong := (charged.trans (TriplingClockTwelvePriceBank.extends_rank base n)).trans
      (TriplingClockElevenPriceBank.extends_rank base n)
    clear * -hit strong old
    omega
  rw [off base no]
  exact prior_even_bound base n ev old site

private theorem pole {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B : ℕ} (marked : B%9795520512=5385623059)
    (below : TriplingAgreementBelowWith (rank base) P B) : P B ↔ P (9*B-1) := by
  apply TriplingClockTenRareGate.agreement (V:=rank base) hp marked
  · have bound := ((TriplingClockTenPolePriceBank.pole_budget base marked).trans (TriplingClockNineWeakPriceBank.extends_rank base B)).trans (extends_weak base B)
    omega
  · intro k
    have h := prices hb (6724435924,12230590464) k (by decide +kernel)
    rw [show rule.fee (6724435924,12230590464)=1 by decide +kernel,one_mul] at h
    exact h
  · exact fun _ pos cost => initial_interval hp (prices hb) below pos cost
  · exact below

private theorem zero {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v)
    (below : TriplingAgreementBelowWith (rank base) P B) : P B ↔ P (9*B-1) := by
  by_cases marked : B%9795520512=5385623059
  · exact pole hp hb marked below
  obtain ⟨k,vk,bk⟩ := coordinate odd adm shape
  have off : (B+35)%4782969≠0 := by
    intro h
    apply marked
    apply (TriplingClockTenPolePriceBank.mark_iff B).mpr
    exact ⟨by rw [bk,Nat.add_mul_mod_self_left],by clear * -h;omega⟩
  have floor := (hb.1 B).trans (bounds hb B).1
  have raw := (extendedTriplingWeight_ge B).trans floor
  have interval (n : ℕ) (pos : 0<n) (fee : 38*n<rank base B) : P n↔P 1 :=
    initial_interval hp (prices hb) below pos fee
  obtain ⟨pv,far,alt⟩ := TriplingClockTenPoleSecondValuation.inputs hp (prices hb)
    (by decide +kernel) (by decide +kernel) odd adm shape raw below interval
  have rawReturn (c : ℕ) (ck : 3*c=4*v+1) (tr : c%177147=1) : P B↔P (9*B-1) := by
    apply TriplingClockTenPoleRawReturn.charged_with_prices hp shape ck tr raw _ interval pv below
    intro t
    have h := prices hb (10,2654208) t (by decide +kernel)
    rw [show rule.fee (10,2654208)=1 by decide +kernel,one_mul] at h
    exact h
  have half (q : ℕ) (qv : 3*q=v+1) (lo : q%32≠0) (bin : (2*q)%1099511627776≠1099511627768) :=
    TriplingClockTenFivefoldHalfParent.nine_with_local_prices hp hb odd adm shape qv lo bin off
      floor (even_bound base) interval rawReturn below
  by_cases first : v%4=1
  · let q:=122+162*k
    have qv : 3*q=v+1 := by dsimp [q];linarith only [vk]
    have qb : q%4=2 := by clear * -qv first;omega
    rcases half q qv (by clear * -qb;omega) (by clear * -qb;omega) with nine|done
    · apply TriplingClockTenFivefoldFirstValuation.agreement_with_prices hp odd adm shape first raw interval _ pv nine alt rawReturn below
      intro g bi te tiny
      have no := avoid (by decide : 16∣20266198323167232) (show g%16≠5912132844161260%16 by clear * -bi;omega)
      have off : g%9216≠19 := by clear * -bi;omega
      have previous : TriplingClockEightOnePriceBank.rank base g≤g := by
        rw [TriplingClockEightOnePriceBank.off base (by clear * -bi;omega), TriplingClockEightThirdPriceBank.off base (by clear * -bi;omega), TriplingClockEightWeakPriceBank.rank_eq_of_off base (by clear * -bi;omega), TriplingClockNineZeroPriceBank.rank_eq_of_off base off]
        exact (TriplingClockNineWeakPriceBank.rank_eq_of_off base no).le.trans (price47 hb bi te tiny)
      rw [TriplingDepthSevenPriceBank.off base (by clear * -bi;omega)]
      exact (TriplingClockSevenFourthPriceBank.upper base g).trans
        (max_le (previous.trans (by omega)) (by omega))
    · exact done
  by_cases second : v%8=3
  · exact TriplingClockTenSecondValuation.agreement_of_reducers hp (prices hb) (by decide +kernel) odd adm shape second
      raw below interval pv far alt half
  have hi : 8∣v+1 := by have ov := Nat.odd_iff.mp odd;clear * -ov first second;omega
  apply TriplingClockTenFivefoldHalfParent.high_with_local_prices hp hb odd adm shape hi off floor
    (even_bound base) interval rawReturn _ below
  have h := prices hb (11683,15552) k (by decide +kernel)
  rw [show rule.fee (11683,15552)=1 by decide +kernel,one_mul] at h
  change rank base (11683+15552*k)≤11683+15552*k at h
  rw [show 32*v+3=11683+15552*k by clear * -vk;omega]
  exact below _ (by omega) (by omega) (h.trans_lt ((show 11683+15552*k<B by clear * -bk;omega).trans_le raw))

namespace DepthOne

open Function TriplingAffineRoute
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private labels from Collatz.Community.Ledger.TriplingCrossClockSignedFold
open private fold_three from Collatz.Community.Ledger.TriplingClockTenTwoForms

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

theorem certified : TriplingClockTenDepthOne.Certified TriplingDepthSevenPriceBank.rule := by
  decide +kernel

/-- The full affine target family can be bought from any amended-rank parent
with the displayed room, including parents from other physical profiles. -/
theorem receiver {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    (k : ℕ) {B : ℕ} (room : 75*(311+486*k)≤B)
    (below : TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) P B) :
    P (18*(311+486*k)+1) ↔ P 1 := by
  have price := TriplingDepthSevenPriceBank.prices hb
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 B).trans (TriplingDepthSevenPriceBank.bounds hb B).1)
  have pr := price (9955,15552) k (by decide +kernel)
  rw [show TriplingDepthSevenPriceBank.rule.fee (9955,15552)=1 by decide +kernel,one_mul] at pr
  change TriplingDepthSevenPriceBank.rank base (9955+15552*k)≤9955+15552*k at pr
  have bought := below _ (by omega : 0<9955+15552*k) (by omega)
    (pr.trans_lt ((show 9955+15552*k<B by clear * -room;omega).trans_le raw))
  rw [show 9955+15552*k=32*(311+486*k)+3 by omega] at bought
  exact TriplingClockTenDepthOne.receiver_with_prices hp price certified k room below raw
    (fun _ pos size => TriplingDepthSevenPriceBank.initial_interval hp price below pos size)
    (TriplingClockTenPoleSecondValuation.selector_at_gate hp (by rw [Nat.odd_iff];omega) bought).2

theorem comparison {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (odd : Odd v) (adm : (2*u)%9=1) (shape : 27*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) P (2*u)) :
    P v ↔ P (18*v+1) := by
  have ov := Nat.odd_iff.mp odd
  let k := v/486
  have vk : v=311+486*k := by dsimp only [k];clear * -ov adm shape;omega
  have raw := (extendedTriplingWeight_ge (2*u)).trans ((hb.1 _).trans (TriplingDepthSevenPriceBank.bounds hb _).1)
  have target := receiver hp hb k (B:=2*u) (by clear * -vk shape;omega) below
  have lower := link hp (207,324) (311,486) 1 0 (by decide) k
  dsimp only [value] at lower
  have paid := TriplingDepthSevenPriceBank.initial_interval hp
    (TriplingDepthSevenPriceBank.prices hb) below (by omega : 0<207+324*k)
    ((show 38*(207+324*k)<2*u by clear * -vk shape;omega).trans_le raw)
  rw [←vk] at lower target
  exact lower.symm.trans (paid.trans target.symm)

theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (odd : Odd v) (adm : (2*u)%9=1) (shape : 27*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) P (2*u)) :
    P (2*u) ↔ P (9*(2*u)-1) := by
  have upper := triplingUpperHalving_upperLabel (h:=1) (d:=3) (g:=10) hp
    (by clear * -shape;omega : 0<u) (by decide) (Or.inl rfl) shape
  exact (labels hp (shortcutFork_halvings 1 u)).trans
    ((fold_three hp shape).trans ((comparison hp hb odd adm shape below).symm.trans upper.symm))

end DepthOne

namespace TwoForms

open TriplingAffinePriceBank
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private Certified paid_row fold_three fold_four_five from Collatz.Community.Ledger.TriplingClockTenTwoForms
open private large from Collatz.Community.Ledger.TriplingAffineTwelveReduction
open private masked_budget from Collatz.Community.Ledger.TriplingAffineElevenReduction
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem checked : Certified TriplingDepthSevenPriceBank.rule := by decide +kernel

/-- The complete physical clock-ten comparison is equivalent to the two
ordinary cofactor comparisons at exponents three through five. -/
theorem clock_ten_iff {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) P (2^d*u)) :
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
  have price := TriplingDepthSevenPriceBank.prices hb
  by_cases mark : mask (2^d*u)
  · exact large hp (TriplingDepthSevenPriceBank.initial_interval hp price)
      (by positivity) (((masked_budget base _ mark).trans (TriplingClockTenPolePriceBank.extends_rank base _)).trans (TriplingClockNineWeakPriceBank.extends_rank base _) |>.trans (TriplingDepthSevenPriceBank.extends_weak base _)) below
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
  have raw := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (TriplingDepthSevenPriceBank.bounds hb _).1)
  obtain ⟨l,r⟩ := paid_row hp price checked (by omega) depth odd high phase adm shape raw
    (fun _ pn fee => TriplingDepthSevenPriceBank.initial_interval hp price below pn fee) below
  exact l.trans r.symm


end TwoForms

namespace SecondForm
open TriplingClockTenFivefoldSecondForm
private theorem checked : gateForms.all (fun x => TriplingDepthSevenPriceBank.rule.permit x &&
    decide (TriplingDepthSevenPriceBank.rule.fee x=1))=true := by decide +kernel

/-- The four profiles satisfy the full parent agreement at the pole-price rank. -/
theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (region : D=4 ∨ D=5)
    (phase : D=d+2 ∨ D=d+3) (odd : Odd v) (adm : (2^d*u)%9=1) (shape : 3^D*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  apply via_local hp hb region phase odd adm shape _ below
  refine ⟨?_,fun n hn => even_bound base n (Nat.even_iff.mp hn),?_,?_⟩
  · intro x hx k
    obtain ⟨ok,fee⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked x hx)
    have h := TriplingDepthSevenPriceBank.prices hb x k ok
    rw [of_decide_eq_true fee,one_mul] at h
    exact h
  · exact fun _ hn hf => TriplingDepthSevenPriceBank.initial_interval hp (TriplingDepthSevenPriceBank.prices hb) below hn hf
  · exact (extendedTriplingWeight_ge _).trans ((hb.1 _).trans (TriplingDepthSevenPriceBank.bounds hb _).1)

end SecondForm


open TriplingDepthSevenPriceBank (rank)
open private reachesStep phase from Collatz.Community.Ledger.TriplingDyadicRankReduction
set_option maxHeartbeats 4000000

/-- Every physical clock-ten profile and every odd cofactor at one explicit
rank, using only the strict induction hypothesis at the original parent. -/
theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (ph : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^10*v)
    (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have eqv := TwoForms.clock_ten_iff hp hb odd adm ph shape below
  apply eqv.mpr
  constructor
  · intro three
    subst D
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
    · have solved := zero hp hb odd
        (by simpa using adm) (by simpa using shape) (by simpa using below)
      exact (eqv.mp (by simpa using solved)).1 rfl
    · have solved := DepthOne.agreement hp hb odd
        (by simpa using adm) (by simpa using shape) (by simpa using below)
      exact (eqv.mp (by simpa using solved)).1 rfl
  · intro region
    have solved := SecondForm.agreement hp hb region ph odd adm shape below
    exact (eqv.mp solved).2 region

/-- The remaining sufficient induction callback has only clocks at most nine.
No comparison at those lower clocks is supplied by this theorem. -/
theorem collatz_of_clocks_to_nine {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (low : ∀ b d u g v,0<b → b%9=1 → b%4≠1 → b%512≠192 → d≤7 →
      TriplingFiniteUpperParameters b d u g v → g≤9 →
      (d=7 → triplingFiniteUpperPhase d u=9 ∧ g≤7) →
      TriplingAgreementBelowWith (rank base) ReachesOne b → (ReachesOne u ↔ ReachesOne v))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingDepthSevenHigher.collatz_of_clocks_to_ten hb _ n pos
  intro b d u g v pb adm off narrow hd pr cap seven below
  by_cases ten : g=10
  · subst g
    have solved := agreement reachesStep hb pr.odd_v (pr.base ▸ adm)
      (phase d u) pr.upper (pr.base ▸ below)
    exact (triplingFiniteUpper_comparison reachesStep pr).mp (by simpa only [pr.base] using solved)
  exact low b d u g v pb adm off narrow hd pr (by omega) seven below


#print axioms zero
#print axioms DepthOne.receiver
#print axioms agreement
#print axioms collatz_of_clocks_to_nine
end CollatzConjecture.TriplingDepthSevenTen
