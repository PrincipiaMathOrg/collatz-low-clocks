import Collatz.Community.Ledger.TriplingClockTenPoleRawReturn
import Collatz.Community.Ledger.TriplingClockTenPoleHalfParent
import Collatz.Community.Ledger.TriplingClockTenPoleSecondValuation

/-! The first binary valuation of the remaining zero-depth row at the
rank charging the negative-seventeen half-parent. -/
namespace CollatzConjecture.TriplingClockTenPoleFirstValuation
open TriplingAffineRoute
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private coordinate triple_price from Collatz.Community.Ledger.TriplingClockTenZeroRawReturn
open private fold_three from Collatz.Community.Ledger.TriplingClockTenTwoForms
open private avoid from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
set_option maxHeartbeats 2000000
private abbrev rank := TriplingClockTenPolePriceBank.rank

private theorem price47 {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) {g : ℕ}
    (bi : g%16=4 ∨ g%16=7) (te : g%27=1) (off : g%177147≠1) : rank base g≤g := by
  have no : g%9795520512≠5385623059 := avoid (by decide : 16∣9795520512) (by clear * -bi;omega)
  rw [rank,TriplingClockTenPolePriceBank.rank_eq_of_not_rare base no]
  exact triple_price hb bi te off

private theorem fourth_grade {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {u v x : ℕ} (raw : u≤V u) (interval : ∀ n,0<n → 38*n<V u → (P n↔P 1))
    (gate : ∀ {g : ℕ},(g%16=4 ∨ g%16=7) → g%27=1 → g%177147≠1 → V g≤g) (k : ℕ) (vk : v=365+486*k) (uk : u=13843+18432*k)
    (xk : x=548+729*k) (even4 : x%4=0) (off : (487+648*k)%177147≠1)
    (vp : P v↔P 1) (below : TriplingAgreementBelowWith V P u) : P (4*x-1) ↔ P 1 := by
  let q:=122+162*k
  let c:=487+648*k
  have cb : c%16=7 := by dsimp [c];clear * -even4 xk;omega
  have qb : (2*q)%16=4 := by dsimp [q];clear * -even4 xk;omega
  have ct : c%27=1 := by dsimp [c];clear * -k;omega
  have qt : (2*q)%27=1 := by dsimp [q];clear * -k;omega
  have cq : c=4*q-1 := by dsimp [c,q];omega
  have offq : (2*q)%177147≠1 := by
    intro hit
    let j:=(2*q)/177147
    have e : 2*q=1+177147*j := by dsimp [j];rw [←hit,Nat.mod_add_div]
    clear_value j
    apply off
    change c%177147=1
    rw [show c=1+177147*(2*j) by clear * -cq e;omega,Nat.add_mul_mod_self_left]
  have qp : 0<q := by dsimp [q];omega
  have pq := interval _ qp
    ((show 38*q<u by dsimp [q];clear * -uk;omega).trans_le raw)
  have buyq := below (2*q) (by positivity) (by clear * -qt;omega)
    ((gate (Or.inl qb) qt offq).trans_lt ((show 2*q<u by dsimp [q];clear * -uk;omega).trans_le raw))
  have two : P (2*q) ↔ P q := labels hp (shortcutFork_halvings 1 q)
  have hit : shortcutStep (9*(2*q)-1)=27*q-1 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];clear * -qp;omega)];clear * -qp;omega
  have far := (hit ▸ (hp (9*(2*q)-1)).symm).trans (buyq.symm.trans (two.trans pq))
  have low : P (3*q-1) ↔ P 1 := by rw [show 3*q-1=v by dsimp [q];clear * -vk;omega];exact vp
  have mid : P (9*q-1) ↔ P 1 := by
    rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=3*q) (by positivity) with l|r
    · simpa only [show 3*(3*q)=9*q by ring] using l.symm.trans low
    · rw [show 9*(3*q)=27*q by ring,show 3*(3*q)=9*q by ring] at r;exact r.symm.trans far
  have ch : P c ↔ P (9*q-1) := cq ▸ labels hp (adaptive_odd_shift 2 q qp)
  have cg := below c (by dsimp [c];omega) (by clear * -ct;omega)
    ((gate (Or.inr cb) ct off).trans_lt ((show c<u by dsimp [c];clear * -uk;omega).trans_le raw))
  have two' : P (2*(4*x-1)) ↔ P (4*x-1) := labels hp (shortcutFork_halvings 1 (4*x-1))
  rw [←show 9*c-1=2*(4*x-1) by dsimp [c];clear * -xk;omega] at two'
  exact two'.symm.trans (cg.symm.trans (ch.trans mid))

/-- Every cofactor with v equal to one modulo four gives agreement at the
original parent of the pole-price induction. -/
theorem agreement_with_prices {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B v : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v) (phase : v%4=1)
    (raw : B≤V B) (interval : ∀ n,0<n → 38*n<V B → (P n↔P 1))
    (gate : ∀ {g : ℕ},(g%16=4 ∨ g%16=7) → g%27=1 → g%177147≠1 → V g≤g)
    (paid : P v↔P 1) (nine : P (9*v)↔P 1)
    (alt : (P (18*v+1)↔P (9*v)) ∨ (P (18*v+1)↔P (3*v)))
    (rawReturn : ∀ c,3*c=4*v+1 → c%177147=1 → (P B↔P (9*B-1)))
    (below : TriplingAgreementBelowWith V P B) : P B ↔ P (9*B-1) := by
  obtain ⟨k,vk,bk⟩:=coordinate odd adm shape
  let c:=487+648*k
  have ck : 3*c=4*v+1 := by dsimp [c];linarith only [vk]
  by_cases tr : c%177147=1
  · exact rawReturn c ck tr
  have upper := triplingUpperHalving_upperLabel hp (h:=0) (d:=3) (by clear * -bk;omega : 0<B)
    (by decide : 2≤10) (Or.inr rfl) shape
  simp only [pow_zero,one_mul] at upper
  apply (fold_three hp shape).trans
  apply Iff.trans _ (paid.symm.trans upper.symm)
  by_cases e : v%8=1
  · let t:=v/8
    have vt : v=1+8*t := by dsimp [t];clear * -e;omega
    have path := link hp (19,144) (9,72) 4 3 (by decide) t
    dsimp only [value] at path
    rw [←show 18*v+1=19+144*t by clear * -vt;omega,←show 9*v=9+72*t by clear * -vt;omega] at path
    exact path.trans nine
  let x:=548+729*k
  have xv : 2*x=3*v+1 := by dsimp [x];linarith only [vk]
  have ev4 : x%4=0 := by clear * -xv e phase;omega
  have xp : 0<x := by dsimp [x];clear * -k;omega
  have high := fourth_grade hp raw interval gate k vk bk (rfl : x=548+729*k) ev4 tr paid below
  let j:=x/4-1
  have xj : x=4+4*j := by dsimp [j];clear * -ev4 xp;omega
  have low := link hp (21,24) (3,4) 3 2 (by decide) j
  dsimp only [value] at low
  rw [←show 9*v=21+24*j by clear * -xv xj;omega,
      ←show x-1=3+4*j by clear * -xj;omega] at low
  have shift : P (4*x-1) ↔ P (9*x-1) := labels hp (adaptive_odd_shift 2 x xp)
  have middle : P (3*x-1) ↔ P 1 := by
    rcases TriplingLowerFirstHeightOneSandwich.neighbors hp xp with l|r
    · exact l.symm.trans (low.symm.trans nine)
    · exact r.symm.trans (shift.symm.trans high)
  have triple : P (3*v) ↔ P 1 := by
    apply (hp _).trans
    rw [show shortcutStep (3*v)=3*x-1 by rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr ((by decide : Odd (3:ℕ)).mul odd))];clear * -xv;omega]
    exact middle
  rcases alt with e|e
  · exact e.trans nine
  · exact e.trans triple

theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v) (phase : v%4=1)
    (below : TriplingAgreementBelowWith (rank base) P B) : P B ↔ P (9*B-1) := by
  by_cases pole : (B+35)%4782969=0
  · exact TriplingClockTenPoleHalfParent.pole_of_physical hp hb odd adm shape pole below
  obtain ⟨k,vk,bk⟩:=coordinate odd adm shape
  let q:=122+162*k
  have qv : 3*q=v+1 := by dsimp [q];linarith only [vk]
  have qb : q%4=2 := by clear * -qv phase;omega
  rcases TriplingClockTenPoleHalfParent.nine_or_parent hp hb odd adm shape qv
    (by clear * -qb;omega) (by clear * -qb;omega) pole below with nine|done
  case inr => exact done
  exact agreement_with_prices hp odd adm shape phase
    ((extendedTriplingWeight_ge B).trans ((hb.1 B).trans (TriplingClockTenPolePriceBank.bounds hb B).1))
    (fun _ pos fee => TriplingClockTenPolePriceBank.initial_interval hp (TriplingClockTenPolePriceBank.prices hb) below pos fee)
    (fun bi te off => price47 hb bi te off) (TriplingClockTenPoleRawReturn.paid_v hp hb odd shape below) nine
    (TriplingClockTenPoleSecondValuation.alternative hp hb odd adm shape below)
    (fun _ ck tr => TriplingClockTenPoleRawReturn.charged hp hb odd shape ck tr below) below

#print axioms agreement_with_prices
#print axioms agreement
end CollatzConjecture.TriplingClockTenPoleFirstValuation
