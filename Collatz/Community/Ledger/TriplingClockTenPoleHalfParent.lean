import Collatz.Community.Ledger.TriplingClockTenHalfParent
import Collatz.Community.Ledger.TriplingClockTenRareGate
import Collatz.Community.Ledger.TriplingClockTenPoleRawReturn

namespace CollatzConjecture.TriplingClockTenPoleHalfParent
open TriplingAffineRoute
open private coordinate from Collatz.Community.Ledger.TriplingClockTenZeroRawReturn
private abbrev rank := TriplingClockTenPolePriceBank.rank
private abbrev rule := TriplingClockTenPolePriceBank.rule
set_option maxHeartbeats 1000000

/-- The single marked progression is discharged under the original pole rank
with one even helper and the same interval oracle as every other row. -/
theorem pole {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B : ℕ} (marked : B%9795520512=5385623059)
    (below : TriplingAgreementBelowWith (rank base) P B) : P B ↔ P (9*B-1) := by
  apply TriplingClockTenRareGate.agreement (V:=rank base) hp marked
  · have bound := TriplingClockTenPolePriceBank.pole_budget base marked
    change 2*B≤rank base B at bound
    omega
  · intro k
    have paid := TriplingClockTenPolePriceBank.prices hb (6724435924,12230590464) k
      (by decide +kernel : rule.permit (6724435924,12230590464)=true)
    rw [show rule.fee (6724435924,12230590464)=1 by decide,one_mul] at paid
    exact paid
  · exact fun _ pos cost => TriplingClockTenPolePriceBank.initial_interval hp
      (TriplingClockTenPolePriceBank.prices hb) below pos cost
  · exact below

theorem pole_of_physical {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {B v : ℕ} (odd : Odd v) (adm : B%9=1)
    (shape : 27*B=1+1024*v) (mark : (B+35)%4782969=0)
    (below : TriplingAgreementBelowWith (rank base) P B) : P B ↔ P (9*B-1) := by
  apply pole hp hb _ below
  apply (TriplingClockTenPolePriceBank.mark_iff B).mpr
  obtain ⟨k,_,bk⟩:=coordinate odd adm shape
  exact ⟨by clear * -bk;omega,by clear * -mark;omega⟩

theorem nine_or_parent {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v q : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v)
    (qv : 3*q=v+1) (low : q%32≠0) (bin : (2*q)%1099511627776≠1099511627768)
    (off : (B+35)%4782969≠0)
    (below : TriplingAgreementBelowWith (rank base) P B) :
    (P (9*v) ↔ P 1) ∨ (P B ↔ P (9*B-1)) :=
  TriplingClockTenHalfParent.nine_with_prices hp hb odd adm shape qv low bin off
    ((hb.1 B).trans (TriplingClockTenPolePriceBank.bounds hb B).1)
    (fun _ even => (TriplingClockTenPolePriceBank.rank_eq_of_even base (Nat.even_iff.mpr even)).le)
    (fun _ pos fee => TriplingClockTenPolePriceBank.initial_interval hp
      (TriplingClockTenPolePriceBank.prices hb) below pos fee)
    (fun _ ck ch => TriplingClockTenPoleRawReturn.charged hp hb odd shape ck ch below) below

/-- Every cofactor with eight dividing its successor, including the marked
half-parent progression, satisfies the original comparison. -/
theorem high {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v)
    (bin : 8∣v+1)
    (below : TriplingAgreementBelowWith (rank base) P B) : P B ↔ P (9*B-1) := by
  by_cases mark : (B+35)%4782969=0
  · exact pole_of_physical hp hb odd adm shape mark below
  have floor := (hb.1 B).trans (TriplingClockTenPolePriceBank.bounds hb B).1
  apply TriplingClockTenHalfParent.high_with_prices hp hb odd adm shape bin mark floor
    (fun _ even => (TriplingClockTenPolePriceBank.rank_eq_of_even base (Nat.even_iff.mpr even)).le)
    (fun _ pos fee => TriplingClockTenPolePriceBank.initial_interval hp
      (TriplingClockTenPolePriceBank.prices hb) below pos fee)
    (fun _ ck ch => TriplingClockTenPoleRawReturn.charged hp hb odd shape ck ch below) _ below
  obtain ⟨k,vk,bk⟩:=coordinate odd adm shape
  have cost := TriplingClockTenPolePriceBank.prices hb (11683,15552) k
    (by decide +kernel : rule.permit (11683,15552)=true)
  rw [show rule.fee (11683,15552)=1 by decide,one_mul] at cost
  change rank base (11683+15552*k)≤11683+15552*k at cost
  rw [show 32*v+3=11683+15552*k by clear * -vk;omega]
  exact below _ (by omega) (by omega)
    (cost.trans_lt ((show 11683+15552*k<B by clear * -bk;omega).trans_le ((extendedTriplingWeight_ge B).trans floor)))

#print axioms pole
#print axioms pole_of_physical
#print axioms nine_or_parent
#print axioms high
end CollatzConjecture.TriplingClockTenPoleHalfParent
