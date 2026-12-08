import Collatz.Community.Ledger.TriplingClockSevenRetainedEightBooks
import Collatz.Community.Ledger.TriplingClockSevenFourthIntervalBank
import Collatz.Community.Ledger.TriplingClockEightZeroThird
import Collatz.Community.Ledger.TriplingClockNinePairReduction
import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich
import Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

/-! Complete comparison on the odd third-exponent clock-eight progression.
Both ordinary starting points and all gate prices use the same parent. -/
namespace CollatzConjecture.TriplingClockSevenRetainedEightZero
open TriplingAffineRoute TriplingAffinePriceBank TriplingAffinePairRoute
open TriplingClockEightThirdPriceBank (Cap caps attained budget)
open TriplingClockSevenFourthPriceBank (rule)
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private contains from Collatz.Community.Ledger.TriplingClockNineZeroPriceBank
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

open private fund join defaultRoute routes books from Collatz.Community.Ledger.TriplingClockEightZeroThird
open private numbers coordinate from Collatz.Community.Ledger.TriplingClockEightZeroThird
private theorem flanks {P : ℕ→Prop} {V : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (pr : Prices rule V) {B : ℕ} (i : ℕ)
    (bi : B=122131+124416*i) (room : 9*B≤V B)
    (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ n,0<n → 38*n<V B → (P n↔P 1)) : P B↔P (9*B-1) := by
  let a:=19322+19683*i
  let v:=12881+13122*i
  have money : value (1099179,1119744) i≤V B := by
    apply le_trans _ room
    dsimp only [value];rw [bi];omega
  have leftcheck : accepts rule (fund "DDDDIIDIRHOHHHOHH" "") (1099179,1119744)
      (57965,59049) (1,0)=true := by decide +kernel
  have rightcheck : accepts rule (join "IIDGOH" "ODDDDIDIDIIDDGOOHOHHOHHOHOD") (1099179,1119744)
      (521693,531441) (12881,13122)=true := by decide +kernel
  have lo:=sound hp pr below interval _ _ _ _ i money leftcheck
  have hi:=sound hp pr below interval _ _ _ _ i money rightcheck
  dsimp only [value,Nat.zero_mul,Nat.add_zero] at lo hi
  have vf : P v↔P 1 := interval v (by dsimp [v];omega)
    ((show 38*v<9*B by dsimp [v];rw [bi];omega).trans_le room)
  have labLo : P (3*a-1)↔P 1 := by rw [show 3*a-1=57965+59049*i by dsimp [a];omega];simpa using lo
  have labHi : P (27*a-1)↔P 1 := by rw [show 27*a-1=521693+531441*i by dsimp [a];omega];exact hi.trans vf
  have center : P (9*a-1)↔P 1 := by
    rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=3*a) (by dsimp [a];omega) with h|h
    · rw [show 3*(3*a)=9*a by ring] at h;exact h.symm.trans labLo
    · rw [show 9*(3*a)=27*a by ring,show 3*(3*a)=9*a by ring] at h;exact h.symm.trans labHi
  have lb:=link hp (122131,124416) (173897,177147) 9 0 (by decide) i
  have rb:=link hp (1099178,1119744) (12881,13122) 8 0 (by decide) i
  dsimp only [value] at lb rb
  rw [show 9*a-1=173897+177147*i by dsimp [a];omega] at center
  rw [bi,show 9*(122131+124416*i)-1=1099178+1119744*i by omega]
  exact (lb.trans center).trans ((rb.trans vf).symm)
private theorem row {P : ℕ→Prop} {V : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (pr : Prices rule V) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B) (interval : ∀ n,0<n → 38*n<V B → (P n↔P 1))
    (k t j h f : ℕ) (bk : B=2323+4608*k) (kt : k=j+h*t) (room : f*B≤V B)
    (word : List ℕ) (ok : test f j h 0 word=true) : P B↔P (9*B-1) := by
  cases word with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩:=of_decide_eq_true ok
    apply flanks hp pr t _ room below interval
    rw [bk,kt];ring
  | cons w ws =>
    have eq : value (f*(2323+4608*j),f*4608*h) t=f*B := by dsimp only [value];rw [bk,kt];ring
    have p:=sound hp pr below interval (routes[w]?.getD (.interval [] [])) _ _ _ t (eq.le.trans room) ok
    dsimp only [value] at p
    have small : 2323+4608*j+4608*h*t=B := by rw [bk,kt];ring
    have top : 20906+41472*j+41472*h*t=9*B-1 := by
      rw [←small];simp only [Nat.mul_add,Nat.mul_assoc];omega
    rwa [small,top] at p

/-- Every odd third-exponent clock-eight parent uses its own comparison budget. -/
theorem agreement_with_interval {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base) {B v : ℕ}
    (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+256*v)
    (below : TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) P B)
    (interval : ∀ n,0<n → 38*n<TriplingClockSevenFourthPriceBank.rank base B → (P n↔P 1)) : P B↔P (9*B-1) := by
  let k:=B/4608
  obtain ⟨z,hz⟩:=odd
  have bk : B=2323+4608*k := by dsimp [k];clear * -adm shape hz;omega
  have mark : B%4608=2323 := by clear * -bk;omega
  have room := (budget base mark).trans (((TriplingClockEightOnePriceBank.extends_rank base B).trans (TriplingClockSevenFourthPriceBank.extends_rank base B)))
  have pr:=TriplingClockSevenFourthPriceBank.prices hb
  rcases attained caps (B,0) with hd|⟨c,mem,hit,ef⟩
  · rw [hd] at room
    have eq : value (25553,50688) k=11*B := by dsimp only [value];rw [bk];ring
    have h:=sound hp pr below interval _ _ _ _ k (eq.le.trans room) default_checked
    dsimp only [value] at h
    rw [←bk,show 20906+41472*k=9*B-1 by clear * -bk;omega] at h
    exact h
  · obtain ⟨i,ieq⟩:=List.mem_iff_get.mp mem
    subst c
    rw [ef] at room
    have hit' : contains (caps.get i).gate (2323+4608*k,0)=true := by rw [←bk];exact hit
    have ci:=coordinate _ k (numbers i) hit'
    obtain ⟨j,h,t,w,eq,valid⟩:=TriplingDescentWords.covers_tree (book i) _ _ (k/(caps.get i).stride) (checked i)
    exact row hp pr below interval k t j h _ bk (ci.trans eq) room w valid
/-- Full depth-zero, third-exponent clock-eight agreement at the capped rank. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base) {B v : ℕ}
    (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+256*v)
    (below : TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) P B) :
    P B↔P (9*B-1) :=
  agreement_with_interval hp hb odd adm shape below
    (fun _ pos cost => TriplingClockSevenFourthIntervalBank.initial_interval hp
      (TriplingClockSevenFourthPriceBank.prices hb) below pos cost)

end CollatzConjecture.TriplingClockSevenRetainedEightZero
#print axioms CollatzConjecture.TriplingClockSevenRetainedEightZero.agreement_with_interval
#print axioms CollatzConjecture.TriplingClockSevenRetainedEightZero.agreement
