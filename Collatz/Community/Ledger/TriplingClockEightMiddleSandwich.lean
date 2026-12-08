import Collatz.Community.Ledger.TriplingClockEightFundedBase

namespace CollatzConjecture.TriplingClockEightMiddleSandwich
open TriplingAffineRoute TriplingAffinePairRoute TriplingAffinePriceBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
private abbrev rule := TriplingClockNineZeroPriceBank.rule
private abbrev rank := TriplingClockNineZeroPriceBank.rank
private def join (a b : String) : Route := .join (decode a) (decode b)
private def regular := join "ODDIDDGOOHH" ""
private def exception := join "ODDIDDDDDIIDDIIIRHHHOOOOOOOHHOHO" "OIIDIIIDDDIIDIDIDDIIRHHOHHHHOOOOOOOHHOHO"
private def target := join "ODDIDDDDDIIIDIIIIDIDIDGOHOHHOOHHHHHOHHHOOHOO" "OIIDDDIIDDIDDIDIDROOHOHHHOHHHOOHOO"

private def branch (z : Form) (i : ℕ) : Form := (z.1+i*z.2,3*z.2)
private theorem at_branch (z : Form) (i k : ℕ) :
    value (branch z i) k = value z (3*k+i) := by dsimp [branch,value]; ring

/-- Each regular trit uses the same gate. A charge on the one continued trit
is handled by the separately priced terminal word. -/
private def check : List ℕ → Form → Form → Form → Bool
  | [],b,x,y => accepts rule exception b x y
  | j::js,b,x,y => (List.range 3).all fun i =>
    if i=j then check js (branch b i) (branch x i) (branch y i)
    else accepts rule regular (branch b i) (branch x i) (branch y i)

private theorem run {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (prices : Prices rule V) {B : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pay : ∀ n,0<n → 38*n<V B → (P n↔P 1)) (js : List ℕ) (b x y : Form) (k : ℕ)
    (ok : check js b x y=true) (cost : value b k≤V B) : P (value x k)↔P (value y k) := by
  induction js generalizing b x y k with
  | nil => exact TriplingAffinePairRoute.sound hp prices below pay _ _ _ _ k cost ok
  | cons j js ih =>
    let i := k%3
    let t := k/3
    have rep : 3*t+i=k := by dsimp [t,i];omega
    have edge := List.all_eq_true.mp ok i (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0<3)))
    have bc : value (branch b i) t≤V B := by rwa [at_branch,rep]
    rw [←rep,←at_branch,←at_branch]
    split at edge
    · exact ih _ _ _ _ edge bc
    · exact TriplingAffinePairRoute.sound hp prices below pay _ _ _ _ t bc edge
private def digits : List ℕ := [0, 1, 1, 0, 2, 2, 2, 1, 0, 1]
private theorem left_clear : check digits (5986,9216) (105,162) (8525,13122)=true := by decide +kernel
private theorem right_clear : accepts rule regular (7876,18432) (69,162) (5609,13122)=true := by decide +kernel
private theorem direct_clear : accepts rule target (221079394,544195584) (3886161,9565938) (34975451,86093442)=true := by decide +kernel

private theorem coordinatesA {u v : ℕ} (adm : 2*u%9=1) (odd : v%2=1) (shape : 81*u=1+256*v) :
    u=2993+4608*(u/4608) := by omega
private theorem coordinatesB {u v : ℕ} (adm : 4*u%9=1) (odd : v%2=1) (shape : 81*u=1+256*v) :
    u=1969+4608*(u/4608) := by omega

theorem sites {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (odd : Odd v)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (region : D=4 ∨ D=5)
    (shape : 3^D*u=1+256*v) (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    let a := ((v+1)/3-1)/3
    (P a↔P 1) ∧ (P (81*a+20)↔P 1) ∧ v=9*a+2 ∧
    (d=1 → D=4 → (16*a+4)%4782969=4782952 → (P v↔P 1)) := by
  let a := ((v+1)/3-1)/3
  change (P a↔P 1) ∧ (P (81*a+20)↔P 1) ∧ v=9*a+2 ∧ _
  obtain ⟨pa,_,form,previous⟩ := TriplingClockEightFundedBase.sites hp hb odd adm phase region shape below
  change P a↔P 1 at pa
  change v=9*a+2 at form
  refine ⟨pa,?_,form,?_⟩
  · rcases region with rfl|D5
    · let k := u/4608
      have pv := Nat.odd_iff.mp odd
      have prices := TriplingClockNineZeroPriceBank.prices hb
      have floor := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (TriplingClockNineZeroPriceBank.bounds hb _).1)
      have pay := fun n pos cost => TriplingClockNineZeroPriceBank.initial_interval (P:=P) (V:=rank base) (B:=2^d*u) (n:=n) hp prices below pos cost
      rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
      · norm_num at adm shape floor
        have uk : u=2993+4608*k := coordinatesA adm pv shape
        have ak : a=105+162*k := by clear * -form shape uk;omega
        have bc : value (5986,9216) k≤rank base (2^1*u) := by apply le_trans _ floor;dsimp only [value]; clear * -uk; omega
        have hit := run hp prices below pay digits (5986,9216) (105,162) (8525,13122) k left_clear bc
        have fc : 8525+13122*k=81*a+20 := by clear * -ak;omega
        simp only [value,←ak,fc] at hit
        exact hit.symm.trans pa
      · norm_num at adm shape floor
        have uk : u=1969+4608*k := coordinatesB adm pv shape
        have ak : a=69+162*k := by clear * -form shape uk;omega
        have bc : value (7876,18432) k≤rank base (2^2*u) := by apply le_trans _ floor;dsimp only [value]; clear * -uk; omega
        have hit := TriplingAffinePairRoute.sound hp prices below pay _ (7876,18432) (69,162) (5609,13122) k bc right_clear
        have fc : 5609+13122*k=81*a+20 := by clear * -ak;omega
        simp only [value,←ak,fc] at hit
        exact hit.symm.trans pa
    · exact previous D5
  · rintro rfl rfl bad
    let k := u/4608
    let t := k/59049
    have pv := Nat.odd_iff.mp odd
    norm_num at adm shape
    have uk : u=2993+4608*k := coordinatesA adm pv shape
    have ak : a=105+162*k := by clear * -form shape uk;omega
    let j := (16*a+4)/4782969
    have loc : 16*a+4=4782952+4782969*j := by
      have z := Nat.mod_add_div (16*a+4) 4782969
      rw [bad] at z
      exact z.symm
    have factors : 32*k=59028+59049*j := by clear * -loc ak; omega
    have cong : 32*k ≡ 32*23988 [MOD 59049] := by
      change (32*k)%59049=(32*23988)%59049
      rw [factors,Nat.add_mul_mod_self_left]
    have kc := cong.cancel_left_of_coprime (by decide : Nat.Coprime 59049 32)
    change k%59049=23988%59049 at kc
    rw [Nat.mod_eq_of_lt (by decide : 23988<59049)] at kc
    have rep : k=23988+59049*t := by dsimp [t];rw [←kc,Nat.mod_add_div]
    have a0 : a=3886161+9565938*t := by clear * -ak rep;omega
    have v0 : v=34975451+86093442*t := by clear * -a0 form;omega
    have prices := TriplingClockNineZeroPriceBank.prices hb
    have floor := (extendedTriplingWeight_ge (2^1*u)).trans ((hb.1 _).trans (TriplingClockNineZeroPriceBank.bounds hb _).1)
    have pay := fun n pos cost => TriplingClockNineZeroPriceBank.initial_interval (P:=P) (V:=rank base) (B:=2^1*u) (n:=n) hp prices below pos cost
    have bc : value (221079394,544195584) t≤rank base (2^1*u) := by apply le_trans _ floor;dsimp only [value];norm_num; clear * -uk rep; omega
    have hit := TriplingAffinePairRoute.sound hp prices below pay _ _ _ _ t bc direct_clear
    simp only [value,←a0,←v0] at hit
    exact hit.symm.trans pa

#print axioms sites
end CollatzConjecture.TriplingClockEightMiddleSandwich
