import Collatz.Community.Ledger.TriplingClockNineZeroPriceBank
import Collatz.Community.Ledger.TriplingClockNinePairReduction

/-! The four exponent-four and exponent-five families at clock eight
have the same funded base. At exponent five its second affine neighbor
is also funded by a comparison strictly below the original parent. -/
namespace CollatzConjecture.TriplingClockEightFundedBase
open TriplingAffineRoute TriplingAffinePairRoute TriplingAffinePriceBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
private abbrev rule := TriplingClockNineZeroPriceBank.rule
private abbrev rank := TriplingClockNineZeroPriceBank.rank

private def weak : Route := (.split (.interval (decode "OH") []) (.split (.split (.interval (decode "OOHH") []) (.interval (decode "OOHODDIIIDIIII") [])) (.split (.split (.split (.interval (decode "ODGOHHOHODDIDDDDIDIIIRHHHIII") []) (.split (.interval (decode "OOOOOHODDIIIIIIDIIII") []) (.interval (decode "OOOOOHHIDIII") []))) (.split (.interval (decode "OOOOHODDIIIIIDIIII") []) (.interval (decode "OOOOHHI") []))) (.split (.interval (decode "OOOHH") []) (.interval (decode "OOOHODDIIIIDIIII") [])))))
private def flank : Route := .join (decode "DIDDGOOHH") []
private theorem weak_ok : accepts rule weak (5356,18432) (141,486) (1,0)=true := by decide +kernel
private theorem low_flank : accepts rule flank (5356,18432) (424,1458) (11441,39366)=true := by decide +kernel
private theorem high_flank : accepts rule flank (6616,36864) (262,1458) (7067,39366)=true := by decide +kernel

private theorem triple_odd {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {a q : ℕ}
    (h : q=3*a+1) (odd : Odd a) : P q↔P a := by
  have eq : Even q := by obtain ⟨r,hr⟩ := odd;exact ⟨3*r+2,by omega⟩
  have t : shortcutStep q=shortcutStep a := by
    rw [shortcutStep,ite_eq_left eq,shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr odd),h]
  exact (hp q).trans (t ▸ (hp a).symm)

theorem sites {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (odd : Odd v)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (region : D=4 ∨ D=5)
    (shape : 3^D*u=1+256*v) (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    let q := (v+1)/3
    let a := (q-1)/3
    (P a↔P 1) ∧ (P q↔P 1) ∧ v=9*a+2 ∧
    (D=5 → (P (81*a+20)↔P 1)) := by
  let q := (v+1)/3
  let a := (q-1)/3
  change (P a↔P 1) ∧ (P q↔P 1) ∧ v=9*a+2 ∧ (D=5 → (P (81*a+20)↔P 1))
  let k := u/4608
  have pv := Nat.odd_iff.mp odd
  have prices := TriplingClockNineZeroPriceBank.prices hb
  have floor := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (TriplingClockNineZeroPriceBank.bounds hb _).1)
  have pay := fun n pos cost => TriplingClockNineZeroPriceBank.initial_interval (P:=P) (V:=rank base) (B:=2^d*u) (n:=n) hp prices below pos cost
  have rows : (d=1 ∧ D=4) ∨ (d=2 ∧ D=4) ∨ (d=2 ∧ D=5) ∨ (d=3 ∧ D=5) := by omega
  rcases rows with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num at adm shape floor
    have uk : u=2993+4608*k := by dsimp [k];clear * -pv adm shape;omega
    have vk : v=947+1458*k := by clear * -uk shape;omega
    have qk : q=316+486*k := by dsimp [q];clear * -vk;omega
    have ak : a=105+162*k := by dsimp [a];clear * -qk;omega
    have qa := triple_odd hp (show q=3*a+1 by clear * -ak qk;omega) (Nat.odd_iff.mpr (by clear * -ak;omega))
    have pa : P a↔P 1 := pay a (by clear * -ak;omega) ((show 38*a<2^1*u by norm_num;clear * -uk ak;omega).trans_le floor)
    refine ⟨pa,qa.trans pa,by clear * -vk ak;omega,?_⟩
    omega
  · norm_num at adm shape floor
    have uk : u=1969+4608*k := by dsimp [k];clear * -pv adm shape;omega
    have vk : v=623+1458*k := by clear * -uk shape;omega
    have qk : q=208+486*k := by dsimp [q];clear * -vk;omega
    have ak : a=69+162*k := by dsimp [a];clear * -qk;omega
    have qa := triple_odd hp (show q=3*a+1 by clear * -ak qk;omega) (Nat.odd_iff.mpr (by clear * -ak;omega))
    have pa : P a↔P 1 := pay a (by clear * -ak;omega) ((show 38*a<2^2*u by norm_num;clear * -uk ak;omega).trans_le floor)
    refine ⟨pa,qa.trans pa,by clear * -vk ak;omega,?_⟩
    omega
  · norm_num at adm shape floor
    have uk : u=1339+4608*k := by dsimp [k];clear * -pv adm shape;omega
    have vk : v=1271+4374*k := by clear * -uk shape;omega
    have qk : q=424+1458*k := by dsimp [q];clear * -vk;omega
    have ak : a=141+486*k := by dsimp [a];clear * -qk;omega
    have qa := triple_odd hp (show q=3*a+1 by clear * -ak qk;omega) (Nat.odd_iff.mpr (by clear * -ak;omega))
    have pa0 := TriplingAffinePairRoute.sound hp prices below pay weak (5356,18432) (141,486) (1,0) k
      (by change 5356+18432*k≤_;apply le_trans _ floor;omega) weak_ok
    have pa : P a↔P 1 := by simpa only [value,zero_mul,Nat.add_zero,←ak] using pa0
    refine ⟨pa,qa.trans pa,by clear * -vk ak;omega,?_⟩
    intro _
    have edge := TriplingAffinePairRoute.sound hp prices below pay flank (5356,18432) (424,1458) (11441,39366) k
      (by change 5356+18432*k≤_;apply le_trans _ floor;omega) low_flank
    have eqa : 11441+39366*k=81*a+20 := by clear * -ak;omega
    have link : P q↔P (81*a+20) := by simpa only [value,←qk,eqa] using edge
    exact link.symm.trans (qa.trans pa)
  · norm_num at adm shape floor
    have uk : u=827+4608*k := by dsimp [k];clear * -pv adm shape;omega
    have vk : v=785+4374*k := by clear * -uk shape;omega
    have qk : q=262+1458*k := by dsimp [q];clear * -vk;omega
    have ak : a=87+486*k := by dsimp [a];clear * -qk;omega
    have qa := triple_odd hp (show q=3*a+1 by clear * -ak qk;omega) (Nat.odd_iff.mpr (by clear * -ak;omega))
    have pa : P a↔P 1 := pay a (by clear * -ak;omega) ((show 38*a<2^3*u by norm_num;clear * -uk ak;omega).trans_le floor)
    refine ⟨pa,qa.trans pa,by clear * -vk ak;omega,?_⟩
    intro _
    have edge := TriplingAffinePairRoute.sound hp prices below pay flank (6616,36864) (262,1458) (7067,39366) k
      (by change 6616+36864*k≤_;apply le_trans _ floor;omega) high_flank
    have eqa : 7067+39366*k=81*a+20 := by clear * -ak;omega
    have link : P q↔P (81*a+20) := by simpa only [value,←qk,eqa] using edge
    exact link.symm.trans (qa.trans pa)

#print axioms sites
end CollatzConjecture.TriplingClockEightFundedBase
