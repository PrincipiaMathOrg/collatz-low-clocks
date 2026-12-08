import Collatz.Community.Ledger.TriplingClockNineTriplingOne
import Collatz.Community.Ledger.TriplingClockNineZeroPriceBank

/-! Reprice the clock-nine adjacent profiles and the depth-one tripling cofactor
by replacing six paired routes in the previously checked covers. -/
namespace CollatzConjecture.TriplingClockNineRepairedRoutes
open TriplingAffinePriceBank TriplingAffineRoute
open TriplingAffinePairRoute (Route)
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private child from Collatz.Community.Ledger.TriplingClockNinePairReduction
set_option maxRecDepth 40000
set_option maxHeartbeats 22000000

private def replacement : Form → Option Route
  | (1120294,603979776) => some (.split (.split (.join (decode "OHODDIDDIIGHOHHHOOHOOHHOHOHOHGOHHIDII") (decode "ODDIDGOHOOOOHOOOOHHHHOR")) (.join (decode "OHODDIDDIIGHOHHHOOHOOHHOHOHOHGOHHIDIIGIDD") (decode "ODDIDGOHOOOOHOOOOHH"))) (.split (.join (decode "OHOOOOOHOOHHHOOOHO") (decode "OOHHHGOOHHOOHOHGOOHH")) (.join (decode "OHOOOOOHOOHHHOOOHHIDIDDIDDDIIDGOHHHHOHHIGIDDDDIIII") (decode "ODDIDGOHOOOOH"))))
  | (185698,1179648) => some (.interval (decode "OHOHHHOHOHOHOH") (decode "DDDIDGOHOOHHHOOHODDIRHORHI"))
  | (1070434,1179648) => some (.interval (decode "OHOHHHOHOHOHOH") (decode "OHOHOHH"))
  | (571264354,603979776) => some (.interval (decode "OHOHHHOHOHH") (decode "OOOOOOHHOHOHOHGIDDDDIIIRHHHI"))
  | (3553516,9437184) => some (.interval (decode "OOHOOHHHOHOHOHOH") (decode "OHOHOHOHH"))
  | (8272108,9437184) => some (.split (.split (.split (.join (decode "OOHOOHHHOHOH") (decode "OHOHOHOHOOHODDIRDIDIDI")) (.join (decode "OOHOOHHHOIDIDDGOOHHHHOHHHOHOHHHODDIIDID") (decode "OHOHO"))) (.split (.join (decode "OOHOOHHHOIDIDDGOOHHHHOHHHOHOHGIDGOHHIDI") (decode "OHODDIDGOHOOHHHO")) (.join (decode "OOHOOHHHOIDIDDGOOHHH") (decode "OHODDIDGOHOOHHHOOHODDIRHORDIDIDDDID")))) (.split (.split (.interval (decode "OOHOOHHHOHOHOHOH") (decode "OHOHOHOHOHOH")) (.join (decode "OOHOOHHHOHODDIDGOHOOHHHGHOHHHHIDGOHH") (decode "OHOHODDIDGOHOOHHHOOHO"))) (.split (.join (decode "OOHOOHHHOHOH") (decode "OHOHOHOHOHGIDGOHHIDIIDDDIIDIRHOHHI")) (.interval (decode "OOHOOHHHOHOHOHOH") (decode "OHOHOHOHOHH")))))
  | _ => none

private def repairRoute : Route → Form → Route
  | .split l u,b => .split (repairRoute l (child b 0)) (repairRoute u (child b 1))
  | path,b => (replacement b).getD path

namespace Adj
open private Cover Cover.rec Cover.split Cover.solved Cover.deep check sound c14 c24 c25 c35 from Collatz.Community.Ledger.TriplingClockNineAdjacentProfiles
private def repaired : Cover → Form → Cover
  | Cover.split l u,b => Cover.split (repaired l (child b 0)) (repaired u (child b 1))
  | Cover.solved rt,b => Cover.solved (repairRoute rt b)
  | Cover.deep,_ => Cover.deep

def Certified (r : Rule) : Prop :=
  check r false (repaired c14 (1378,18432)) (1378,18432) (689,9216) (109,1458)=true ∧
    check r false (repaired c24 (35524,36864)) (35524,36864) (8881,9216) (1405,1458)=true ∧
    check r true (repaired c25 (14572,36864)) (14572,36864) (3643,9216) (1729,4374)=true ∧
    check r false (repaired c35 (61912,73728)) (61912,73728) (7739,9216) (3673,4374)=true

instance (r : Rule) : Decidable (Certified r) := by unfold Certified;infer_instance

theorem cofactors_of_certified {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (prices : Prices r V) (cert : Certified r) {d D u v : ℕ} (odd : Odd v)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (region : D=4 ∨ D=5)
    (shape : 3^D*u=1+512*v)
    (hard : d=2 → D=5 → 1099511627776∣v+1 → (P u ↔ P v))
    (floor : 2^d*u≤V (2^d*u)) (pay : ∀ n,0<n → 38*n<V (2^d*u) → (P n↔P 1))
    (below : TriplingAgreementBelowWith V P (2^d*u)) : P u ↔ P v := by
  have pv := Nat.odd_iff.mp odd
  obtain ⟨ok14,ok24,ok25,ok35⟩ := cert
  let k := u/9216
  have applyRoute := sound hp prices below pay
  have profiles : (d=1 ∧ D=4) ∨ (d=2 ∧ D=4) ∨ (d=2 ∧ D=5) ∨ (d=3 ∧ D=5) := by omega
  rcases profiles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num at adm shape
    have hu : u=689+9216*k := by dsimp [k];clear * -adm shape pv;omega
    have hv : v=109+1458*k := by clear * -hu shape;omega
    have paid := applyRoute (repaired c14 (1378,18432)) (1378,18432) (689,9216) (109,1458) k false
      (by change 1378+18432*k≤V (2^1*u);apply le_trans _ floor;norm_num;omega)
      (by intro h;contradiction) ok14
    simpa only [value,←hu,←hv] using paid
  · norm_num at adm shape
    have hu : u=8881+9216*k := by dsimp [k];clear * -adm shape pv;omega
    have hv : v=1405+1458*k := by clear * -hu shape;omega
    have paid := applyRoute (repaired c24 (35524,36864)) (35524,36864) (8881,9216) (1405,1458) k false
      (by change 35524+36864*k≤V (2^2*u);apply le_trans _ floor;norm_num;omega)
      (by intro h;contradiction) ok24
    simpa only [value,←hu,←hv] using paid
  · norm_num at adm shape
    have hu : u=3643+9216*k := by dsimp [k];clear * -adm shape pv;omega
    have hv : v=1729+4374*k := by clear * -hu shape;omega
    have paid := applyRoute (repaired c25 (14572,36864)) (14572,36864) (3643,9216) (1729,4374) k true
      (by change 14572+36864*k≤V (2^2*u);apply le_trans _ floor;norm_num;omega)
      (by intro _ deep;simpa only [value,←hu,←hv] using hard rfl rfl (by simpa only [value,←hv] using deep)) ok25
    simpa only [value,←hu,←hv] using paid
  · norm_num at adm shape
    have hu : u=7739+9216*k := by dsimp [k];clear * -adm shape pv;omega
    have hv : v=3673+4374*k := by clear * -hu shape;omega
    have paid := applyRoute (repaired c35 (61912,73728)) (61912,73728) (7739,9216) (3673,4374) k false
      (by change 61912+73728*k≤V (2^3*u);apply le_trans _ floor;norm_num;omega)
      (by intro h;contradiction) ok35
    simpa only [value,←hu,←hv] using paid

end Adj

namespace Trip
open private Cover Cover.rec Cover.split Cover.solved Cover.deep check sound routes from Collatz.Community.Ledger.TriplingClockNineTriplingOne
private def repaired : Cover → Form → Cover
  | Cover.split l u,b => Cover.split (repaired l (child b 0)) (repaired u (child b 1))
  | Cover.solved rt,b => Cover.solved (repairRoute rt b)
  | Cover.deep,_ => Cover.deep

def Certified (r : Rule) : Prop := check r true (repaired routes (14374,18432)) (14374,18432) (1137,1458) (379,486)=true
instance (r : Rule) : Decidable (Certified r) := by unfold Certified;infer_instance

theorem of_certified {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (prices : Prices r V) (cert : Certified r)
    {u v : ℕ} (odd : Odd v) (adm : (2*u)%9=1) (shape : 27*u=1+512*v)
    (below : TriplingAgreementBelowWith V P (2*u)) (floor : 2*u≤V (2*u))
    (pay : ∀ n,0<n → 38*n<V (2*u) → (P n↔P 1))
    (hard : 1073741824∣3*v+1 → (P (3*v) ↔ P v)) : P (3*v) ↔ P v := by
  let k := u/9216
  have ov := Nat.odd_iff.mp odd
  have uk : u=7187+9216*k := by dsimp [k];clear * -adm shape ov;omega
  have vk : v=379+486*k := by clear * -uk shape;omega
  have pe := sound hp prices below pay (repaired routes (14374,18432)) (14374,18432) (1137,1458) (379,486) k true
    (by change 14374+18432*k≤V (2*u);apply le_trans _ floor;omega)
    (by intro _;simpa only [value,←vk,show 1137+1458*k=3*v by clear * -vk;omega] using hard) cert
  simpa only [value,←vk, show 1137+1458*k=3*v by clear * -vk;omega] using pe

end Trip

open TriplingClockNineAdjacentProfiles
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private parent_class from Collatz.Community.Ledger.TriplingClockNineWeakAdjacent
abbrev worstRule : Rule := TriplingClockTwelvePriceBank.raiseRule TriplingClockNineWeakPriceBank.rule 9216 19 6
private abbrev rank := TriplingClockNineZeroPriceBank.rank

theorem adjacent_certified : Adj.Certified (expanded worstRule) := by decide +kernel
theorem tripling_certified : Trip.Certified (expanded worstRule) := by decide +kernel

private theorem ceiling (base : ℕ→ℕ) : ∀ n,rank base n ≤ max (base n) (152*n) :=
  TriplingClockNineZeroPriceBank.cap base (cap_raise _ _ _ _ _ (pole_cap base) (by decide))
theorem adjacent {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (odd : Odd v)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (region : D=4 ∨ D=5)
    (shape : 3^D*u=1+512*v)
    (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) : P (v+1) ↔ P v := by
  have prices := TriplingClockNineZeroPriceBank.worst_prices hb
  have envelope : ∀ n,rank base n ≤ max (base n) (152*n) :=
    ceiling base
  have floor := (extendedTriplingWeight_ge (2^d*u)).trans
    ((hb.1 _).trans (TriplingClockNineZeroPriceBank.bounds hb _).1)
  have pay (n : ℕ) (pos : 0<n) (cost : 38*n<rank base (2^d*u)) : P n ↔ P 1 :=
    TriplingClockNineZeroPriceBank.initial_interval hp (TriplingClockNineZeroPriceBank.prices hb) below pos cost
  have folded : P u ↔ P (v+1) := by
    simpa only [Nat.add_comm 1 v] using labels hp (TriplingClockTenTwoForms.prefix_nine region shape)
  apply folded.symm.trans
  apply Adj.cofactors_of_certified hp (lift_prices hb prices envelope) adjacent_certified odd adm phase region shape _ floor pay below
  intro hd hD deep
  subst d;subst D
  have raw : 243*u=1+512*v := shape
  have form : 243*(2^2*u)=4+2048*v := by norm_num;omega
  have pv := Nat.odd_iff.mp odd
  have row : v%4374=1729 := by norm_num at adm;clear * -pv raw adm;omega
  have cap := (TriplingClockNineWeakPriceBank.marked_budget base (parent_class row form deep)).trans (TriplingClockNineZeroPriceBank.extends_rank base _)
  apply folded.trans
  apply Iff.symm
  apply TriplingClockNineSignedBridge.physical hp (by clear * -row;omega) form
    ((by decide : 256∣1099511627776).trans deep) cap below pay
  let k := v/4374
  have vk : v=1729+4374*k := by dsimp [k];rw [←row,Nat.mod_add_div]
  have paid := prices (18442,46656) k (by decide +kernel)
  rw [show worstRule.fee (18442,46656)=1 by decide,one_mul] at paid
  change rank base (18442+46656*k)≤18442+46656*k at paid
  simpa only [show (32*v-2)/3=18442+46656*k by clear * -vk;omega] using paid

theorem tripling_of_center {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ} (odd : Odd v)
    (adm : (2*u)%9=1) (shape : 27*u=1+512*v)
    (below : TriplingAgreementBelowWith (rank base) P (2*u))
    (hard : 1073741824∣3*v+1 → (P (3*v)↔P 1)) : P (3*v) ↔ P v := by
  have prices := TriplingClockNineZeroPriceBank.worst_prices hb
  have envelope : ∀ n,rank base n ≤ max (base n) (152*n) :=
    ceiling base
  have floor := (extendedTriplingWeight_ge (2*u)).trans ((hb.1 _).trans (TriplingClockNineZeroPriceBank.bounds hb _).1)
  have pay (n : ℕ) (pos : 0<n) (cost : 38*n<rank base (2*u)) : P n↔P 1 :=
    TriplingClockNineZeroPriceBank.initial_interval hp (TriplingClockNineZeroPriceBank.prices hb) below pos cost
  have paid (deep : 1073741824∣3*v+1) : P v↔P 1 := by
    have four : 4∣3*v+1 := (by decide : 4∣1073741824).trans deep
    obtain ⟨z,h⟩ := four
    have t : shortcutStep v=2*z := by
      rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr odd)];omega
    have fold : P v ↔ P z := (hp v).trans (by rw [t]; exact labels hp (shortcutFork_halvings 1 z))
    exact fold.trans (pay z (by omega) ((show 38*z<2*u by omega).trans_le floor))
  apply Trip.of_certified hp (lift_prices hb prices envelope) tripling_certified odd adm shape below floor pay
  exact fun h => (hard h).trans (paid h).symm

#print axioms adjacent_certified
#print axioms tripling_certified
#print axioms adjacent
#print axioms tripling_of_center
end CollatzConjecture.TriplingClockNineRepairedRoutes
