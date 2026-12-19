import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314Ray29Starts

namespace CollatzConjecture.Row314Ray29Periodic

open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314DyadicAnchor (align contact positive negative)
open Row314CriticalOriginal (L old)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below parent)
open Row314PositiveFloor (Pool Ticket cheap)
open Row314Ray29Transfer (B)
open Row314ResidualBuyerRank (rank)
open Row314UnitContacts (price29)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
set_option maxHeartbeats 71000000
set_option maxRecDepth 120000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {t u x y z i r k l : ℕ}

abbrev X (t : ℕ) := 1426592066453+847288609443*t
abbrev Y (t : ℕ) := 1956916415+1162261467*t

theorem arms (inv : Inv P) (t : ℕ) :
    Q P (B t) ↔ (P (X t) ↔ P (Y t)) := by
  have a := contact inv ⟨5004055690642,2972033482752⟩
    ⟨1426592066453,847288609443⟩ 24 0 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b := contact inv ⟨45036501215777,26748301344768⟩
    ⟨1956916415,1162261467⟩ 24 0 t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold Q
  rw [show 9*B t-1=45036501215777+26748301344768*t by unfold B;omega]
  exact iff_congr a b

theorem place (h : 2^1900 ∣ X t+r)
    (test : i < 2^86 ∧ 2^86 ∣ X i+r) :
    ∃ w, t=i+2^86*w := by
  have lo : 2^86 ∣ X t+r := dvd_trans (by decide +kernel : (2:ℕ)^86 ∣ 2^1900) h
  have same := (Nat.modEq_zero_iff_dvd.mpr lo).trans
    (Nat.modEq_zero_iff_dvd.mpr test.2).symm
  unfold X at same
  rw [Nat.add_right_comm 1426592066453 (847288609443*t) r,
    Nat.add_right_comm 1426592066453 (847288609443*i) r] at same
  have e : t ≡ i [MOD 2^86] :=
    (Nat.ModEq.add_left_cancel' (1426592066453+r) same).cancel_left_of_coprime (by decide +kernel)
  have m : t%2^86=i%2^86 := e
  rw [Nat.mod_eq_of_lt test.1] at m
  exact ⟨t/2^86,by rw [← m,Nat.mod_add_div]⟩

theorem scale {h j m a : ℕ} (dv : 2^1900 ∣ m) (e : 2^j*x=a*m)
    (ok : j+h ≤ 1900) : 2^h ∣ x := by
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < (2:ℕ)^j by positivity)
  rw [← pow_add,e]
  exact dvd_trans (pow_dvd_pow 2 ok) (dvd_mul_of_dvd_right dv a)

theorem close (inv : Inv P) (low : Below old P (B t))
    (lo : P (X t) ↔ P (x-1)) (hi : P (Y t) ↔ P (1+y))
    (p : 0 < x) (q : 0 < y) (u : 2^1836 ∣ x) (v : 2^1880 ∣ y)
    (a : 36864*x ≤ B t) (b : y ≤ B t) : Q P (B t) := by
  have h := price29 t
  have l := negative inv low p u ((Nat.mul_le_mul_left L a).trans_eq h.symm)
  have g := positive inv low q v ((Nat.mul_le_mul_left L b).trans_eq h.symm)
  exact (arms inv t).mpr ((lo.trans l).trans (hi.trans g).symm)

theorem receipt1 (w : ℕ) : Ticket (8457331731424460983937338497382912279651848754+57803531554591375182860581762704553023501238272*w) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised;omega,?_⟩
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b41472_33508,.b41472_33508Path,
    Row314JointInterior.b41472_33508[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (8457331731424460983937338497382912279651848754+57803531554591375182860581762704553023501238272*w)%1207959552=2183959090%1207959552
  omega

theorem branch1 (inv : Inv P) (low : Below old P (B t)) (h : 2^1900 ∣ X t+1) :
    Q P (B t) := by
  obtain ⟨w,e⟩ := place (i:=11320317823013571985422990) h (by decide +kernel)
  subst t
  have pay : Q P (8457331731424460983937338497382912279651848754+57803531554591375182860581762704553023501238272*w) :=
    cheap (x:=B (11320317823013571985422990+2^86*w)) low (receipt1 w) (by unfold B;norm_num <;> omega) (price29 _).ge
  have left := align inv ⟨8457331731424460983937338497382912279651848754,57803531554591375182860581762704553023501238272⟩ ⟨9591576346713978391245427289855361023,65555780903745165284921252553217277952⟩ ⟨571702500981925630047644811263,3907429033741066770846918377472⟩
    63 128 0 41 w (by decide +kernel) pay
  have right := contact inv ⟨13157169199882000536687828929842745,89925625382366481872319962350092288⟩ ⟨4683386888043934761350306293874689,32009658644406818986777955348250624⟩ 11 0 w
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply close (x:=(571702500981925630047644811264+3907429033741066770846918377472*w)) (y:=(4683386888043934761350306293874688+32009658644406818986777955348250624*w)) inv low
  · change (P (9591576346713978391245427289855361023+65555780903745165284921252553217277952*w) ↔ P (571702500981925630047644811263+3907429033741066770846918377472*w)) at left
    rw [show X (11320317823013571985422990+2^86*w)=(9591576346713978391245427289855361023+65555780903745165284921252553217277952*w) by unfold X;norm_num <;> omega,
      show (571702500981925630047644811264+3907429033741066770846918377472*w)-1=(571702500981925630047644811263+3907429033741066770846918377472*w) by omega]
    exact left
  · change (P (13157169199882000536687828929842745+89925625382366481872319962350092288*w) ↔ P (4683386888043934761350306293874689+32009658644406818986777955348250624*w)) at right
    rw [show Y (11320317823013571985422990+2^86*w)=(13157169199882000536687828929842745+89925625382366481872319962350092288*w) by unfold Y;norm_num <;> omega,
      show 1+(4683386888043934761350306293874688+32009658644406818986777955348250624*w)=(4683386888043934761350306293874689+32009658644406818986777955348250624*w) by omega]
    exact right
  · omega
  · omega
  · exact scale (a:=1) (j:=24) h (by unfold X;norm_num <;> omega) (by decide)
  · exact scale (a:=1) (j:=11) h (by unfold X;norm_num <;> omega) (by decide)
  · unfold B;norm_num <;> omega
  · unfold B;norm_num <;> omega

theorem receipt5 (w : ℕ) : Ticket (37780792247284059406572204634231391488893405490+66815492398451576701655142872359574353314054144*w) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised;omega,?_⟩
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b124416_103090,.b124416_103090Path,
    Row314JointInterior.b124416_103090[20]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (37780792247284059406572204634231391488893405490+66815492398451576701655142872359574353314054144*w)%8153726976=23063578930%8153726976
  omega

theorem branch5 (inv : Inv P) (low : Below old P (B t)) (h : 2^1900 ∣ X t+5) :
    Q P (B t) := by
  obtain ⟨w,e⟩ := place (i:=43749542359055771916097122) h (by decide +kernel)
  subst t
  have pay : Q P (37780792247284059406572204634231391488893405490+66815492398451576701655142872359574353314054144*w) :=
    cheap (x:=B (43749542359055771916097122+2^86*w)) low (receipt5 w) (by unfold B;norm_num <;> omega) (price29 _).ge
  have left := align inv ⟨37780792247284059406572204634231391488893405490,66815492398451576701655142872359574353314054144⟩ ⟨37068488909171990805272903593706389499,65555780903745165284921252553217277952⟩ ⟨12946020197998263455906267135,22895091994576563110431162368⟩
    54 108 32 53 w (by decide +kernel) pay
  have right := contact inv ⟨50848407282814802202020443887114389,89925625382366481872319962350092288⟩ ⟨2262481012522704516923394994733057,4001207330550852373347244418531328⟩ 14 0 w
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply close (x:=(12946020197998263455906267136+22895091994576563110431162368*w)) (y:=(2262481012522704516923394994733056+4001207330550852373347244418531328*w)) inv low
  · change (P (37068488909171990805272903593706389499+65555780903745165284921252553217277952*w) ↔ P (12946020197998263455906267135+22895091994576563110431162368*w)) at left
    rw [show X (43749542359055771916097122+2^86*w)=(37068488909171990805272903593706389499+65555780903745165284921252553217277952*w) by unfold X;norm_num <;> omega,
      show (12946020197998263455906267136+22895091994576563110431162368*w)-1=(12946020197998263455906267135+22895091994576563110431162368*w) by omega]
    exact left
  · change (P (50848407282814802202020443887114389+89925625382366481872319962350092288*w) ↔ P (2262481012522704516923394994733057+4001207330550852373347244418531328*w)) at right
    rw [show Y (43749542359055771916097122+2^86*w)=(50848407282814802202020443887114389+89925625382366481872319962350092288*w) by unfold Y;norm_num <;> omega,
      show 1+(2262481012522704516923394994733056+4001207330550852373347244418531328*w)=(2262481012522704516923394994733057+4001207330550852373347244418531328*w) by omega]
    exact right
  · omega
  · omega
  · exact scale (a:=3) (j:=33) h (by unfold X;norm_num <;> omega) (by decide)
  · exact scale (a:=1) (j:=14) h (by unfold X;norm_num <;> omega) (by decide)
  · unfold B;norm_num <;> omega
  · unfold B;norm_num <;> omega

theorem receipt17 (w : ℕ) : Ticket (32580750246206029903861676824200536875062129202+39594365865749082489869714294731599616778698752*w) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised;omega,?_⟩
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b124416_75954,.b124416_75954Path,
    Row314JointInterior.b124416_75954[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (32580750246206029903861676824200536875062129202+39594365865749082489869714294731599616778698752*w)%4831838208=7781610034%4831838208
  omega

theorem branch17 (inv : Inv P) (low : Below old P (B t)) (h : 2^1900 ∣ X t+17) :
    Q P (B t) := by
  obtain ⟨w,e⟩ := place (i:=63665963511846104526924254) h (by decide +kernel)
  subst t
  have pay : Q P (32580750246206029903861676824200536875062129202+39594365865749082489869714294731599616778698752*w) :=
    cheap (x:=B (63665963511846104526924254+2^86*w)) low (receipt17 w) (by unfold B;norm_num <;> omega) (price29 _).ge
  have left := align inv ⟨32580750246206029903861676824200536875062129202,39594365865749082489869714294731599616778698752⟩ ⟨38583359021759650298905906642943,46889148404892801250163020529664⟩ ⟨53943445692800862762434079952042196975,65555780903745165284921252553217277952⟩
    77 94 29 68 w (by decide +kernel) pay
  have right := contact inv ⟨73996496149246725325698326408837033,89925625382366481872319962350092288⟩ ⟨37503024969150380090536541256941569,45576252249555802815158455954833408⟩ 20 0 w
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply close (x:=(38583359021759650298905906642944+46889148404892801250163020529664*w)) (y:=(37503024969150380090536541256941568+45576252249555802815158455954833408*w)) inv low
  · have left : P (53943445692800862762434079952042196975+65555780903745165284921252553217277952*w) ↔ P (38583359021759650298905906642943+46889148404892801250163020529664*w) := left.symm
    rw [show X (63665963511846104526924254+2^86*w)=(53943445692800862762434079952042196975+65555780903745165284921252553217277952*w) by unfold X;norm_num <;> omega,
      show (38583359021759650298905906642944+46889148404892801250163020529664*w)-1=(38583359021759650298905906642943+46889148404892801250163020529664*w) by omega]
    exact left
  · change (P (73996496149246725325698326408837033+89925625382366481872319962350092288*w) ↔ P (37503024969150380090536541256941569+45576252249555802815158455954833408*w)) at right
    rw [show Y (63665963511846104526924254+2^86*w)=(73996496149246725325698326408837033+89925625382366481872319962350092288*w) by unfold Y;norm_num <;> omega,
      show 1+(37503024969150380090536541256941568+45576252249555802815158455954833408*w)=(37503024969150380090536541256941569+45576252249555802815158455954833408*w) by omega]
    exact right
  · omega
  · omega
  · exact scale (a:=3) (j:=22) h (by unfold X;norm_num <;> omega) (by decide)
  · exact scale (a:=729) (j:=20) h (by unfold X;norm_num <;> omega) (by decide)
  · unfold B;norm_num <;> omega
  · unfold B;norm_num <;> omega

def Deep (t : ℕ) := 2^1900 ∣ X t+1 ∨ 2^1900 ∣ X t+5 ∨ 2^1900 ∣ X t+17

theorem pay (inv : Inv P) (h : Deep t) (low : Below old P (B t)) :
    Q P (B t) := by
  rcases h with a|a|a
  · exact branch1 inv low a
  · exact branch5 inv low a
  exact branch17 inv low a

theorem shared (inv : Inv P) (h : Deep t) :
    Below rank P (B t) → Q P (B t) :=
  (Row314CriticalHead.step inv _).mp (pay inv h)

theorem sparse (h : Deep t) : Row314CommonSparse.Paid (B t) :=
  fun _ inv => Row314CommonSparse.replay (b:=B t) (by unfold B;omega) inv (shared inv h)

theorem outside (a : Active old (B t)) : ¬Deep t := by
  obtain ⟨_,P,inv,low,bad⟩ := a
  exact fun h => bad (pay inv h low)

def Remaining (P : ℕ → Prop) :=
  ∀ h, (∃ j c m, Row314FilteredPairs.Filtered h j c m) →
    (∀ t, parent h=B t → ¬Row314Ray29Starts.Covered t ∧ ¬Deep t) →
    Below rank P (parent h) → Q P (parent h)

theorem reduce (inv : Inv P) : Row314Ray29Starts.Remaining P ↔ Remaining P := by
  refine ⟨fun prev h g miss => prev h g (fun t e => (miss t e).1),?_⟩
  intro rest h g before
  by_cases arm : ∃ t, parent h=B t ∧ Deep t
  · obtain ⟨_,e,d⟩ := arm
    rw [e]
    exact shared inv d
  exact rest h g (fun t e => ⟨before t e,fun d => arm ⟨t,e,d⟩⟩)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314Ray29Starts.open_steps_iff.trans (reduce reachesOne_shortcut_invariant)

#print axioms arms
#print axioms place
#print axioms close
#print axioms branch1
#print axioms branch5
#print axioms branch17
#print axioms pay
#print axioms shared
#print axioms sparse
#print axioms outside
#print axioms open_steps_iff
end CollatzConjecture.Row314Ray29Periodic
