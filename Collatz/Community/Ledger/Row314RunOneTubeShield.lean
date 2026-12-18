import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.Row314RunOneTubeCheap
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314RunOneTubeShield
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CarrySix (Book Edge)
open Row314ConditionalInterior (Registered Transition)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314FootInterior (Receipt)

def buyer : Form := ⟨8595730,9437184⟩

private def apart (f : Form) : Bool :=
  let d := Nat.gcd buyer.slope f.slope
  decide (buyer.constant % d ≠ f.constant % d)

private theorem miss {f : Form} (ok : apart f = true) (j t : ℕ) :
    value buyer j ≠ value f t := by
  intro e
  have h := congrArg (fun n => n % Nat.gcd buyer.slope f.slope) e
  change (buyer.constant+buyer.slope*j) % _ = (f.constant+f.slope*t) % _ at h
  have hl := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left buyer.slope f.slope)
  have hr := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right buyer.slope f.slope)
  exact (of_decide_eq_true ok) (by simpa [Nat.add_mod,Nat.mul_mod,hl,hr] using h)

private theorem direct {x} (path : Row314RepriceLower.DirectImages x) (j : ℕ) :
    value buyer j ≠ x := by
  cases path with
    | ray0 t => exact miss (f:=⟨169400530,143327232⟩) (by decide +kernel) j t
    | ray1 t => exact miss (f:=⟨217176274,143327232⟩) (by decide +kernel) j t
    | ray2 t => exact miss (f:=⟨301156498,254803968⟩) (by decide +kernel) j t
    | ray3 t => exact miss (f:=⟨386091154,254803968⟩) (by decide +kernel) j t
    | ray4 t => exact miss (f:=⟨5086988434,4831838208⟩) (by decide +kernel) j t
    | ray5 t => exact miss (f:=⟨5144340754,2579890176⟩) (by decide +kernel) j t
    | ray6 t => exact miss (f:=⟨23149533394,11609505792⟩) (by decide +kernel) j t
    | ray7 t => exact miss (f:=⟨41154726034,20639121408⟩) (by decide +kernel) j t
    | ray8 t => exact miss (f:=⟨94931992018,77309411328⟩) (by decide +kernel) j t
    | ray9 t => exact miss (f:=⟨136744552594,77309411328⟩) (by decide +kernel) j t
    | ray10 t => exact miss (f:=⟨154156157074,77309411328⟩) (by decide +kernel) j t
    | ray11 t => exact miss (f:=⟨161728380370,154618822656⟩) (by decide +kernel) j t
    | ray12 t => exact miss (f:=⟨173067324562,97844723712⟩) (by decide +kernel) j t
    | ray13 t => exact miss (f:=⟨200822465746,173946175488⟩) (by decide +kernel) j t
    | ray14 t => exact miss (f:=⟨280554874066,173946175488⟩) (by decide +kernel) j t
    | ray15 t => exact miss (f:=⟨357017716882,309237645312⟩) (by decide +kernel) j t
    | ray16 t => exact miss (f:=⟨498764220562,309237645312⟩) (by decide +kernel) j t
    | ray17 t => exact miss (f:=⟨1112012375698,660451885056⟩) (by decide +kernel) j t
    | ray18 t => exact miss (f:=⟨1387729143442,1174136684544⟩) (by decide +kernel) j t
    | ray19 t => exact miss (f:=⟨1451960903314,1391569403904⟩) (by decide +kernel) j t
    | ray20 t => exact miss (f:=⟨1471344879250,1391569403904⟩) (by decide +kernel) j t
    | ray21 t => exact miss (f:=⟨1625963701906,1391569403904⟩) (by decide +kernel) j t
    | ray22 t => exact miss (f:=⟨1761198548626,1391569403904⟩) (by decide +kernel) j t
    | ray23 t => exact miss (f:=⟨1779108038290,1174136684544⟩) (by decide +kernel) j t
    | ray24 t => exact miss (f:=⟨1779342873490,1391569403904⟩) (by decide +kernel) j t
    | ray25 t => exact miss (f:=⟨2089820169874,1391569403904⟩) (by decide +kernel) j t
    | ray26 t => exact miss (f:=⟨2225055016594,1391569403904⟩) (by decide +kernel) j t
    | ray27 t => exact miss (f:=⟨2379673839250,1391569403904⟩) (by decide +kernel) j t
    | ray28 t => exact miss (f:=⟨2399057815186,1391569403904⟩) (by decide +kernel) j t
    | ray29 t => exact miss (f:=⟨5004055690642,2972033482752⟩) (by decide +kernel) j t
    | ray30 t => exact miss (f:=⟨6005282197906,4696546738176⟩) (by decide +kernel) j t
    | ray31 t => exact miss (f:=⟨6244781145490,5283615080448⟩) (by decide +kernel) j t
    | ray32 t => exact miss (f:=⟨6728384849554,4174708211712⟩) (by decide +kernel) j t
    | ray33 t => exact miss (f:=⟨7346860140178,4174708211712⟩) (by decide +kernel) j t
    | ray34 t => exact miss (f:=⟨7482094986898,4174708211712⟩) (by decide +kernel) j t
    | ray35 t => exact miss (f:=⟨8005986172306,5283615080448⟩) (by decide +kernel) j t
    | ray36 t => exact miss (f:=⟨8100570277522,4174708211712⟩) (by decide +kernel) j t
    | ray37 t => exact miss (f:=⟨8896099005586,5283615080448⟩) (by decide +kernel) j t
    | ray38 t => exact miss (f:=⟨11101833147538,9393093476352⟩) (by decide +kernel) j t
    | ray39 t => exact miss (f:=⟨14232864306322,9393093476352⟩) (by decide +kernel) j t
    | ray40 t => exact miss (f:=⟨27023769890578,21134460321792⟩) (by decide +kernel) j t
    | ray41 t => exact miss (f:=⟨189640977565330,95105071448064⟩) (by decide +kernel) j t
    | ray42 t => exact miss (f:=⟨853384399043986,427972821516288⟩) (by decide +kernel) j t
    | ray43 t => exact miss (f:=⟨1517127820522642,760840571584512⟩) (by decide +kernel) j t


set_option maxHeartbeats 50000000 in
private theorem inside {f : Form} {rs : List Receipt} (book : Registered f rs) :
    rs.all (fun r => apart r.gate.form) = true := by
  cases book <;> decide +kernel

private def carryOK (f : Form) (g : Gate) : Bool :=
  apart g.form || decide
    ((f = ⟨13184434,10077696⟩ ∧ g.form = ⟨21625767442,16529940864⟩) ∨
     (f = ⟨2056114,1119744⟩ ∧ g.form = ⟨15176431954,8264970432⟩) ∨
     (f = ⟨34187698,30233088⟩ ∧ g.form = ⟨6230707858,5509980288⟩))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem carry {f : Form} {gs : List Gate} (book : Book f gs) :
    gs.all (carryOK f) = true := by
  cases book <;> decide +kernel

private theorem parent1 {j t : ℕ}
    (eq : value buyer j = value ⟨21625767442,16529940864⟩ t) :
    (value ⟨13184434,10077696⟩ t) % 339738624 = 126237106 := by
  change 8595730+9437184*j = 21625767442+16529940864*t at eq
  have factored : 8595730+1152*(18764906+14348907*t) = 8595730+1152*(8192*j) :=
    calc
      _ = 21625767442+16529940864*t := by ring
      _ = 8595730+9437184*j := eq.symm
      _ = _ := by ring
  have normalized : 18764906+14348907*t = 8192*j :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1152) (Nat.add_left_cancel factored)
  have balance : (13184434+10077696*t) + 339738624*(13271688*t+17356164) =
      126237106+339738624*(7577*j) :=
    calc
      _ = 126237106+314233344*(18764906+14348907*t) := by ring
      _ = 126237106+314233344*(8192*j) := by rw [normalized]
      _ = _ := by ring
  have reduced := congrArg (fun z : ℕ => z % 339738624) balance
  change (13184434+10077696*t) % 339738624 = 126237106
  simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using reduced

private theorem parent2 {j t : ℕ}
    (eq : value buyer j = value ⟨15176431954,8264970432⟩ t) :
    (value ⟨2056114,1119744⟩ t) % 15925248 = 1682866 := by
  change 8595730+9437184*j = 15176431954+8264970432*t at eq
  have factored : 8595730+576*(26333049+14348907*t) = 8595730+576*(16384*j) :=
    calc
      _ = 15176431954+8264970432*t := by ring
      _ = 8595730+9437184*j := eq.symm
      _ = _ := by ring
  have normalized : 26333049+14348907*t = 16384*j :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 576) (Nat.add_left_cancel factored)
  have balance : (2056114+1119744*t) + 15925248*(10201176*t+18721152) =
      1682866+15925248*(11648*j) :=
    calc
      _ = 1682866+11321856*(26333049+14348907*t) := by ring
      _ = 1682866+11321856*(16384*j) := by rw [normalized]
      _ = _ := by ring
  have reduced := congrArg (fun z : ℕ => z % 15925248) balance
  change (2056114+1119744*t) % 15925248 = 1682866
  simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using reduced

private theorem parent3 {j t : ℕ}
    (eq : value buyer j = value ⟨6230707858,5509980288⟩ t) :
    (value ⟨34187698,30233088⟩ t) % 113246208 = 83829682 := by
  change 8595730+9437184*j = 6230707858+5509980288*t at eq
  have factored : 8595730+1152*(5401139+4782969*t) = 8595730+1152*(8192*j) :=
    calc
      _ = 6230707858+5509980288*t := by ring
      _ = 8595730+9437184*j := eq.symm
      _ = _ := by ring
  have normalized : 5401139+4782969*t = 8192*j :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1152) (Nat.add_left_cancel factored)
  have balance : (34187698+30233088*t) + 113246208*(4653936*t+5255430) =
      83829682+113246208*(7971*j) :=
    calc
      _ = 83829682+110191104*(5401139+4782969*t) := by ring
      _ = 83829682+110191104*(8192*j) := by rw [normalized]
      _ = _ := by ring
  have reduced := congrArg (fun z : ℕ => z % 113246208) balance
  change (34187698+30233088*t) % 113246208 = 83829682
  simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using reduced

private theorem no_incoming {b c : ℕ} (price : Row314TwoFamilyIndependentFootprints.CheapSix b)
    (path : Edge b c) (j : ℕ) : value buyer j ≠ c := by
  obtain ⟨f,gs,book,g,mem,t,rfl,rfl⟩ := path
  intro eq
  have ok := List.all_eq_true.mp (carry book) g mem
  rcases Bool.or_eq_true_iff.mp ok with away | contact
  · exact miss away j t eq
  rcases of_decide_eq_true contact with ⟨rfl,gate⟩ | ⟨rfl,gate⟩ | ⟨rfl,gate⟩
  · rw [gate] at eq
    exact Row314RunOneTubeCheap.no_cheap (Or.inl (parent1 eq)) price
  · rw [gate] at eq
    exact Row314RunOneTubeCheap.no_cheap (Or.inr (Or.inl (parent2 eq))) price
  · rw [gate] at eq
    exact Row314RunOneTubeCheap.no_cheap (Or.inr (Or.inr (parent3 eq))) price

/-- Neither an original licensed seed nor a later Interior edge can reach this buyer. -/
theorem outside (j : ℕ) : ¬Shield (value buyer j) := by
  intro path
  generalize eq : value buyer j = c at path
  cases path with
  | seed _ license =>
    rcases license with start | ⟨b,price,edge⟩
    · exact direct start j eq
    · exact no_incoming price edge j eq
  | next _ step =>
    obtain ⟨_,f,rs,book,r,mem,t,_,dest⟩ := step
    exact miss (List.all_eq_true.mp (inside book) r mem) j t (eq.trans dest)

/-- Covers every buyer in the whole 14923 mod 16384 tube. -/
theorem outside_tube (j : ℕ) :
    ¬Row314TwoFamilyIndependentFootprints.Shield (82+576*(14923+16384*j)) := by
  have eq : 82+576*(14923+16384*j) = value buyer j := by
    change 82+576*(14923+16384*j) = 8595730+9437184*j
    ring
  rw [eq]
  exact outside j

/-- The exact run (1,64) is a subprogression of the tube. -/
theorem outside64 (n : ℕ) :
    ¬Row314TwoFamilyIndependentFootprints.Shield
      (82+576*(26974251279251552843+2^66*n)) := by
  have eq : 26974251279251552843+2^66*n = 14923+16384*(1646377641555880+4503599627370496*n) := by ring
  rw [eq]
  exact outside_tube _

#print axioms outside_tube
#print axioms outside64
end CollatzConjecture.Row314RunOneTubeShield
