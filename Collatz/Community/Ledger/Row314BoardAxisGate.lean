import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.Row314BoardB16Cheap
import Collatz.Community.Ledger.Row314BoardT22Cheap
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314BoardAxisGate
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CarrySix (Book Edge)
open Row314ConditionalInterior (Registered Transition)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314FootInterior (Receipt)

def buyer : Form := ⟨204762898,301989888⟩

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

/-- The physical output of the six-family Carry gate b6561_3297[16]. -/
def gate (u : ℕ) : ℕ := 165393231634 + 110075314176*u

private theorem direct {x : ℕ} (path : Row314RepriceLower.DirectImages x) (j : ℕ)
    (eqn : value buyer j = x) : ∃ u, x = gate u := by
  cases path with
    | ray0 t => exact (miss (f:=⟨169400530,143327232⟩) (by decide +kernel) j t eqn).elim
    | ray1 t => exact (miss (f:=⟨217176274,143327232⟩) (by decide +kernel) j t eqn).elim
    | ray2 t => exact (miss (f:=⟨301156498,254803968⟩) (by decide +kernel) j t eqn).elim
    | ray3 t => exact (miss (f:=⟨386091154,254803968⟩) (by decide +kernel) j t eqn).elim
    | ray4 t => exact (miss (f:=⟨5086988434,4831838208⟩) (by decide +kernel) j t eqn).elim
    | ray5 t => exact (miss (f:=⟨5144340754,2579890176⟩) (by decide +kernel) j t eqn).elim
    | ray6 t => exact (miss (f:=⟨23149533394,11609505792⟩) (by decide +kernel) j t eqn).elim
    | ray7 t => exact (miss (f:=⟨41154726034,20639121408⟩) (by decide +kernel) j t eqn).elim
    | ray8 t => exact (miss (f:=⟨94931992018,77309411328⟩) (by decide +kernel) j t eqn).elim
    | ray9 t => exact (miss (f:=⟨136744552594,77309411328⟩) (by decide +kernel) j t eqn).elim
    | ray10 t => exact (miss (f:=⟨154156157074,77309411328⟩) (by decide +kernel) j t eqn).elim
    | ray11 t => exact (miss (f:=⟨161728380370,154618822656⟩) (by decide +kernel) j t eqn).elim
    | ray12 t => exact (miss (f:=⟨173067324562,97844723712⟩) (by decide +kernel) j t eqn).elim
    | ray13 t => exact (miss (f:=⟨200822465746,173946175488⟩) (by decide +kernel) j t eqn).elim
    | ray14 t => exact (miss (f:=⟨280554874066,173946175488⟩) (by decide +kernel) j t eqn).elim
    | ray15 t => exact (miss (f:=⟨357017716882,309237645312⟩) (by decide +kernel) j t eqn).elim
    | ray16 t => exact (miss (f:=⟨498764220562,309237645312⟩) (by decide +kernel) j t eqn).elim
    | ray17 t => exact (miss (f:=⟨1112012375698,660451885056⟩) (by decide +kernel) j t eqn).elim
    | ray18 t => exact (miss (f:=⟨1387729143442,1174136684544⟩) (by decide +kernel) j t eqn).elim
    | ray19 t => exact (miss (f:=⟨1451960903314,1391569403904⟩) (by decide +kernel) j t eqn).elim
    | ray20 t => exact (miss (f:=⟨1471344879250,1391569403904⟩) (by decide +kernel) j t eqn).elim
    | ray21 t => exact (miss (f:=⟨1625963701906,1391569403904⟩) (by decide +kernel) j t eqn).elim
    | ray22 t => exact (miss (f:=⟨1761198548626,1391569403904⟩) (by decide +kernel) j t eqn).elim
    | ray23 t => exact (miss (f:=⟨1779108038290,1174136684544⟩) (by decide +kernel) j t eqn).elim
    | ray24 t => exact (miss (f:=⟨1779342873490,1391569403904⟩) (by decide +kernel) j t eqn).elim
    | ray25 t => exact (miss (f:=⟨2089820169874,1391569403904⟩) (by decide +kernel) j t eqn).elim
    | ray26 t => exact (miss (f:=⟨2225055016594,1391569403904⟩) (by decide +kernel) j t eqn).elim
    | ray27 t => exact (miss (f:=⟨2379673839250,1391569403904⟩) (by decide +kernel) j t eqn).elim
    | ray28 t => exact (miss (f:=⟨2399057815186,1391569403904⟩) (by decide +kernel) j t eqn).elim
    | ray29 t => exact (miss (f:=⟨5004055690642,2972033482752⟩) (by decide +kernel) j t eqn).elim
    | ray30 t => exact (miss (f:=⟨6005282197906,4696546738176⟩) (by decide +kernel) j t eqn).elim
    | ray31 t => exact (miss (f:=⟨6244781145490,5283615080448⟩) (by decide +kernel) j t eqn).elim
    | ray32 t => exact (miss (f:=⟨6728384849554,4174708211712⟩) (by decide +kernel) j t eqn).elim
    | ray33 t => exact (miss (f:=⟨7346860140178,4174708211712⟩) (by decide +kernel) j t eqn).elim
    | ray34 t => exact (miss (f:=⟨7482094986898,4174708211712⟩) (by decide +kernel) j t eqn).elim
    | ray35 t => exact (miss (f:=⟨8005986172306,5283615080448⟩) (by decide +kernel) j t eqn).elim
    | ray36 t => exact (miss (f:=⟨8100570277522,4174708211712⟩) (by decide +kernel) j t eqn).elim
    | ray37 t => exact (miss (f:=⟨8896099005586,5283615080448⟩) (by decide +kernel) j t eqn).elim
    | ray38 t => exact (miss (f:=⟨11101833147538,9393093476352⟩) (by decide +kernel) j t eqn).elim
    | ray39 t => exact (miss (f:=⟨14232864306322,9393093476352⟩) (by decide +kernel) j t eqn).elim
    | ray40 t => exact ⟨244+192*t,by unfold gate; ring⟩
    | ray41 t => exact (miss (f:=⟨189640977565330,95105071448064⟩) (by decide +kernel) j t eqn).elim
    | ray42 t => exact (miss (f:=⟨853384399043986,427972821516288⟩) (by decide +kernel) j t eqn).elim
    | ray43 t => exact (miss (f:=⟨1517127820522642,760840571584512⟩) (by decide +kernel) j t eqn).elim

set_option maxHeartbeats 50000000 in
private theorem inside {f : Form} {rs : List Receipt} (book : Registered f rs) :
    rs.all (fun r => apart r.gate.form) = true := by
  cases book <;> decide +kernel

private def carryOK (f : Form) (g : Gate) : Bool :=
  apart g.form || decide
    ((f = ⟨1152946,1119744⟩ ∧ g.form = ⟨5042987794,4897760256⟩) ∨
     (f = ⟨13184434,10077696⟩ ∧ g.form = ⟨21625767442,16529940864⟩) ∨
     (f = ⟨2056114,1119744⟩ ∧ g.form = ⟨15176431954,8264970432⟩) ∨
     (f = ⟨34187698,30233088⟩ ∧ g.form = ⟨6230707858,5509980288⟩) ∨
     (f = ⟨45426610,30233088⟩ ∧ g.form = ⟨165393231634,110075314176⟩))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem carry {f : Form} {gs : List Gate} (book : Book f gs) :
    gs.all (carryOK f) = true := by
  cases book <;> decide +kernel

private theorem parent1 {j t : ℕ}
    (eqn : value buyer j = value ⟨5042987794,4897760256⟩ t) :
    (value ⟨1152946,1119744⟩ t) % 127401984 = 27404722 := by
  change 204762898+301989888*j = 5042987794+4897760256*t at eqn
  have factored : 204762898+9216*(524981+531441*t) = 204762898+9216*(32768*j) :=
    calc
      _ = 5042987794+4897760256*t := by ring
      _ = 204762898+301989888*j := eqn.symm
      _ = _ := by ring
  have normalized : 524981+531441*t = 32768*j :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9216) (Nat.add_left_cancel factored)
  have balance : (1152946+1119744*t) + 127401984*(6058116*t+5984476) =
      27404722+127401984*(373536*j) :=
    calc
      _ = 27404722+1452307968*(524981+531441*t) := by ring
      _ = 27404722+1452307968*(32768*j) := by rw [normalized]
      _ = _ := by ring
  have reduced := congrArg (fun z : ℕ => z % 127401984) balance
  change (1152946+1119744*t) % 127401984 = 27404722
  simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using reduced

private theorem parent2 {j t : ℕ}
    (eqn : value buyer j = value ⟨21625767442,16529940864⟩ t) :
    (value ⟨13184434,10077696⟩ t) % 21233664 = 12603826 := by
  change 204762898+301989888*j = 21625767442+16529940864*t at eqn
  have factored : 204762898+1152*(18594622+14348907*t) = 204762898+1152*(262144*j) :=
    calc
      _ = 21625767442+16529940864*t := by ring
      _ = 204762898+301989888*j := eqn.symm
      _ = _ := by ring
  have normalized : 18594622+14348907*t = 262144*j :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1152) (Nat.add_left_cancel factored)
  have balance : (13184434+10077696*t) + 21233664*(3943062828*t+5109780335) =
      12603826+21233664*(72036864*j) :=
    calc
      _ = 12603826+5834985984*(18594622+14348907*t) := by ring
      _ = 12603826+5834985984*(262144*j) := by rw [normalized]
      _ = _ := by ring
  have reduced := congrArg (fun z : ℕ => z % 21233664) balance
  change (13184434+10077696*t) % 21233664 = 12603826
  simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using reduced

private theorem parent3 {j t : ℕ}
    (eqn : value buyer j = value ⟨15176431954,8264970432⟩ t) :
    (value ⟨2056114,1119744⟩ t) % 339738624 = 297295282 := by
  change 204762898+301989888*j = 15176431954+8264970432*t at eqn
  have factored : 204762898+576*(25992481+14348907*t) = 204762898+576*(524288*j) :=
    calc
      _ = 15176431954+8264970432*t := by ring
      _ = 204762898+301989888*j := eqn.symm
      _ = _ := by ring
  have normalized : 25992481+14348907*t = 524288*j :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 576) (Nat.add_left_cancel factored)
  have balance : (2056114+1119744*t) + 339738624*(511657992*t+926848341) =
      297295282+339738624*(18695232*j) :=
    calc
      _ = 297295282+12114510336*(25992481+14348907*t) := by ring
      _ = 297295282+12114510336*(524288*j) := by rw [normalized]
      _ = _ := by ring
  have reduced := congrArg (fun z : ℕ => z % 339738624) balance
  change (2056114+1119744*t) % 339738624 = 297295282
  simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using reduced

private theorem parent4 {j t : ℕ}
    (eqn : value buyer j = value ⟨6230707858,5509980288⟩ t) :
    (value ⟨34187698,30233088⟩ t) % 1811939328 = 554564530 := by
  change 204762898+301989888*j = 6230707858+5509980288*t at eqn
  have factored : 204762898+1152*(5230855+4782969*t) = 204762898+1152*(262144*j) :=
    calc
      _ = 6230707858+5509980288*t := by ring
      _ = 204762898+301989888*j := eqn.symm
      _ = _ := by ring
  have normalized : 5230855+4782969*t = 262144*j :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1152) (Nat.add_left_cancel factored)
  have balance : (34187698+30233088*t) + 1811939328*(18280798389*t+19992645919) =
      554564530+1811939328*(1001930310*j) :=
    calc
      _ = 554564530+6925342302720*(5230855+4782969*t) := by ring
      _ = 554564530+6925342302720*(262144*j) := by rw [normalized]
      _ = _ := by ring
  have reduced := congrArg (fun z : ℕ => z % 1811939328) balance
  change (34187698+30233088*t) % 1811939328 = 554564530
  simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using reduced

private theorem incoming {b c : ℕ} (price : Row314TwoFamilyIndependentFootprints.CheapSix b)
    (path : Edge b c) (j : ℕ) (eqn : value buyer j = c) : ∃ u, c = gate u := by
  obtain ⟨f,gs,book,g,mem,t,rfl,rfl⟩ := path
  have ok := List.all_eq_true.mp (carry book) g mem
  rcases Bool.or_eq_true_iff.mp ok with away | contact
  · exact (miss away j t eqn).elim
  rcases of_decide_eq_true contact with
    ⟨rfl,form⟩ | ⟨rfl,form⟩ | ⟨rfl,form⟩ | ⟨rfl,form⟩ | ⟨_,form⟩
  · rw [form] at eqn
    exact (Row314BoardB16Cheap.no_cheap (Or.inl (parent1 eqn)) price).elim
  · rw [form] at eqn
    exact (Row314BoardT22Cheap.no_cheap (Or.inl (parent2 eqn)) price).elim
  · rw [form] at eqn
    exact (Row314BoardB16Cheap.no_cheap (Or.inr (Or.inr (Or.inl (parent3 eqn)))) price).elim
  · rw [form] at eqn
    exact (Row314BoardT22Cheap.no_cheap (Or.inr (parent4 eqn)) price).elim
  · exact ⟨t,by rw [form]; rfl⟩

/-- On the common nineteen-bit prefix every physical Shield is the named Carry gate. -/
theorem on_gate (j : ℕ) (sh : Shield (value buyer j)) :
    ∃ u, value buyer j = gate u := by
  generalize eqn : value buyer j = c at sh ⊢
  cases sh with
  | seed _ license =>
    rcases license with start | ⟨b,price,edge⟩
    · exact direct start j eqn
    · exact incoming price edge j eqn
  | next _ step =>
    obtain ⟨_,f,rs,book,r,mem,t,_,dest⟩ := step
    exact (miss (List.all_eq_true.mp (inside book) r mem) j t (eqn.trans dest)).elim

theorem gate20 (j : ℕ) (sh : Shield (204762898+603979776*j)) :
    ∃ t, 204762898+603979776*j = 385543859986+440301256704*t := by
  obtain ⟨u,hu⟩ := on_gate (0+2*j) (by
    change Shield (204762898+301989888*_)
    convert sh using 1
    ring)
  change 204762898+301989888*(0+2*j) = 165393231634+110075314176*u at hu
  have balance : 204762898+150994944*(4*j) = 204762898+150994944*(1094+729*u) := by
    calc
      _ = 204762898+301989888*(0+2*j) := by ring
      _ = _ := hu
      _ = _ := by ring
  have normed := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 150994944) (Nat.add_left_cancel balance)
  have residue : u+4*(182*u+274) = 2+4*(1*j) :=
    calc
      _ = 2+1*(1094+729*u) := by ring
      _ = 2+1*(4*j) := by rw [normed]
      _ = _ := by ring
  have modEq : u % 4 = 2 := by
    simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using congrArg (fun x : ℕ => x % 4) residue
  have split := Nat.mod_add_div u 4
  rw [modEq] at split
  refine ⟨u/4,?_⟩
  calc
    _ = 204762898+301989888*(0+2*j) := by ring
    _ = _ := hu
    _ = 165393231634+110075314176*(2+4*(u/4)) := by rw [split]
    _ = _ := by ring

theorem gate21 (j : ℕ) (sh : Shield (1110732562+1207959552*j)) :
    ∃ t, 1110732562+1207959552*j = 165393231634+880602513408*t := by
  obtain ⟨u,hu⟩ := on_gate (3+4*j) (by
    change Shield (204762898+301989888*_)
    convert sh using 1
    ring)
  change 204762898+301989888*(3+4*j) = 165393231634+110075314176*u at hu
  have balance : 1110732562+150994944*(8*j) = 1110732562+150994944*(1088+729*u) := by
    calc
      _ = 204762898+301989888*(3+4*j) := by ring
      _ = _ := hu
      _ = _ := by ring
  have normed := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 150994944) (Nat.add_left_cancel balance)
  have residue : u+8*(91*u+136) = 0+8*(1*j) :=
    calc
      _ = 0+1*(1088+729*u) := by ring
      _ = 0+1*(8*j) := by rw [normed]
      _ = _ := by ring
  have modEq : u % 8 = 0 := by
    simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using congrArg (fun x : ℕ => x % 8) residue
  have split := Nat.mod_add_div u 8
  rw [modEq] at split
  refine ⟨u/8,?_⟩
  calc
    _ = 204762898+301989888*(3+4*j) := by ring
    _ = _ := hu
    _ = 165393231634+110075314176*(0+8*(u/8)) := by rw [split]
    _ = _ := by ring

theorem gate22 (j : ℕ) (sh : Shield (506752786+2415919104*j)) :
    ∃ t, 506752786+2415919104*j = 1486297001746+1761205026816*t := by
  obtain ⟨u,hu⟩ := on_gate (1+8*j) (by
    change Shield (204762898+301989888*_)
    convert sh using 1
    ring)
  change 204762898+301989888*(1+8*j) = 165393231634+110075314176*u at hu
  have balance : 506752786+150994944*(16*j) = 506752786+150994944*(1092+729*u) := by
    calc
      _ = 204762898+301989888*(1+8*j) := by ring
      _ = _ := hu
      _ = _ := by ring
  have normed := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 150994944) (Nat.add_left_cancel balance)
  have residue : u+16*(410*u+615) = 12+16*(9*j) :=
    calc
      _ = 12+9*(1092+729*u) := by ring
      _ = 12+9*(16*j) := by rw [normed]
      _ = _ := by ring
  have modEq : u % 16 = 12 := by
    simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using congrArg (fun x : ℕ => x % 16) residue
  have split := Nat.mod_add_div u 16
  rw [modEq] at split
  refine ⟨u/16,?_⟩
  calc
    _ = 204762898+301989888*(1+8*j) := by ring
    _ = _ := hu
    _ = 165393231634+110075314176*(12+16*(u/16)) := by rw [split]
    _ = _ := by ring

theorem gate23 (j : ℕ) (sh : Shield (1714712338+4831838208*j)) :
    ∃ t, 1714712338+4831838208*j = 605694488338+3522410053632*t := by
  obtain ⟨u,hu⟩ := on_gate (5+16*j) (by
    change Shield (204762898+301989888*_)
    convert sh using 1
    ring)
  change 204762898+301989888*(5+16*j) = 165393231634+110075314176*u at hu
  have balance : 1714712338+150994944*(32*j) = 1714712338+150994944*(1084+729*u) := by
    calc
      _ = 204762898+301989888*(5+16*j) := by ring
      _ = _ := hu
      _ = _ := by ring
  have normed := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 150994944) (Nat.add_left_cancel balance)
  have residue : u+32*(205*u+305) = 4+32*(9*j) :=
    calc
      _ = 4+9*(1084+729*u) := by ring
      _ = 4+9*(32*j) := by rw [normed]
      _ = _ := by ring
  have modEq : u % 32 = 4 := by
    simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using congrArg (fun x : ℕ => x % 32) residue
  have split := Nat.mod_add_div u 32
  rw [modEq] at split
  refine ⟨u/32,?_⟩
  calc
    _ = 204762898+301989888*(5+16*j) := by ring
    _ = _ := hu
    _ = 165393231634+110075314176*(4+32*(u/32)) := by rw [split]
    _ = _ := by ring

theorem gate24 (j : ℕ) (sh : Shield (8962469650+9663676416*j)) :
    ∃ t, 8962469650+9663676416*j = 2366899515154+7044820107264*t := by
  obtain ⟨u,hu⟩ := on_gate (29+32*j) (by
    change Shield (204762898+301989888*_)
    convert sh using 1
    ring)
  change 204762898+301989888*(29+32*j) = 165393231634+110075314176*u at hu
  have balance : 8962469650+150994944*(64*j) = 8962469650+150994944*(1036+729*u) := by
    calc
      _ = 204762898+301989888*(29+32*j) := by ring
      _ = _ := hu
      _ = _ := by ring
  have normed := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 150994944) (Nat.add_left_cancel balance)
  have residue : u+64*(467*u+664) = 20+64*(41*j) :=
    calc
      _ = 20+41*(1036+729*u) := by ring
      _ = 20+41*(64*j) := by rw [normed]
      _ = _ := by ring
  have modEq : u % 64 = 20 := by
    simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using congrArg (fun x : ℕ => x % 64) residue
  have split := Nat.mod_add_div u 64
  rw [modEq] at split
  refine ⟨u/64,?_⟩
  calc
    _ = 204762898+301989888*(29+32*j) := by ring
    _ = _ := hu
    _ = 165393231634+110075314176*(20+64*(u/64)) := by rw [split]
    _ = _ := by ring

#print axioms on_gate
#print axioms gate23
#print axioms gate24
end CollatzConjecture.Row314BoardAxisGate
