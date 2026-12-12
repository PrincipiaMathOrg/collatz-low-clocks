import Collatz.Community.Ledger.CofactoredEvenHelpers
namespace CollatzConjecture.FourthCofinalPrefix
open Function
set_option maxHeartbeats 3500000
set_option maxRecDepth 64000

def D (v : ℕ) := 1584*2^120*v-4310
private def base := 1584*2^120-4310
private def baseHi := 9*base-1
private def slope := 1584*2^120
private def cert (j : ℕ) : Bool :=
  let x:=shortcutStep^[j] base
  let y:=shortcutStep^[j] baseHi
  let a:=shortcutSlope j base*(slope/2^j)
  let b:=shortcutSlope j baseHi*(9*slope/2^j)
  decide (2<x ∧ base+288<196609*x ∧ slope≤196609*a ∧
    (x<y ∧ a≤b ∨ y<x ∧ b≤a))

theorem first (v j : ℕ) (pos : 0<v) (lim : j≤120) :
    2<shortcutStep^[j] (D v) ∧ D v+288<196609*shortcutStep^[j] (D v) ∧
    shortcutStep^[j] (D v)≠shortcutStep^[j] (9*D v-1) := by
  have table : (List.range 121).all cert=true := by decide +kernel
  have facts:=of_decide_eq_true (List.all_eq_true.mp table j (List.mem_range.mpr (by omega)))
  let k:=v-1
  have sh : D v=base+slope*k := by unfold D slope base k;omega
  have hi : 9*D v-1=baseHi+(9*slope)*k := by rw [sh];unfold baseHi base slope;omega
  have div : 2^j∣slope := (Nat.pow_dvd_pow 2 lim).trans (by unfold slope;exact dvd_mul_left ..)
  have d2 : 2^j∣9*slope := div.trans (dvd_mul_left ..)
  have form (x s : ℕ) (h : 2^j∣s) :
      shortcutStep^[j] (x+s*k)=shortcutStep^[j] x+(shortcutSlope j x*(s/2^j))*k := by
    have e:=Nat.mul_div_cancel' h
    conv_lhs => rw [←e,Nat.mul_assoc,shortcutIterate_add_pow]
    rw [Nat.mul_assoc]
  rw [hi,sh,form _ _ div,form _ _ d2]
  obtain ⟨large,room,sl,ord⟩:=facts
  have h:=Nat.mul_le_mul_right k sl
  rw [Nat.mul_add,←Nat.mul_assoc 196609]
  rcases ord with ⟨seed,rate⟩|⟨seed,rate⟩ <;> have y:=Nat.mul_le_mul_right k rate <;> omega

theorem exits (v : ℕ) (pos : 0<v) :
    shortcutStep^[120] (D v)=3^101*(1584*v)-1 ∧
    shortcutStep^[120] (9*D v-1)=3^69*(14256*v)-17 := by
  have sh : D v=base+2^120*(1584*(v-1)) := by unfold D base;omega
  have hi : 9*D v-1=baseHi+2^120*(14256*(v-1)) := by unfold D baseHi base;omega
  rw [hi,sh,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[120] base=3^101*1584-1 by decide +kernel,
    show shortcutSlope 120 base=3^101 by decide +kernel,
    show shortcutStep^[120] baseHi=3^69*14256-17 by decide +kernel,
    show shortcutSlope 120 baseHi=3^69 by decide +kernel]
  omega

#print axioms first
#print axioms exits
end CollatzConjecture.FourthCofinalPrefix
