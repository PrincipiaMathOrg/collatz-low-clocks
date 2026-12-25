import Collatz.Community.Ledger.CofactoredEvenHelpers
namespace CollatzConjecture.SignedSevenPrefix
open Function
set_option maxHeartbeats 3000000
set_option maxRecDepth 64000

def K : ℕ:=23698162860765431943168
def D (v : ℕ) := K*2^336*v-64481743642613012421029
private def base := D 1
private def slope := K*2^336
private def cert (j : ℕ) : Bool := decide
  (1584*2^336<196609*shortcutStep^[j] base ∧
   1584*2^336≤196609*(shortcutSlope j base*(slope/2^j)))

theorem first (v j : ℕ) (pos : 0<v) (lim : j≤336) :
    1584*2^336*v<196609*shortcutStep^[j] (D v) := by
  have table : (List.range 337).all cert=true := by decide +kernel
  obtain ⟨head,sl⟩:=of_decide_eq_true (List.all_eq_true.mp table j (List.mem_range.mpr (by omega)))
  let k:=v-1
  have sh : D v=base+slope*k := by unfold base slope D K k;omega
  have div : 2^j∣slope := (Nat.pow_dvd_pow 2 lim).trans (by unfold slope;exact dvd_mul_left ..)
  have form : shortcutStep^[j] (base+slope*k)=shortcutStep^[j] base+(shortcutSlope j base*(slope/2^j))*k := by
    have e:=Nat.mul_div_cancel' div
    conv_lhs => rw [←e,Nat.mul_assoc,shortcutIterate_add_pow]
    rw [Nat.mul_assoc]
  have older:=Nat.mul_le_mul_right k sl
  rw [sh,form,Nat.mul_add,←Nat.mul_assoc 196609]
  have inc : v=k+1 := by unfold k;omega
  rw [inc,Nat.mul_add];omega

theorem exitAt (v : ℕ) (pos : 0<v) :
    shortcutStep^[336] (D v)=3^166*(K*v)-7 := by
  have sh : D v=base+2^336*(K*(v-1)) := by unfold base D K;omega
  rw [sh,shortcutIterate_add_pow,
    show shortcutStep^[336] base=3^166*K-7 by decide +kernel,
    show shortcutSlope 336 base=3^166 by decide +kernel]
  unfold K;omega
#print axioms first
#print axioms exitAt
end CollatzConjecture.SignedSevenPrefix
