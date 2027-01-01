import Collatz.Community.Ledger.WeightedCentreNegativeTerminalNow

namespace CollatzConjecture.WeightedCentreAffinePriceCompilerNow
open Function
open PreparedDebtConstructiveNow (actualWord_identity)
set_option maxHeartbeats 5000000

/-- On a whole positive raw quotient, the leading price comparison and
the price comparison at quotient one jointly certify exact strict order.
This credits the actual lower terminal multiplier as well as the upper. -/
theorem price_order (mL mU DL DU v cL cU : ℕ)
    (hv : 0<v) (hL : cL+DL=mL*v) (hU : cU+DU=mU*v)
    (slope : mU ≤ mL) (boundary : mU+DL < mL+DU) : cU<cL := by
  let w := v-1
  have he : v=w+1 := by dsimp [w];omega
  have hl : cL+DL=mL*w+mL := by rw [hL,he,Nat.mul_add,mul_one]
  have hu : cU+DU=mU*w+mU := by rw [hU,he,Nat.mul_add,mul_one]
  have hm : mU*w ≤ mL*w := Nat.mul_le_mul_right w slope
  omega

/-- Exact raw-denominator cash. The seed contact supplies the full
odd credit. The constant term is handled once by its actual price debt,
not by discarding the affine information or taking an asymptotic limit. -/
theorem paid_affine (rho ell c G v x B J p d m D donor : ℕ)
    (_hrho : 0<rho) (hv : 0<v)
    (hseed : rho*x+c=ell*G*v)
    (hcount : shortcutOddCount J x=p) (hit : shortcutStep^[J] x=B)
    (hprice : donor+D=m*v)
    (cash : rho*2^(d+J)*m<ell*G*3^p)
    (head : c*3^p≤rho*2^(d+J)*D) :
    2^d*donor<B := by
  obtain ⟨_,ho,ha⟩ := actualWord_identity J x
  rw [ho,hcount,hit] at ha
  have hx : 3^p*x≤2^J*B := by omega
  have hparent : ell*G*3^p*v≤rho*2^J*B+c*3^p := calc
    _ = (ell*G*v)*3^p := by ring
    _ = (rho*x+c)*3^p := by rw [hseed]
    _ = rho*(3^p*x)+c*3^p := by ring
    _ ≤ rho*(2^J*B)+c*3^p := Nat.add_le_add_right (Nat.mul_le_mul_left rho hx) _
    _ = _ := by ring
  have hmul : rho*2^J*(2^d*donor)+rho*2^(d+J)*D<rho*2^J*B+c*3^p := calc
    _ = rho*2^(d+J)*(donor+D) := by rw [pow_add];ring
    _ = (rho*2^(d+J)*m)*v := by rw [hprice];ring
    _ < ell*G*3^p*v := Nat.mul_lt_mul_of_pos_right cash hv
    _ ≤ _ := hparent
  have hlt : rho*2^J*(2^d*donor)<rho*2^J*B := by omega
  by_contra! bad
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ bad)) hlt

#print axioms price_order
#print axioms paid_affine
end CollatzConjecture.WeightedCentreAffinePriceCompilerNow
