import Collatz.Community.Ledger.DirectJointCentreNow

namespace CollatzConjecture.WeightedCentreNegativeTerminalNow
open Function
open OriginalDirectSixRowsNow (C X row six_prefix)
open DirectJointCentreNow (A s)
open PreparedDebtConstructiveNow (S actualWord_identity)
open UniversalIntegerRelay (W)
open TriplingNineStackedThree
set_option maxHeartbeats 5000000

def H (r : Bool) : ℕ := if r then 12 else 24
def O (r : Bool) : ℕ := if r then 5 else 8
def E (r : Bool) : ℕ := if r then 7 else 11
def Eupper (r : Bool) : ℕ := if r then 3 else 0
def debt (r : Bool) : ℕ := if r then 9584 else 1258883
def offset (r : Bool) : ℕ := if r then 3 else 36

/-- Two short inverse branches of the negative cycle, read forwards.
They attach to the terminal -10 of the cycle, but the realized
contacts below have positive natural inputs. -/
def word (r : Bool) : List Bool :=
  if r then [false,false,false,false,true,true,false,false,true,false,true,true]
  else [true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false]

theorem word_data (r : Bool) :
    (word r).length=H r ∧ (word r).count true=O r ∧ S (word r)=debt r := by
  cases r <;> decide +kernel

private theorem price_le (r : Bool) (z : ℕ) :
    3^s r*C r z≤576*X r z := by
  cases r <;> norm_num [s,C,X] <;> omega

/-- A positive transfer of a fixed negative preimage. A future pump
of enough laps supplies the divisibility; no search of actual grades. -/
theorem lower_attach (r : Bool) (x v : ℕ)
    (hx : x+10=3^(s r+O r)*v) :
    ∃ z : ℕ, 0<C r z ∧ C r z%576=row r ∧ C r z%9=1 ∧ W (C r z)=81000*C r z ∧
      shortcutStep^[6+H r] (C r z)=x ∧ x+3<X r z ∧ C r z≤2^E r*x := by
  have hv : 1≤v := by
    by_contra! bad
    have e : v=0 := by omega
    rw [e,mul_zero] at hx
    omega
  let z := 2^H r*v-offset r
  have he : 3^O r*X r z+debt r=2^H r*x := by
    cases r <;> dsimp [z] <;> norm_num [H,O,s,debt,offset,X] at * <;> omega
  have larger : x+3<X r z := by
    cases r <;> dsimp [z] <;> norm_num [H,O,s,offset,X] at * <;> omega
  obtain ⟨hl,ho,hd⟩ := word_data r
  have pres : 3^(word r).count true*X r z+S (word r)=2^(word r).length*x := by rw [hl,ho,hd];exact he
  have hit := shortcutIterate_of_prescribedWord pres
  rw [hl] at hit
  obtain ⟨pos,res,unit,fee,pre⟩ := six_prefix r z
  have full : shortcutStep^[6+H r] (C r z)=x := by
    rw [Nat.add_comm 6,iterate_add_apply,pre,hit]
  have hmul : 3^(s r+O r)*C r z≤576*2^H r*x := calc
    _ = 3^O r*(3^s r*C r z) := by rw [pow_add];ring
    _ ≤ 3^O r*(576*X r z) := Nat.mul_le_mul_left _ (price_le r z)
    _ = 576*(3^O r*X r z) := by ring
    _ ≤ 576*(2^H r*x) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hc : 576*2^H r≤3^(s r+O r)*2^E r := by cases r <;> decide +kernel
  have hmul' : 3^(s r+O r)*C r z≤3^(s r+O r)*(2^E r*x) := by
    exact hmul.trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right x hc)
  have hsize : C r z≤2^E r*x := by
    by_contra! bad
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left bad (by positivity))) hmul'
  exact ⟨z,pos,res,unit,fee,full,larger,hsize⟩

/-- The upper contact needs only the literal six-tick row prefix. -/
theorem upper_attach (r : Bool) (y : ℕ) (hy : y%3^s r=A r) :
    ∃ z : ℕ, 0<C r z ∧ C r z%576=row r ∧ C r z%9=1 ∧ W (C r z)=81000*C r z ∧
      shortcutStep^[6] (C r z)=y ∧ X r z=y ∧ C r z≤2^Eupper r*y := by
  let z := y/3^s r
  have hX : X r z=y := by
    have h := Nat.mod_add_div y (3^s r)
    rw [hy] at h
    cases r <;> simpa [z,X,A,s] using h
  obtain ⟨pos,res,unit,fee,pre⟩ := six_prefix r z
  have hs : C r z≤2^Eupper r*y := by
    rw [←hX]
    cases r <;> norm_num [Eupper,C,X] <;> omega
  exact ⟨z,pos,res,unit,fee,pre.trans hX,hX,hs⟩

theorem price_order (r : Bool) (l u : ℕ) (h : X r u<X r l) :
    C r u<C r l := by
  cases r <;> simp [C,X] at * <;> omega

/-- Exact cash from an actual counted contact, without a finite
asymptotic error or additional factor-two headroom. -/
theorem contact_cash (p J d e x b c : ℕ)
    (hcount : shortcutOddCount J x=p) (hit : shortcutStep^[J] x=b)
    (hsize : c≤2^e*x) (cash : 2^(d+e+J)<3^p) (hb : 0<b) :
    2^d*c<b := by
  obtain ⟨_,ho,h⟩ := actualWord_identity J x
  rw [ho,hcount,hit] at h
  have hx : 3^p*x≤2^J*b := by omega
  have hh : 3^p*(2^d*c)≤2^(d+e+J)*b := calc
    _ ≤ 3^p*(2^d*(2^e*x)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsize)
    _ = 2^(d+e)*(3^p*x) := by rw [pow_add];ring
    _ ≤ 2^(d+e)*(2^J*b) := Nat.mul_le_mul_left _ hx
    _ = _ := by rw [pow_add];ring
  have hlt := hh.trans_lt (Nat.mul_lt_mul_of_pos_right cash hb)
  by_contra! bad
  exact (not_lt_of_ge (Nat.mul_le_mul_left (3^p) bad)) hlt

/-- The upper caller is 9B-1 and its odd count has two additional
odds, so the same denominator cash suffices. -/
theorem upper_cash (p J d e x b c : ℕ)
    (hcount : shortcutOddCount J x=p+2) (hit : shortcutStep^[J] x=9*b-1)
    (hsize : c≤2^e*x) (cash : 2^(d+e+J)<3^p) (hb : 0<b) :
    2^d*c<b := by
  obtain ⟨_,ho,h⟩ := actualWord_identity J x
  rw [ho,hcount,hit,pow_add] at h
  norm_num at h
  have h1 : 9*(3^p*x)≤9*(2^J*b) := by
    calc
      _ = (3^p*9)*x := by ring
      _ ≤ 2^J*(9*b-1) := by omega
      _ ≤ 2^J*(9*b) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hx : 3^p*x≤2^J*b := by omega
  have hh : 3^p*(2^d*c)≤2^(d+e+J)*b := calc
    _ ≤ 3^p*(2^d*(2^e*x)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsize)
    _ = 2^(d+e)*(3^p*x) := by rw [pow_add];ring
    _ ≤ 2^(d+e)*(2^J*b) := Nat.mul_le_mul_left _ hx
    _ = _ := by rw [pow_add];ring
  have hlt := hh.trans_lt (Nat.mul_lt_mul_of_pos_right cash hb)
  by_contra! bad
  exact (not_lt_of_ge (Nat.mul_le_mul_left (3^p) bad)) hlt

#print axioms word_data
#print axioms lower_attach
#print axioms upper_attach
#print axioms price_order
#print axioms contact_cash
#print axioms upper_cash
end CollatzConjecture.WeightedCentreNegativeTerminalNow
