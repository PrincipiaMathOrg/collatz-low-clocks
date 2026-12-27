import Collatz.Community.Ledger.CollatzSameClockFirstHit

namespace CollatzConjecture.Row314Ray29ReturnPump

open CoefficientForms (shortcut)
open CollatzSequentialRay (ray29)
open CollatzSameClockFirstHit (run First)

private theorem commute (h x : Nat) : run h (shortcut x) = shortcut (run h x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg shortcut ih

private theorem step_shift (a z : Nat) :
    shortcut (a + 2*z) = shortcut a + (if a%2=0 then z else 3*z) := by
  unfold shortcut
  by_cases e : a%2=0
  · have ea : (a+2*z)%2=0 := by omega
    rw [ite_eq_left e, ite_eq_left ea, ite_eq_left e]
    omega
  · have ea : (a+2*z)%2≠0 := by omega
    rw [ite_eq_right e, ite_eq_right ea, ite_eq_right e]
    omega

/-- Reduce the intercept and update the slope after one known binary digit. -/
private def trace : Nat → Nat → Nat → Nat × Nat
  | 0, a, p => (a,p)
  | h+1, a, p => trace h (shortcut a) (if a%2=0 then p else 3*p)

private theorem sound (h a p v : Nat) :
    run h (a+2^h*p*v) = (trace h a p).1 + (trace h a p).2*v := by
  induction h generalizing a p with
  | zero =>
    change a + 2^0 * p * v = a + p * v
    simp
  | succ h ih =>
    change shortcut (run h (a+2^(h+1)*p*v)) = _
    rw [← commute, show 2^(h+1)*p*v=2*(2^h*p*v) by rw [Nat.pow_succ]; ac_rfl,
      step_shift]
    by_cases even : a%2=0
    · simpa only [trace, ite_eq_left even] using ih (shortcut a) p
    · have group : 3*(2^h*p*v)=2^h*(3*p)*v := by ac_rfl
      simp only [trace, ite_eq_right even, group]
      exact ih (shortcut a) (3*p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem controls :
    trace 259 5004055690642 177147 = (2,3^148) ∧
    trace 257 5004055690642 531441 = (2,3^148) := by decide +kernel

set_option exponentiation.threshold 1024 in
private theorem frontiers (j : Nat) :
    run 259 (ray29 (2^235*j)) = 2+3^148*j ∧
    run 257 (ray29 ((3*2^233)*j)) = 2+3^148*j := by
  have left : ray29 (2^235*j) = 5004055690642+2^259*177147*j := by
    change 5004055690642+2972033482752*(2^235*j) = _
    rw [← Nat.mul_assoc]
  have right : ray29 ((3*2^233)*j) = 5004055690642+2^257*531441*j := by
    change 5004055690642+2972033482752*((3*2^233)*j) = _
    rw [← Nat.mul_assoc]
  constructor
  · rw [left, sound, controls.1]
  · rw [right, sound, controls.2]

private theorem quarter (j : Nat) : 3*(2^235*j)/4 = (3*2^233)*j := by
  have eq : 3*(2^235*j) = ((3*2^233)*j)*4 := by
    rw [← Nat.mul_assoc, Nat.mul_right_comm (3*2^233) j 4]
  rw [eq, Nat.mul_div_cancel _ (by decide : 0<4)]

private theorem run_add (k h x : Nat) : run (k+h) x = run h (run k x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg shortcut ih

private theorem staysSmall {x : Nat} (le : x ≤ 2) (h : Nat) : run h x ≤ 2 := by
  induction h with
  | zero => exact le
  | succ h ih =>
    change shortcut (run h x) ≤ 2
    unfold shortcut
    split <;> omega

private theorem splitFirst {x k y : Nat} (eq : run k x = y) (large : 2 < y) (h : Nat) :
    First x h ↔ ∃ r, h = k+r ∧ First y r := by
  constructor
  · intro first
    have late : k ≤ h := by
      apply Nat.le_of_not_gt
      intro early
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt early)
      have small := staysSmall (by decide : 1 ≤ 2) r
      rw [← first.1, ← run_add, ← hr, eq] at small
      omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le late
    refine ⟨r,rfl,?_,?_⟩
    · rw [← eq, ← run_add]
      exact first.1
    · intro j hj
      rw [← eq, ← run_add]
      exact first.2 _ (by omega)
  · rintro ⟨r,rfl,last⟩
    rw [← eq] at large last
    exact CollatzSameClockFirstHit.prepend large last

/-- Both physical paths meet at the displayed value, including the center j=0. -/
theorem contact (j : Nat) :
    run 259 (ray29 (2^235*j)) = 2+3^148*j ∧
    run 257 (ray29 (3*(2^235*j)/4)) = 2+3^148*j := by
  rw [quarter]
  exact frontiers j

/-- Every positive buyer in the progression returns to a strictly earlier index. -/
theorem earlier {t : Nat} (positive : 0<t) (address : 2^235 ∣ t) :
    3*t/4<t ∧ run 259 (ray29 t)=run 257 (ray29 (3*t/4)) := by
  obtain ⟨j,rfl⟩ := address
  exact ⟨by omega, (contact j).1.trans (contact j).2.symm⟩

/-- The later buyer's first-hit time is exactly two more than the earlier buyer's,
whenever either path reaches one. This equivalence also covers nonarrival. -/
theorem first {t : Nat} (positive : 0<t) (address : 2^235 ∣ t) (h : Nat) :
    First (ray29 t) h ↔ ∃ d, First (ray29 (3*t/4)) d ∧ h=d+2 := by
  obtain ⟨j,rfl⟩ := address
  have pos : 0<j := Nat.pos_of_ne_zero (fun e => by simp [e] at positive)
  have large : 2<2+3^148*j := by
    have prod := Nat.mul_pos (by decide : 0<3^148) pos
    omega
  have ⟨left,right⟩ := contact j
  rw [splitFirst left large]
  constructor
  · rintro ⟨r,hr,last⟩
    exact ⟨257+r,(splitFirst right large _).2 ⟨r,rfl,last⟩,by omega⟩
  · rintro ⟨d,firstD,hd⟩
    obtain ⟨r,hr,last⟩ := (splitFirst right large _).1 firstD
    exact ⟨r,by omega,last⟩

#print axioms contact
#print axioms earlier
#print axioms first

end CollatzConjecture.Row314Ray29ReturnPump
