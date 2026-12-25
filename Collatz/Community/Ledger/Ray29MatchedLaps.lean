import Collatz.Community.Ledger.CollatzSameClockFirstHit
import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Ray29MatchedLaps

open CollatzSequentialRay (ray29)
open CoefficientForms (shortcut)
open CollatzSameClockFirstHit (run First)
open Row314CriticalOriginal (old L)

def target (ell v : Nat) := 10 + 4^ell * 2^223 * v
def donor (ell v : Nat) := 2 + 3^(ell-1) * 2^223 * v
def common (ell v : Nat) := 2 + 3^ell * (3^139*v)

private theorem run_add (i j n : Nat) : run (i+j) n = run j (run i n) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg shortcut ih

private theorem shortcut_value (x : Nat) :
    shortcut x = (if x % 2 = 0 then x / 2 else (3*x+1)/2) := rfl

private theorem as_iterate (i n : Nat) : run i n = shortcutStep^[i] n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change shortcut (run i n) = _
    rw [ih,Function.iterate_succ_apply']
    let x := shortcutStep^[i] n
    change (if x % 2 = 0 then x/2 else (3*x+1)/2) =
      (if Even x then x/2 else (3*x+1)/2)
    simp only [Nat.even_iff]

-- Both concrete centers hit 2 at the same clock, with one extra odd at the donor.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem controls :
    run 247 (ray29 10)=2 ∧ shortcutSlope 247 (ray29 10)=3^128 ∧
    run 247 (ray29 2)=2 ∧ shortcutSlope 247 (ray29 2)=3^129 := by decide +kernel

private theorem front (i q : Nat) :
    run 247 (ray29 (i + q*2^223)) =
    run 247 (ray29 i) + shortcutSlope 247 (ray29 i)*(3^11*q) := by
  have physical : ray29 (i + q*2^223) = ray29 i+2^247*(3^11*q) := by
    delta ray29
    ring
  rw [physical,as_iterate,shortcutIterate_add_pow,←as_iterate]

private theorem lap (z : Nat) : run 2 (2+4*z)=2+3*z := by
  change shortcut (shortcut (2+4*z))=2+3*z
  simp only [shortcut_value]
  have e : (2+4*z)%2=0 := by omega
  have o : ((2+4*z)/2)%2≠0 := by omega
  rw [ite_eq_left e,ite_eq_right o]
  omega

private theorem laps (ell z : Nat) : run (2*ell) (2+4^ell*z)=2+3^ell*z := by
  induction ell generalizing z with
  | zero =>
    change 2+4^0*z=2+3^0*z
    simp
  | succ i ih =>
    have length : 2*(i+1)=2+2*i := by omega
    have input : 4^(i+1)*z=4*(4^i*z) := by rw [Nat.pow_succ]; ac_rfl
    rw [length,run_add 2 (2*i),input,lap,show 3*(4^i*z)=4^i*(3*z) by ac_rfl,
      ih (3*z),Nat.pow_succ, Nat.mul_assoc]

/-- At clocks 247+2*ell and 247 the original buyers have this same
    explicit endpoint above 2. -/
theorem contact (ell v : Nat) (he : 0<ell) (hv : 0<v) :
    run (247+2*ell) (ray29 (target ell v))=common ell v ∧
    run 247 (ray29 (donor ell v))=common ell v ∧ 2<common ell v := by
  obtain ⟨a,b,c,d⟩ := controls
  have left : run 247 (ray29 (target ell v)) = 2+4^ell*(3^139*v) := by
    unfold target
    rw [show 4^ell*2^223*v=(4^ell*v)*2^223 by ac_rfl,front,a,b]
    ring
  have right : run 247 (ray29 (donor ell v)) = common ell v := by
    cases ell with
    | zero => omega
    | succ j =>
      unfold donor common
      rw [Nat.add_sub_cancel,show 3^j*2^223*v=(3^j*v)*2^223 by ac_rfl,front,c,d,Nat.pow_succ]
      ring
  have size := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n := ell))
    (Nat.mul_pos (by decide : 0<3^139) hv)
  refine ⟨?_,right,by unfold common; omega⟩
  rw [run_add,left,laps,common]

private theorem small {x : Nat} (le : x ≤ 2) (h : Nat) : run h x ≤ 2 := by
  induction h with
  | zero => exact le
  | succ h ih =>
    change shortcut (run h x) ≤ 2
    rw [shortcut_value]
    split <;> omega

private theorem pre {p x : Nat} (large : 2<run p x) (i : Nat) (early : i<p) :
    run i x ≠ 1 := by
  intro hit
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt early)
  rw [eq,run_add,hit] at large
  exact Nat.not_lt_of_ge (small (by decide : 1 ≤ 2) d) large

/-- Neither route visits 1 before or at its displayed contact clock. -/
theorem pre_root (ell v : Nat) (he : 0<ell) (hv : 0<v) :
    (∀ i, i ≤ 247+2*ell → run i (ray29 (target ell v)) ≠ 1) ∧
    (∀ i, i ≤ 247 → run i (ray29 (donor ell v)) ≠ 1) := by
  obtain ⟨left,right,above⟩ := contact ell v he hv
  constructor
  · intro i hi
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact pre (left.symm ▸ above) i lt
    · omega
  · intro i hi
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact pre (right.symm ▸ above) i lt
    · omega

private theorem tail_first (x p r : Nat) (large : 2<run p x) :
    First x (p+r) ↔ First (run p x) r := by
  constructor
  · intro first
    refine ⟨(run_add p r x).symm.trans first.1,?_⟩
    intro i hi
    rw [←run_add]
    exact first.2 _ (by omega)
  · exact CollatzSameClockFirstHit.prepend large

/-- A common remaining duration r gives the actual 2*ell first-hit offset. -/
theorem first (ell v r : Nat) (he : 0<ell) (hv : 0<v) :
    First (ray29 (target ell v)) ((247+2*ell)+r) ↔ First (ray29 (donor ell v)) (247+r) := by
  obtain ⟨left,right,above⟩ := contact ell v he hv
  rw [tail_first _ (247+2*ell) r (left.symm ▸ above), tail_first _ 247 r (right.symm ▸ above),
      left,right]

private theorem gain (a b c d e : Nat) (apos : 0<a) (small : 2*d < b*c) :
    2*a*(d+b*c)<3*b*(e+a*c) := by
  have h : 2*(d+b*c)<3*(b*c) := by omega
  calc
    2*a*(d+b*c) = a*(2*(d+b*c)) := by ac_rfl
    _ < a*(3*(b*c)) := Nat.mul_lt_mul_of_pos_left h apos
    _ = (3*b)*(a*c) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem values (i q v : Nat) : ray29 (i+q*2^223*v)=ray29 i+q*((2972033482752*2^223)*v) := by
  delta ray29
  ring

/-- The donor lies strictly earlier and fits the scaled original rank for
    every positive lap count and cofactor. -/
theorem priced (ell v : Nat) (he : 0<ell) (hv : 0<v) :
    donor ell v < target ell v ∧
    2*4^ell*old (ray29 (donor ell v))<3^ell*old (ray29 (target ell v)) := by
  cases ell with
  | zero => omega
  | succ j =>
    have d4 : 3^j ≤ 4^(j+1) := by
      have h : 3^j ≤ 4^j := Nat.pow_le_pow_left (by decide) j
      rw [Nat.pow_succ]; omega
    have earlier : donor (j+1) v < target (j+1) v := by
      have ss := Nat.mul_le_mul_right v (Nat.mul_le_mul_right (2^223) d4)
      unfold donor target
      rw [Nat.add_sub_cancel]
      omega
    have bounds : 2*ray29 2<2972033482752*2^223 := by decide +kernel
    let C := (2972033482752*2^223)*v
    have d0 : 2*ray29 2<3^j*C := Nat.lt_of_lt_of_le bounds
      (Nat.le_trans (Nat.le_mul_of_pos_right _ hv)
        (Nat.le_mul_of_pos_left C (Nat.pow_pos (by decide : 0<3))))
    have size : 2*4^(j+1)*ray29 (donor (j+1) v)<3^(j+1)*ray29 (target (j+1) v) := by
      unfold donor target
      rw [Nat.add_sub_cancel,values,values,Nat.pow_succ 3 j,Nat.mul_comm (3^j) 3]
      exact gain _ _ C _ _ (Nat.pow_pos (by decide)) d0
    refine ⟨earlier,?_⟩
    have pd : old (ray29 (donor (j+1) v))=L*ray29 (donor (j+1) v) := Row314UnitContacts.price29 _
    have pt : old (ray29 (target (j+1) v))=L*ray29 (target (j+1) v) := Row314UnitContacts.price29 _
    rw [pd,pt,Nat.mul_left_comm (2*4^(j+1)) L,Nat.mul_left_comm (3^(j+1)) L]
    exact Nat.mul_lt_mul_of_pos_left size Row314CriticalOriginal.lp

end CollatzConjecture.Ray29MatchedLaps
