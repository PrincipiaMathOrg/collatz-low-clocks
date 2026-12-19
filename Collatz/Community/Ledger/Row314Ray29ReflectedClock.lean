import Collatz.Community.Ledger.CollatzCompletionExponent

namespace CollatzConjecture.Row314Ray29ReflectedClock

open CoefficientForms (shortcut Hits hits_step)
open CollatzCompletionExponent (Model ones)
open CollatzSequentialRay (ray29)

/-- Fuel counts remaining ordinary shortcut steps. -/
def atClock : Nat → Nat → Bool
  | 0, x => x == 1
  | h+1, x => x != 1 && atClock h (shortcut x)

private def completes : Nat → Nat → Bool
  | 0, x => x == 1
  | h+1, x => x == 1 || completes h (shortcut x)

private theorem reaches_of_completes {h x : Nat} (yes : completes h x = true) : Hits x := by
  induction h generalizing x with
  | zero =>
    have eq : x=1 := by simpa [completes] using yes
    exact eq ▸ Hits.one
  | succ h ih =>
    by_cases eq : x=1
    · exact eq ▸ Hits.one
    · exact (hits_step _).mpr (ih (by simpa [completes, eq] using yes))

private def group (b : Nat) : Bool :=
  (List.range 32).all (fun j => completes 489 (ray29 (32*b+j)))

set_option maxRecDepth 5000
set_option maxHeartbeats 10000000

private theorem part0 : group 0 = true := by decide +kernel
private theorem part1 : group 1 = true := by decide +kernel
private theorem part2 : group 2 = true := by decide +kernel
private theorem part3 : group 3 = true := by decide +kernel
private theorem part4 : group 4 = true := by decide +kernel
private theorem part5 : group 5 = true := by decide +kernel
private theorem part6 : group 6 = true := by decide +kernel
private theorem part7 : group 7 = true := by decide +kernel
private theorem part8 : group 8 = true := by decide +kernel
private theorem part9 : group 9 = true := by decide +kernel
private theorem part10 : group 10 = true := by decide +kernel
private theorem part11 : group 11 = true := by decide +kernel
private theorem part12 : group 12 = true := by decide +kernel
private theorem part13 : group 13 = true := by decide +kernel
private theorem part14 : group 14 = true := by decide +kernel
private theorem part15 : group 15 = true := by decide +kernel
private theorem part16 : group 16 = true := by decide +kernel
private theorem part17 : group 17 = true := by decide +kernel
private theorem part18 : group 18 = true := by decide +kernel
private theorem part19 : group 19 = true := by decide +kernel
private theorem part20 : group 20 = true := by decide +kernel
private theorem part21 : group 21 = true := by decide +kernel
private theorem part22 : group 22 = true := by decide +kernel
private theorem part23 : group 23 = true := by decide +kernel
private theorem part24 : group 24 = true := by decide +kernel
private theorem part25 : group 25 = true := by decide +kernel
private theorem part26 : group 26 = true := by decide +kernel
private theorem part27 : group 27 = true := by decide +kernel
private theorem part28 : group 28 = true := by decide +kernel
private theorem part29 : group 29 = true := by decide +kernel
private theorem part30 : group 30 = true := by decide +kernel

private theorem group_ok (b : Nat) (hb : b < 31) : group b = true := by
  match b with
  | 0 => exact part0
  | 1 => exact part1
  | 2 => exact part2
  | 3 => exact part3
  | 4 => exact part4
  | 5 => exact part5
  | 6 => exact part6
  | 7 => exact part7
  | 8 => exact part8
  | 9 => exact part9
  | 10 => exact part10
  | 11 => exact part11
  | 12 => exact part12
  | 13 => exact part13
  | 14 => exact part14
  | 15 => exact part15
  | 16 => exact part16
  | 17 => exact part17
  | 18 => exact part18
  | 19 => exact part19
  | 20 => exact part20
  | 21 => exact part21
  | 22 => exact part22
  | 23 => exact part23
  | 24 => exact part24
  | 25 => exact part25
  | 26 => exact part26
  | 27 => exact part27
  | 28 => exact part28
  | 29 => exact part29
  | 30 => exact part30
  | k+31 => omega

theorem small_hits {i : Nat} (hi : i ≤ 981) : Hits (ray29 i) := by
  have valid := group_ok (i/32) (by omega)
  have at_i := List.all_eq_true.mp valid (i%32) (List.mem_range.mpr (by omega))
  have eq : 32*(i/32)+i%32=i := by omega
  change completes 489 (ray29 (32*(i/32)+i%32)) = true at at_i
  rw [eq] at at_i
  exact reaches_of_completes at_i

theorem reflected_seed : atClock 115 (ray29 981) = true := by decide +kernel

set_option maxRecDepth 2000 in
theorem doubled_seed : Hits (ray29 1962) := by
  apply reaches_of_completes (h := 425)
  decide +kernel

/-- Original-bit model and actual first-hit symmetry suffice for the contradiction.
The unique clock input is the finite inverse-image certificate at 115. -/
theorem excludes_reflection {E : Nat} (model : Model ray29 E)
    (unique115 : ∀ t, atClock 115 (ray29 t) = true → t = 981)
    (reflect115 : ∀ i, 0 < i → i < ones E →
      atClock 115 (ray29 i) = true → atClock 115 (ray29 (ones E-i)) = true) : False := by
  have bad := (CollatzCompletionExponent.first ray29 (by intro t; simp [ray29]; omega) model).2
  have large : 981 < ones E := by
    exact Nat.lt_of_not_ge (fun le => bad (small_hits le))
  have mirror := unique115 _ (reflect115 981 (by decide) large reflected_seed)
  have eq : ones E = 1962 := by omega
  exact bad (eq ▸ doubled_seed)

#print axioms small_hits
#print axioms doubled_seed
#print axioms reflected_seed
#print axioms excludes_reflection
end CollatzConjecture.Row314Ray29ReflectedClock
