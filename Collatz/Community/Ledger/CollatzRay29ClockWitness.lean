import Collatz.Community.Ledger.CollatzSequentialRay

namespace CollatzConjecture.CollatzRay29ClockWitness
open CollatzSequentialRay CoefficientForms

private def firstAt : Nat → Nat → Bool
  | 0, x => shortcut x == 1
  | h+1, x => if shortcut x = 1 then false else firstAt h (shortcut x)

private theorem clock_sound (B : Nat → Nat) (h n : Nat)
    (ok : firstAt h (state B n).2 = true) :
    (∀ j < h, ¬event B (n+j)) ∧ event B (n+h) ∧ (state B (n+h)).1 = (state B n).1 := by
  induction h generalizing n with
  | zero =>
    exact ⟨by omega, by simpa [firstAt, event] using ok, rfl⟩
  | succ h ih =>
    by_cases hit : shortcut (state B n).2 = 1
    · simp [firstAt, hit] at ok
    · have ns : state B (n+1) = ((state B n).1, shortcut (state B n).2) := by
        simp only [state, ite_eq_right hit]
      have rest : firstAt h (state B (n+1)).2 = true := by
        simpa only [firstAt, ite_eq_right hit, ns] using ok
      obtain ⟨none, yes, same⟩ := ih (n+1) rest
      have idx : n+(h+1) = n+1+h := by omega
      refine ⟨?_, idx ▸ yes, ?_⟩
      · intro j hj
        cases j with
        | zero => exact hit
        | succ j =>
          have ix : n+(j+1) = n+1+j := by omega
          rw [ix]
          exact none j (by omega)
      · rw [idx, same, ns]

/-- Each entry counts the steps before the step completing the current buyer. -/
def Schedule (B : Nat → Nat) : Nat → List Nat → Prop
  | _, [] => True
  | n, h :: hs =>
    (∀ j < h, ¬event B (n+j)) ∧ event B (n+h) ∧ Schedule B (n+h+1) hs

private def check (B : Nat → Nat) : Nat → List Nat → Bool
  | _, [] => true
  | t, h :: hs => firstAt h (B t) && check B (t+1) hs

private theorem schedule_sound (B : Nat → Nat) (hs : List Nat) (n t : Nat)
    (init : state B n = (t, B t)) (ok : check B t hs = true) : Schedule B n hs := by
  induction hs generalizing n t with
  | nil => trivial
  | cons h hs ih =>
    obtain ⟨one, tail⟩ := Bool.and_eq_true_iff.mp ok
    have current : firstAt h (state B n).2 = true := by simpa only [init] using one
    obtain ⟨none, yes, same⟩ := clock_sound B h n current
    have next : state B (n+h+1) = (t+1, B (t+1)) := by
      simp only [state, ite_eq_left (show shortcut (state B (n+h)).2 = 1 from yes), same, init]
    exact ⟨none, yes, ih (n+h+1) (t+1) next tail⟩

def beforeEach : List Nat := [257, 199, 247, 371, 235, 205, 180, 180, 193, 342, 247, 130, 157, 225, 257, 203, 143, 186, 213, 221, 159, 175, 275, 207, 345, 191, 280, 166, 239, 220, 323, 174, 339, 347, 320, 255, 328, 252, 233, 187, 325, 241, 149]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem ray29_first_forty_three : Schedule ray29 0 beforeEach := by
  exact schedule_sound ray29 beforeEach 0 0 rfl (by decide +kernel)

theorem clock_totals : beforeEach.length = 43 ∧ beforeEach.sum + beforeEach.length = 10164 ∧
    (∀ h ∈ beforeEach.tail, 130 ≤ h) := by decide +kernel

#print axioms ray29_first_forty_three
#print axioms clock_totals
end CollatzConjecture.CollatzRay29ClockWitness
