import Collatz.Community.Ledger.Row314Gate20Table
import Collatz.Community.Ledger.Axis40WitnessSound

namespace CollatzConjecture.Row314Gate20Coverage
open Row314Gate20Table (G CS)
open Axis40Witness (ok)
def On (d r : Nat) := ∀ t : Nat, t % 2^d = r →
  ∃ (d' r' : Nat) (w : List Nat), t % 2^d' = r' ∧ ok G CS d' r' w = true

theorem accept {d r : Nat} (w : List Nat) (h : ok G CS d r w = true) : On d r :=
  fun _ hr => ⟨d,r,w,hr,h⟩

theorem branch {d r : Nat} (l : On (d+1) r) (u : On (d+1) (r+2^d)) : On d r := by
  intro t hr
  rcases Axis40Witness.mod_succ_cases hr with h | h
  · exact l t h
  · exact u t h

def All (v : List (Nat × Nat)) := ∀ p ∈ v, On p.1 p.2
theorem nil : All [] := fun _ h => by cases h
theorem cons {d r : Nat} {t : List (Nat × Nat)} (h : On d r) (rest : All t) : All ((d,r)::t) := by
  intro p hp
  rcases List.mem_cons.mp hp with eq | mem
  · subst p; exact h
  · exact rest p mem
end CollatzConjecture.Row314Gate20Coverage
