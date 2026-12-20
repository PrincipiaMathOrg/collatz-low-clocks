import Collatz.Community.Ledger.OneFamilyReduction

/-!
# The one-family gate and the project's two open steps

Part m-240781fb2cf5. `OneFamilyReduction.collatz_iff_profile214` (landed) is already stated with the
ledger's `ReachesOne n := ∃ i, collatzStep^[i] n = 1`, the official step, so no translation from a
local shortcut predicate is needed (`PrincipiaOneFamilyFinal`, named in the part, is not on the
ledger; `BasinDensityBridge.reachesOne_iff_shortcut` already relates the two forms). This file
carries the reduction to `NoNontrivialCycle ∧ NoDivergentOrbit` through `Collatz/Reduction.lean`.

* `open_steps_of_gate`: the gate `ReachesOne c ↔ ReachesOne (9c - 1)` at every `c ≡ 10 (mod 144)`
  gives both open steps.
* `open_steps_iff_gate`: the converse holds too, so the gate on `c ≡ 10 (mod 144)` is exactly the
  pair of open steps.

Formalization of a known reduction: it proves no open step, and the gate stays a hypothesis.
-/

namespace CollatzConjecture.OneFamilyBridge

/-- The gate at every `c ≡ 10 (mod 144)` gives both open steps. -/
theorem open_steps_of_gate
    (h : ∀ c, c % 144 = 10 → (ReachesOne c ↔ ReachesOne (9 * c - 1))) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_of_collatz fun n hn =>
    OneFamilyReduction.collatz_of_profile214 (fun k => h (10 + 144 * k) (by omega)) n hn

/-- The gate on `c ≡ 10 (mod 144)` is equivalent to the two open steps. -/
theorem open_steps_iff_gate :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ c, c % 144 = 10 → (ReachesOne c ↔ ReachesOne (9 * c - 1)) := by
  constructor
  · rintro ⟨hc, hd⟩ c hc10
    have all : ∀ n, 0 < n → ReachesOne n := fun n hn => collatz_of_open_steps hc hd n hn
    exact ⟨fun _ => all _ (by omega), fun _ => all _ (by omega)⟩
  · exact open_steps_of_gate

#print axioms open_steps_of_gate
#print axioms open_steps_iff_gate

end CollatzConjecture.OneFamilyBridge
