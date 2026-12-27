import Collatz.Reduction
import Collatz.Community.Ledger.OneFamilyEquivalentForms
import Collatz.Community.Ledger.SizeLeverForm

/-! # The two official open steps against the one-family forms

`Collatz.Reduction` proves that the official statement is equivalent to the pair
`NoNontrivialCycle ∧ NoDivergentOrbit`. This file states the one-family line against that pair, with
no hypothesis:

* `official_iff_conj`: the official statement `∀ n > 0, ∃ m, collatzStep^[m] n = 1` is the
  statement `∀ n, 0 < n → ReachesOne n` used by the one-family line;
* `open_steps_iff_conj`: `NoNontrivialCycle ∧ NoDivergentOrbit ↔ ∀ n, 0 < n → ReachesOne n`;
* `open_steps_iff_sparse_meets`: the pair of open steps holds iff every sparse parent `B` meets
  `9B - 1`;
* `open_steps_iff_append_meets`: … iff every sparse parent `B` meets `4B - 1`;
* `open_steps_iff_stepOnS`: … iff Step on `S` at the one-family rank;
* `open_steps_iff_size_lever`: … iff the size-lever statement on `S`;
* `open_steps_of_sparse_meets`: the direction the chain needs, as two separate conclusions.

So the single statement "every sparse parent `B` meets `9B - 1`" is exactly what is left of both
open steps on this line. It is not proved here. -/

namespace CollatzConjecture.OpenStepsSparseBridge

open OriginalWalletGraph

theorem official_iff_conj :
    (∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1) ↔ ∀ n, 0 < n → ReachesOne n :=
  ⟨fun h n pn => h n pn, fun h n pn => h n pn⟩

theorem open_steps_iff_conj :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ n, 0 < n → ReachesOne n :=
  ⟨fun h => official_iff_conj.mp (fun n hn => collatz_of_open_steps h.1 h.2 n hn),
    fun h => open_steps_of_collatz (official_iff_conj.mpr h)⟩

theorem open_steps_iff_sparse_meets :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → Meet B (9*B-1) :=
  open_steps_iff_conj.trans OneFamilyEquivalentForms.forms.2.2.2.2.1

theorem open_steps_iff_append_meets :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → Meet B (4*B-1) :=
  open_steps_iff_conj.trans OneFamilyAppendForm.collatz_iff_append_meets

theorem open_steps_iff_stepOnS :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ OneFamilyChainEndToEnd.StepOnS :=
  open_steps_iff_conj.trans OneFamilyPaperSourceRule.collatz_iff_stepOnS

theorem open_steps_iff_size_lever :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B →
        (B < 196609 → ReachesOne B ∧ ReachesOne (9*B-1)) ∧
        (196609 ≤ B → SizeLeverForm.Enters B B ∧ SizeLeverForm.Enters B (9*B-1)) :=
  open_steps_iff_conj.trans SizeLeverForm.collatz_iff_size_lever

theorem open_steps_of_sparse_meets
    (h : ∀ B, 0 < B → TriplingMersenneSupport.S B → Meet B (9*B-1)) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_iff_sparse_meets.mpr h

#print axioms open_steps_iff_conj
#print axioms open_steps_iff_sparse_meets
#print axioms open_steps_iff_size_lever

end CollatzConjecture.OpenStepsSparseBridge
