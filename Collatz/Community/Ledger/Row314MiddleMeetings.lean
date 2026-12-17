import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.TriplingRankWall

/-!
# The remaining row-314 obligation as unconditional orbit meetings

`Row314MiddleFootprints.Remaining L P` asks, on the explicit set of callers `82+288h`
(`Explicit h`, not `Paid` at `weight L`), for the callback
`TriplingAgreementBelowWith (weight L) P (parent h) → (P (parent h) ↔ P (9 * parent h - 1))`.

* `remaining_of_meets`: for every shortcut-invariant `P`, the callbacks follow from the
  hypothesis-free statement that the shortcut orbits of `parent h` and `9 * parent h - 1` meet
  on that set. No rank inequality is used.
* `collatz_iff_explicit_meets`, `open_steps_iff_explicit_meets`: with
  `Row314MiddleFootprints.collatz_iff_remaining`, Collatz (and the two open steps) are
  **equivalent** to those meetings on the explicit unpaid set.

So on this rank the induction hypothesis in the two callbacks is a tool, not part of the
obligation: what has to be proved is exactly `Meets (parent h) (9 * parent h - 1)` for
`Explicit h`, `¬ Paid (weight L) h`. A direct meeting with input-dependent clocks on a whole
family discharges that family here without any fee check; a gated transfer discharges it
through the callback form as before. (By `MergedParity`, on this set the two arms must meet at
clocks of opposite parity, since `Merged` is part of `Paid`.)
-/

namespace CollatzConjecture.Row314MiddleMeetings

open LinkReachWall (Meets)
open Row314TariffBottom (parent)
open Row314CommonRank (Paid)
open Row314MiddleFootprints

theorem remaining_of_meets {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (m : ∀ h, Explicit h → ¬ Paid (weight L) h → Meets (parent h) (9 * parent h - 1)) :
    Remaining L P := by
  intro h tight sp six paid extra _
  exact TriplingRankWall.meets_label inv (m h ⟨tight, sp, six, extra⟩ paid)

/-- **Collatz ⇔ the arms meet on the explicit unpaid row-314 callers.** -/
theorem collatz_iff_explicit_meets {L : ℕ} (big : 2 ^ 77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
      ∀ h, Explicit h → ¬ Paid (weight L) h → Meets (parent h) (9 * parent h - 1) := by
  constructor
  · intro all h _ _
    exact TriplingRankWall.meets_of_collatz all _ (by unfold parent; omega)
  · intro m
    exact (collatz_iff_remaining big).mpr
      (remaining_of_meets OneFamilyChainEndToEnd.reachesOne_shortcut_invariant m)

theorem open_steps_iff_explicit_meets {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, Explicit h → ¬ Paid (weight L) h → Meets (parent h) (9 * parent h - 1) :=
  (open_steps_iff_remaining big).trans
    ((collatz_iff_remaining big).symm.trans (collatz_iff_explicit_meets big))

/-- One family at a time: a meeting on a set `S` of callers removes `S` from the obligation. -/
theorem remaining_of_meets_on {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (S : ℕ → Prop) (m : ∀ h, S h → Meets (parent h) (9 * parent h - 1))
    (rest : ∀ h, Explicit h → ¬ Paid (weight L) h → ¬ S h →
      TriplingAgreementBelowWith (weight L) P (parent h) →
        (P (parent h) ↔ P (9 * parent h - 1))) :
    Remaining L P := by
  intro h tight sp six paid extra below
  by_cases hs : S h
  · exact TriplingRankWall.meets_label inv (m h hs)
  · exact rest h ⟨tight, sp, six, extra⟩ paid hs below

#print axioms collatz_iff_explicit_meets
#print axioms open_steps_iff_explicit_meets

end CollatzConjecture.Row314MiddleMeetings
