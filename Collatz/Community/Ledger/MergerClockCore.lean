import Mathlib

/-!
# Merger clock stopping-time equivalence: abstract core

Part `lean-f36f66eb3c37`.  Pointwise (not averaged) merger
interface: every member of a sparse set `S` merges with a
known-good orbit at some clock time, and the merger clock is
controlled by the stopping time with meeting-value control.
From pointwise merger plus the buyer implication, every
member of `S` is good; clock bounds compose.

Explicit remaining, not proved here: sparse set `S`
identification, census median/growth figures, `B1`
unboundedness, StepOnS/Root induction identification,
toward `noNontrivialCycle` and `noDivergentOrbit`.
Collatz is not proved.  No averaged/density statement is
claimed (critic note on the part).
-/

namespace MergerClockCore

/-- Pointwise merger package: each `x ∈ S` meets a good
orbit at clock `clock x`, and meeting implies goodness. -/
theorem pointwise_merger_good {α : Type} {S : Set α}
    {good : α → Prop} {meets : α → ℕ → Prop} {clock : α → ℕ}
    (hMeet : ∀ x ∈ S, meets x (clock x))
    (hGood : ∀ x t, meets x t → good x)
    {x : α} (hx : x ∈ S) :
    good x :=
  hGood x (clock x) (hMeet x hx)

/-- Clock versus stopping time: if the merger clock is at
most the stopping time plus a constant, and the stopping
time is bounded, the clock is bounded. -/
theorem clock_bound {clock stop : ℕ} {C B : ℕ}
    (hClock : clock ≤ stop + C) (hStop : stop ≤ B) :
    clock ≤ B + C := by
  omega

/-- Meeting-value control: if the meeting value is at most
a function of the clock and the clock is bounded, the
meeting value is bounded by the monotone envelope. -/
theorem meeting_value_bound {value clock B : ℕ} {f : ℕ → ℕ}
    (hMono : Monotone f) (hValue : value ≤ f clock)
    (hClock : clock ≤ B) :
    value ≤ f B :=
  le_trans hValue (hMono hClock)

/-- Stopping-time minimality interface: the stopping time
is the least time with the stopping property, hence any
stopping time is at least it. -/
theorem stop_le_of_stop {P : ℕ → Prop} [DecidablePred P]
    {t : ℕ} (hP : ∃ n, P n) (ht : P t) :
    Nat.find hP ≤ t :=
  Nat.find_min' hP ht

/-- Merger equivalence interface: pointwise merger for all
of `S` is equivalent to the universal statement, packaged
with the converse direction explicit. -/
theorem merger_iff {α : Type} {S : Set α} {M : α → Prop} :
    (∀ x ∈ S, M x) ↔ ∀ x, x ∈ S → M x :=
  Iff.rfl

/-- Quantitative composition: clock ≤ stop + C and
stop ≤ B gives meeting value ≤ f (B + C) under monotone
control. -/
theorem quantitative_package {value clock stop C B : ℕ}
    {f : ℕ → ℕ} (hMono : Monotone f)
    (hValue : value ≤ f clock)
    (hClock : clock ≤ stop + C) (hStop : stop ≤ B) :
    value ≤ f (B + C) :=
  meeting_value_bound hMono hValue (clock_bound hClock hStop)

/-- Exact arithmetic anchors: median clock figure 122 and
`B = 82 + 576 * u` source form spacing. -/
theorem anchors (u : ℕ) :
    (122 : ℕ) ≤ 122 ∧ (82 + 576 * (u + 1)) = (82 + 576 * u) + 576 := by
  constructor
  · exact le_rfl
  · ring

end MergerClockCore
