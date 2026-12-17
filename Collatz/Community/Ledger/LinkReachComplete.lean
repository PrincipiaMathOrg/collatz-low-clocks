import Collatz.Community.Ledger.LinkReachGame

/-!
# Completeness of the reachability game: `Linked` is the largest strong-helper family

`LinkReachGame` showed that a path from `4v-1` to `8v-1` (orbit meetings and calls `4g-1 ⇒ 8g-1`
with `g < v`) proves the link `G P v` from the link below `v`, for every shortcut-invariant `P`.
Here the converse: if the link at `v` follows from the link below `v` for **every**
shortcut-invariant `P`, then such a path exists. The label `P := Reach v` is itself
shortcut-invariant and satisfies the link below `v` (that is the `call` move), so the hypothesis
applied to it returns the path.

* `linked_iff_semantic`: `Linked v ↔ ∀ P invariant, (∀ g, 0 < g → g < v → G P g) → G P v`.
* `strongHelper_sub_linked`: every `StrongHelper` family is contained in `Linked`;
  `linked_iff_exists_strongHelper`: `Linked` is the union of all of them.
* `allHelpers_linked`, `meetSixtyFour_linked`, `meetMore_linked`: the landed families are inside.
* `core_of_not_linked`: `EG \ Linked ⊆ EGCoreMore` (and inside every residual obtained from a
  strong-helper family: `off_of_not_linked`).
* `collatz_iff_link_off_linked`: Collatz ⇔ the link for `ReachesOne` on `EG \ Linked`.

Consequence for the search: no argument of the form "the link at `v` from the link at smaller
indices, uniformly in the label" can remove a member of `EG \ Linked`. A member of `EG` that is
not linked needs an argument that uses more than shortcut-invariance of the label (for instance
a property of `ReachesOne` itself), or a rank other than the index `v`.
-/

namespace CollatzConjecture.LinkReachComplete

open ForwardLinkOnEG (G EG)
open LinkAllHelpersResidual
open LinkReachGame

theorem reach_invariant (v : ℕ) (n : ℕ) : Reach v n ↔ Reach v (shortcutStep n) :=
  ⟨reach_step, reach_of_step⟩

/-- The label `Reach v` satisfies the link at every `0 < g < v`. -/
theorem reach_link_below (v : ℕ) : ∀ g, 0 < g → g < v → G (Reach v) g :=
  fun _ hg hlt h => Reach.call hg hlt h

/-- **Completeness.** A path exists exactly when the link at `v` follows from the link below
`v` for every shortcut-invariant label. -/
theorem linked_iff_semantic (v : ℕ) :
    Linked v ↔ ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ g, 0 < g → g < v → G P g) → G P v := by
  constructor
  · intro h P inv ih
    exact reach_sound inv ih h
  · intro h
    exact h (Reach v) (reach_invariant v) (reach_link_below v) Reach.base

/-- Every strong-helper family lies inside `Linked`. -/
theorem strongHelper_sub_linked {X : ℕ → Prop} (hX : StrongHelper X) {w : ℕ} (h : X w) :
    Linked w :=
  hX (Reach w) (reach_invariant w) w h (reach_link_below w) Reach.base

/-- `Linked` is the union of all strong-helper families. -/
theorem linked_iff_exists_strongHelper (w : ℕ) :
    Linked w ↔ ∃ X : ℕ → Prop, StrongHelper X ∧ X w :=
  ⟨fun h => ⟨Linked, linked_strong, h⟩, fun ⟨_, hX, h⟩ => strongHelper_sub_linked hX h⟩

theorem allHelpers_linked {w : ℕ} (h : AllHelpers w) : Linked w :=
  strongHelper_sub_linked strongHelper_all h

theorem meetSixtyFour_linked {w : ℕ} (h : LinkOddSixtyFour.MeetSixtyFour w) : Linked w :=
  strongHelper_sub_linked LinkOddSixtyFour.meetSixtyFour_strong h

theorem meetMore_linked {w : ℕ} (h : LinkEvenHelpers.MeetMore w) : Linked w :=
  strongHelper_sub_linked LinkEvenHelpers.meetMore_strong h

/-- A member of `EG` that is not linked survives every strong-helper family. -/
theorem off_of_not_linked {X : ℕ → Prop} (hX : StrongHelper X) {w : ℕ} (hn : ¬ Linked w) :
    ¬ X w :=
  fun h => hn (strongHelper_sub_linked hX h)

/-- `EG \ Linked` lies inside the current residual set. -/
theorem core_of_not_linked {w : ℕ} (h : EG w) (hn : ¬ Linked w) :
    LinkEvenHelpers.EGCoreMore w :=
  ⟨⟨⟨h, fun x => hn (allHelpers_linked x)⟩, fun x => hn (meetSixtyFour_linked x)⟩,
    fun x => hn (meetMore_linked x)⟩

/-- **Collatz ⇔ the link for `ReachesOne` on `EG \ Linked`**, the smallest residual any
strong-helper family can leave. -/
theorem collatz_iff_link_off_linked :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EG w → ¬ Linked w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) :=
  collatz_iff_link_off linked_strong

/-- The same at an arbitrary label: the link on `EG \ Linked` gives the link everywhere. -/
theorem links_off_linked {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (rule : ∀ w, EG w → ¬ Linked w → G P w) : ∀ v, 0 < v → G P v :=
  links_off inv linked_strong rule

#print axioms linked_iff_semantic
#print axioms strongHelper_sub_linked
#print axioms collatz_iff_link_off_linked

end CollatzConjecture.LinkReachComplete
