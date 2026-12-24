import Collatz.Community.Ledger.LinkReachComplete

/-!
# The wall of the index rank: the least index whose arms never meet is not linked

`Meets x y`: the shortcut orbits of `x` and `y` meet (some clocks). `MeetV v := Meets (4v-1)
(8v-1)`: the two arms of the link at `v` meet.

`LinkReachComplete` showed that `Linked` is the largest family removable by an argument "link
at `v` from the link at smaller indices, uniformly in the shortcut-invariant label". Here is
what that family is, relative to the indices below:

* `meets_trans`: orbit meeting is transitive (so it is an equivalence relation).
* `reach_meets`: if the arms meet at every `0 < g < v`, then every point of `Reach v` meets
  `4v-1` (a call `4g-1 ⇒ 8g-1` is then an orbit move).
* `linked_iff_meetV_of_below`: under that hypothesis, `Linked v ↔ MeetV v`.
* `least_unmet_not_linked`, `strongHelper_misses_least`: the least `v` with `¬ MeetV v` is not
  linked, so **no strong-helper family contains it**.
* `all_linked_iff_all_meet`, `collatz_iff_meetV`: every `v` linked ⇔ every `v` has meeting arms
  ⇔ Collatz. `exists_least_unmet`: a failure has a least index.

Wall, once: helper transfers ranked by the index `v` (certificate classes, crests, relays,
meeting families) can remove infinite families whose meeting is not known, but they cannot
remove the first index at which the arms fail to meet. Any complete argument on this line must
prove a meeting at that index directly, or use a rank under which that index is not minimal.
-/

namespace CollatzConjecture.LinkReachWall

open ForwardLinkOnEG (G EG)
open LinkAllHelpersResidual
open LinkReachGame
open LinkReachComplete
open OneFamilyPaperSourceAdapter

/-- The shortcut orbits of `x` and `y` meet. -/
def Meets (x y : ℕ) : Prop := ∃ s t, shortcutStep^[s] x = shortcutStep^[t] y

theorem meets_refl (x : ℕ) : Meets x x := ⟨0, 0, rfl⟩

theorem meets_symm {x y : ℕ} : Meets x y → Meets y x :=
  fun ⟨s, t, h⟩ => ⟨t, s, h.symm⟩

theorem meets_trans {x y z : ℕ} : Meets x y → Meets y z → Meets x z := by
  rintro ⟨s, t, h1⟩ ⟨a, b, h2⟩
  refine ⟨a + s, t + b, ?_⟩
  have e1 : shortcutStep^[a + s] x = shortcutStep^[a + t] y := by
    rw [Function.iterate_add_apply shortcutStep a s x, h1,
      ← Function.iterate_add_apply shortcutStep a t y]
  have e2 : shortcutStep^[t + a] y = shortcutStep^[t + b] z := by
    rw [Function.iterate_add_apply shortcutStep t a y, h2,
      ← Function.iterate_add_apply shortcutStep t b z]
  have e3 : shortcutStep^[a + t] y = shortcutStep^[t + a] y := by
    rw [Nat.add_comm a t]
  exact e1.trans (e3.trans e2)

/-- The two arms of the link at `v` meet. -/
def MeetV (v : ℕ) : Prop := Meets (4 * v - 1) (8 * v - 1)

theorem linked_of_meetV {v : ℕ} (h : MeetV v) : Linked v := by
  obtain ⟨s, t, h⟩ := h
  exact linked_of_meet h

/-- If the arms meet at every smaller index, every reachable point meets `4v-1`. -/
theorem reach_meets {v : ℕ} (below : ∀ g, 0 < g → g < v → MeetV g) {x : ℕ}
    (h : Reach v x) : Meets (4 * v - 1) x := by
  induction h with
  | base => exact meets_refl _
  | orbit _ hm ih => exact meets_trans ih ⟨_, _, hm⟩
  | call hg hlt _ ih => exact meets_trans ih (below _ hg hlt)

theorem linked_iff_meetV_of_below {v : ℕ} (below : ∀ g, 0 < g → g < v → MeetV g) :
    Linked v ↔ MeetV v :=
  ⟨fun h => reach_meets below h, linked_of_meetV⟩

/-- **The wall.** The least index whose arms do not meet is not linked. -/
theorem least_unmet_not_linked {v : ℕ} (hv : ¬ MeetV v)
    (below : ∀ g, 0 < g → g < v → MeetV g) : ¬ Linked v :=
  fun h => hv ((linked_iff_meetV_of_below below).mp h)

/-- No strong-helper family contains the least index whose arms do not meet. -/
theorem strongHelper_misses_least {X : ℕ → Prop} (hX : StrongHelper X) {v : ℕ}
    (hv : ¬ MeetV v) (below : ∀ g, 0 < g → g < v → MeetV g) : ¬ X v :=
  off_of_not_linked hX (least_unmet_not_linked hv below)

theorem exists_least_unmet (h : ∃ v, 0 < v ∧ ¬ MeetV v) :
    ∃ v, 0 < v ∧ ¬ MeetV v ∧ ∀ g, 0 < g → g < v → MeetV g := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun g hg hlt => ?_⟩
  by_contra hn
  exact Nat.find_min h hlt ⟨hg, hn⟩

/-- Every index linked ⇔ every index has meeting arms. -/
theorem all_linked_iff_all_meet :
    (∀ v, 0 < v → Linked v) ↔ ∀ v, 0 < v → MeetV v := by
  constructor
  · intro h v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro hv
      exact (linked_iff_meetV_of_below (fun g hg hlt => ih g hlt hg)).mp (h v hv)
  · intro h v hv
    exact linked_of_meetV (h v hv)

/-- **Collatz ⇔ the two arms meet at every positive index.** -/
theorem collatz_iff_meetV :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ v, 0 < v → MeetV v :=
  collatz_iff_linked.trans all_linked_iff_all_meet

/-- If Collatz fails, some index is outside every strong-helper family, and it can be taken
to be the least index whose arms do not meet. -/
theorem failure_outside_all_helpers (h : ¬ ∀ n, 0 < n → ReachesOne n) :
    ∃ v, 0 < v ∧ ¬ MeetV v ∧ (∀ g, 0 < g → g < v → MeetV g) ∧
      ∀ X : ℕ → Prop, StrongHelper X → ¬ X v := by
  have h' : ∃ v, 0 < v ∧ ¬ MeetV v := by
    by_contra hc
    refine h (collatz_iff_meetV.mpr (fun v hv => ?_))
    by_contra hm
    exact hc ⟨v, hv, hm⟩
  obtain ⟨v, hv, hn, below⟩ := exists_least_unmet h'
  exact ⟨v, hv, hn, below, fun X hX => strongHelper_misses_least hX hn below⟩

#print axioms least_unmet_not_linked
#print axioms collatz_iff_meetV
#print axioms failure_outside_all_helpers

end CollatzConjecture.LinkReachWall
