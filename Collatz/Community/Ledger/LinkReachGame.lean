import Collatz.Community.Ledger.LinkEvenHelpers

/-!
# The link rule as one reachability game with free helpers and free clocks

`T = shortcutStep`, `G P v : P (4v-1) → P (8v-1)`. Every landed helper result for the link
(`LinkHelperClasses` certificates, parametric crests, the `4ℕ` transfers, the meeting families of
`LinkOddSixtyFour` / `LinkEvenHelpers`) proves `G P v` from `G P g` at smaller `g` by walking
from `4v-1` to `8v-1` with two kinds of moves. This file makes that walk the object.

`Reach v x` (inductive): the points reachable from `4v-1` by
* `orbit`: pass from `x` to any `y` whose orbit meets the orbit of `x` (any clocks `s, t`);
* `call`: pass from `4g-1` to `8g-1` for any `0 < g < v` (any helper, chosen at the point).

`Linked v := Reach v (8v-1)`.

* `reach_sound`: `Reach v x`, the link below `v` and `P (4v-1)` give `P x`.
* `linked_strong`: `Linked` is a `StrongHelper` family (no table, no fixed clock, no residue
  class; helpers and clocks may depend on `v`).
* `collatz_iff_linked`: **Collatz ⇔ every `v > 0` is `Linked`**, and
  `collatz_iff_linked_on_EG`: ⇔ every `v ∈ EG` is `Linked`.
* `linked_of_meet`, `linked_one_call`, `linked_two_calls`: the shapes used so far, as paths.
* `linked_of_meetSixtyFour_33`: the class `33 mod 64` of `LinkOddSixtyFour` as a path.
* `linked_161`: the path `643 → 483 ⇒ 967 → 1287` (one call at `g = 121`) for `v = 161 ∈ EG`.

So the open statement of the link line is exactly: for `v ∈ EG`, `8v-1` is reachable from `4v-1`
in the graph whose edges are orbit meetings and the calls `4g-1 ⇒ 8g-1`, `g < v`. A search for
certificates is a search for paths in this graph, scored by the set of `v` it links.
-/

namespace CollatzConjecture.LinkReachGame

open ForwardLinkOnEG (G EG)
open ForwardLinkOnEGFourShadows (fastStep shortcutStep_eq_fast iterate_shortcutStep_eq_fast
  no_offset_one_of_phase)
open LinkAllHelpersResidual
open LinkOddSixtyFour (st meet_imp)
open OneFamilyPaperSourceAdapter

/-- Points reachable from `4v-1` by orbit meetings and helper calls below `v`. -/
inductive Reach (v : ℕ) : ℕ → Prop
  | base : Reach v (4 * v - 1)
  | orbit {x y s t : ℕ} :
      Reach v x → shortcutStep^[s] x = shortcutStep^[t] y → Reach v y
  | call {g : ℕ} : 0 < g → g < v → Reach v (4 * g - 1) → Reach v (8 * g - 1)

/-- `8v-1` is reachable from `4v-1`. -/
def Linked (v : ℕ) : Prop := Reach v (8 * v - 1)

theorem reach_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {v : ℕ}
    (ih : ∀ g, 0 < g → g < v → G P g) {x : ℕ} (h : Reach v x) : P (4 * v - 1) → P x := by
  induction h with
  | base => exact id
  | orbit _ hm ih' => exact fun hp => meet_imp inv hm (ih' hp)
  | call hg hlt _ ih' => exact fun hp => ih _ hg hlt (ih' hp)

theorem linked_strong : StrongHelper Linked :=
  fun _ inv _ h ih => reach_sound inv ih h

theorem reach_step {v x : ℕ} (h : Reach v x) : Reach v (shortcutStep x) :=
  Reach.orbit (s := 1) (t := 0) h rfl

theorem reach_of_step {v x : ℕ} (h : Reach v (shortcutStep x)) : Reach v x :=
  Reach.orbit (s := 0) (t := 1) h rfl

theorem linked_of_meet {v s t : ℕ}
    (h : shortcutStep^[s] (4 * v - 1) = shortcutStep^[t] (8 * v - 1)) : Linked v :=
  Reach.orbit Reach.base h

/-- One helper: the lower arms meet, the upper arms meet. -/
theorem linked_one_call {v g a b c d : ℕ} (hg : 0 < g) (hlt : g < v)
    (lo : shortcutStep^[a] (4 * v - 1) = shortcutStep^[b] (4 * g - 1))
    (up : shortcutStep^[c] (8 * g - 1) = shortcutStep^[d] (8 * v - 1)) : Linked v :=
  Reach.orbit (Reach.call hg hlt (Reach.orbit Reach.base lo)) up

/-- Two helpers in a row. -/
theorem linked_two_calls {v g g' a b c d e f : ℕ} (hg : 0 < g) (hlt : g < v)
    (hg' : 0 < g') (hlt' : g' < v)
    (lo : shortcutStep^[a] (4 * v - 1) = shortcutStep^[b] (4 * g - 1))
    (mid : shortcutStep^[c] (8 * g - 1) = shortcutStep^[d] (4 * g' - 1))
    (up : shortcutStep^[e] (8 * g' - 1) = shortcutStep^[f] (8 * v - 1)) : Linked v :=
  Reach.orbit (Reach.call hg' hlt' (Reach.orbit (Reach.call hg hlt (Reach.orbit Reach.base lo)) mid))
    up

theorem linked_of_reachesOne {v : ℕ} (a : ReachesOne (4 * v - 1))
    (b : ReachesOne (8 * v - 1)) : Linked v := by
  obtain ⟨s, hs⟩ := (reachesOne_iff_shortcut (4 * v - 1)).mp a
  obtain ⟨t, ht⟩ := (reachesOne_iff_shortcut (8 * v - 1)).mp b
  exact linked_of_meet (hs.trans ht.symm)

/-- **Collatz ⇔ every positive index is linked.** -/
theorem collatz_iff_linked :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ v, 0 < v → Linked v := by
  constructor
  · intro all v hv
    exact linked_of_reachesOne (all _ (by omega)) (all _ (by omega))
  · intro h
    rw [collatz_iff_link_off linked_strong]
    intro w hw hnot
    exact absurd (h w hw.1) hnot

/-- **Collatz ⇔ every member of `EG` is linked.** -/
theorem collatz_iff_linked_on_EG :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ v, EG v → Linked v := by
  constructor
  · intro all v hv
    exact collatz_iff_linked.mp all v hv.1
  · intro h
    rw [collatz_iff_link_off linked_strong]
    intro w hw hnot
    exact absurd (h w hw) hnot

/-- A point of the game on an affine class: one shortcut step from a linear side condition. -/
theorem reach_st {v a b : ℕ} (h : Reach v a)
    (hab : (a % 2 = 0 ∧ a = 2 * b) ∨ (a % 2 = 1 ∧ 3 * a + 1 = 2 * b)) : Reach v b := by
  have hs : shortcutStep a = b := by
    rw [shortcutStep_eq_fast]
    unfold fastStep
    split_ifs <;> omega
  rw [← hs]
  exact reach_step h

theorem reach_st_back {v a b : ℕ} (h : Reach v b)
    (hab : (a % 2 = 0 ∧ a = 2 * b) ∨ (a % 2 = 1 ∧ 3 * a + 1 = 2 * b)) : Reach v a := by
  have hs : shortcutStep a = b := by
    rw [shortcutStep_eq_fast]
    unfold fastStep
    split_ifs <;> omega
  rw [← hs] at h
  exact reach_of_step h

/-- The class `33 mod 64` of `LinkOddSixtyFour` as a path: helper `25 + 48 j`, then the meeting
of `380 + 729 j` and `377 + 729 j`. -/
theorem linked_of_meetSixtyFour_33 {j s t : ℕ} (hj : 0 < j)
    (hm : shortcutStep^[s] (380 + 729 * j) = shortcutStep^[t] (377 + 729 * j)) :
    Linked (33 + 64 * j) := by
  have l1 : Reach (33 + 64 * j) (197 + 384 * j) := by
    have h0 : Reach (33 + 64 * j) (4 * (33 + 64 * j) - 1) := Reach.base
    exact reach_st h0 (by omega)
  have l2 := reach_st l1 (b := 296 + 576 * j) (by omega)
  have l3 := reach_st l2 (b := 148 + 288 * j) (by omega)
  have l4 := reach_st l3 (b := 74 + 144 * j) (by omega)
  have l5 := reach_st l4 (b := 37 + 72 * j) (by omega)
  have l6 := reach_st l5 (b := 56 + 108 * j) (by omega)
  have g3 := reach_st_back l6 (a := 112 + 216 * j) (by omega)
  have g2 := reach_st_back g3 (a := 224 + 432 * j) (by omega)
  have g1 := reach_st_back g2 (a := 149 + 288 * j) (by omega)
  have g0 := reach_st_back g1 (a := 4 * (25 + 48 * j) - 1) (by omega)
  have c0 : Reach (33 + 64 * j) (8 * (25 + 48 * j) - 1) :=
    Reach.call (by omega) (by omega) g0
  have u1 := reach_st c0 (b := 299 + 576 * j) (by omega)
  have u2 := reach_st u1 (b := 449 + 864 * j) (by omega)
  have u3 := reach_st u2 (b := 674 + 1296 * j) (by omega)
  have u4 := reach_st u3 (b := 337 + 648 * j) (by omega)
  have u5 := reach_st u4 (b := 506 + 972 * j) (by omega)
  have u6 := reach_st u5 (b := 253 + 486 * j) (by omega)
  have u7 := reach_st u6 (b := 380 + 729 * j) (by omega)
  have m0 : Reach (33 + 64 * j) (377 + 729 * j) := Reach.orbit u7 hm
  have v8 := reach_st_back m0 (a := 251 + 486 * j) (by omega)
  have v7 := reach_st_back v8 (a := 167 + 324 * j) (by omega)
  have v6 := reach_st_back v7 (a := 334 + 648 * j) (by omega)
  have v5 := reach_st_back v6 (a := 668 + 1296 * j) (by omega)
  have v4 := reach_st_back v5 (a := 445 + 864 * j) (by omega)
  have v3 := reach_st_back v4 (a := 890 + 1728 * j) (by omega)
  have v2 := reach_st_back v3 (a := 593 + 1152 * j) (by omega)
  have v1 := reach_st_back v2 (a := 395 + 768 * j) (by omega)
  exact reach_st_back v1 (a := 8 * (33 + 64 * j) - 1) (by omega)

/-- `161 = 33 + 64 · 2` is linked through one call at `g = 121`
(`T^18 1838 = 47 = T^18 1835`). -/
theorem linked_161 : Linked 161 := by
  refine linked_of_meetSixtyFour_33 (j := 2) (s := 18) (t := 18) (by decide) ?_
  rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
  rfl

#print axioms collatz_iff_linked
#print axioms collatz_iff_linked_on_EG
#print axioms linked_of_meetSixtyFour_33

end CollatzConjecture.LinkReachGame
