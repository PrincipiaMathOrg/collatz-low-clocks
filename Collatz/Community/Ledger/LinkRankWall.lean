import Collatz.Community.Ledger.LinkReachWall

/-!
# The wall holds for every well-founded rank

`LinkReachWall` used the rank "index `v`": helpers `g < v`. Here the helper relation is an
arbitrary `r : ℕ → ℕ → Prop` (`r g v`: the link at `v` may call the link at `g`), for instance
`r g v := ρ g < ρ v` for any rank `ρ` into a well-order, lexicographic ranks, weights.

* `ReachR r v x`: reachable from `4v-1` by orbit meetings and calls `4g-1 ⇒ 8g-1` with `r g v`;
  `LinkedR r v := ReachR r v (8v-1)`.
* `reachR_sound`, `linkedR_iff_semantic`: `LinkedR r v` ⇔ for every shortcut-invariant `P`,
  the link at all `g` with `r g v` gives the link at `v` (soundness and completeness).
* `linkedR_iff_meetV_of_below`: if the arms meet at every callable `g`, then
  `LinkedR r v ↔ MeetV v`.
* `rank_wall`: if `r` is well-founded and some index has arms that never meet, then some index
  `v` has `¬ MeetV v` and **no label-uniform transfer along `r` proves the link at `v`**.
* `all_meet_of_linkedR`: if `r` is well-founded and every index is `LinkedR r`, the arms meet
  at every index; `collatz_iff_exists_rank`: Collatz ⇔ such an `r` exists.

So a new rank cannot by itself move the wall: under any well-founded helper relation the
`r`-minimal index with non-meeting arms is unreachable by transfers that only use
shortcut-invariance of the label. What a rank can change is which infinite families are
removed before that index; closing the line needs, at the minimal index, a meeting proved from
arithmetic (or an argument that is not uniform in the label).
-/

namespace CollatzConjecture.LinkRankWall

open ForwardLinkOnEG (G)
open LinkReachWall

/-- Points reachable from `4v-1` by orbit meetings and calls allowed by `r`. -/
inductive ReachR (r : ℕ → ℕ → Prop) (v : ℕ) : ℕ → Prop
  | base : ReachR r v (4 * v - 1)
  | orbit {x y s t : ℕ} :
      ReachR r v x → shortcutStep^[s] x = shortcutStep^[t] y → ReachR r v y
  | call {g : ℕ} : r g v → ReachR r v (4 * g - 1) → ReachR r v (8 * g - 1)

def LinkedR (r : ℕ → ℕ → Prop) (v : ℕ) : Prop := ReachR r v (8 * v - 1)

variable {r : ℕ → ℕ → Prop}

theorem reachR_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {v : ℕ}
    (ih : ∀ g, r g v → G P g) {x : ℕ} (h : ReachR r v x) : P (4 * v - 1) → P x := by
  induction h with
  | base => exact id
  | orbit _ hm ih' => exact fun hp => LinkOddSixtyFour.meet_imp inv hm (ih' hp)
  | call hg _ ih' => exact fun hp => ih _ hg (ih' hp)

theorem reachR_invariant (v n : ℕ) : ReachR r v n ↔ ReachR r v (shortcutStep n) :=
  ⟨fun h => ReachR.orbit (s := 1) (t := 0) h rfl,
    fun h => ReachR.orbit (s := 0) (t := 1) h rfl⟩

/-- Soundness and completeness for the helper relation `r`. -/
theorem linkedR_iff_semantic (v : ℕ) :
    LinkedR r v ↔ ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ g, r g v → G P g) → G P v := by
  constructor
  · intro h P inv ih
    exact reachR_sound inv ih h
  · intro h
    exact h (ReachR r v) (reachR_invariant v) (fun _ hg hx => ReachR.call hg hx) ReachR.base

theorem linkedR_of_meetV {v : ℕ} (h : MeetV v) : LinkedR r v := by
  obtain ⟨s, t, h⟩ := h
  exact ReachR.orbit ReachR.base h

theorem reachR_meets {v : ℕ} (below : ∀ g, r g v → MeetV g) {x : ℕ}
    (h : ReachR r v x) : Meets (4 * v - 1) x := by
  induction h with
  | base => exact meets_refl _
  | orbit _ hm ih => exact meets_trans ih ⟨_, _, hm⟩
  | call hg _ ih => exact meets_trans ih (below _ hg)

theorem linkedR_iff_meetV_of_below {v : ℕ} (below : ∀ g, r g v → MeetV g) :
    LinkedR r v ↔ MeetV v :=
  ⟨fun h => reachR_meets below h, linkedR_of_meetV⟩

/-- **The wall for every well-founded rank.** -/
theorem rank_wall (hr : WellFounded r) (h : ∃ v, ¬ MeetV v) :
    ∃ v, ¬ MeetV v ∧ (∀ g, r g v → MeetV g) ∧ ¬ LinkedR r v ∧
      ¬ ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → (∀ g, r g v → G P g) → G P v := by
  obtain ⟨v, hv, hmin⟩ := hr.has_min {v | ¬ MeetV v} h
  have below : ∀ g, r g v → MeetV g := by
    intro g hg
    by_contra hn
    exact hmin g hn hg
  have hnot : ¬ LinkedR r v := fun hl => hv ((linkedR_iff_meetV_of_below below).mp hl)
  exact ⟨v, hv, below, hnot, fun hs => hnot ((linkedR_iff_semantic v).mpr hs)⟩

/-- If every index is linked along a well-founded `r`, the arms meet at every index. -/
theorem all_meet_of_linkedR (hr : WellFounded r) (h : ∀ v, LinkedR r v) : ∀ v, MeetV v := by
  intro v
  by_contra hv
  obtain ⟨w, _, _, hnot, _⟩ := rank_wall hr ⟨v, hv⟩
  exact hnot (h w)

/-- **Collatz ⇔ some well-founded helper relation links every index.** -/
theorem collatz_iff_exists_rank :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∃ r : ℕ → ℕ → Prop, WellFounded r ∧ ∀ v, LinkedR r v := by
  constructor
  · intro all
    refine ⟨fun g v => g < v, Nat.lt_wfRel.wf, fun v => ?_⟩
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · exact linkedR_of_meetV (meets_refl _)
    · exact linkedR_of_meetV (collatz_iff_meetV.mp all v hv)
  · rintro ⟨r, hr, h⟩
    exact collatz_iff_meetV.mpr (fun v _ => all_meet_of_linkedR hr h v)

#print axioms rank_wall
#print axioms collatz_iff_exists_rank

end CollatzConjecture.LinkRankWall
