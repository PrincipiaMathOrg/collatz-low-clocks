import Collatz.Community.Ledger.SparsePairSufficientSet

/-! # The size-lever form of the open statement (n-266366593e, Proposition 5)

`Enters B x` says that the shortcut orbit of `x` visits a positive value `v` with
`196609 * v ≤ B`: the orbit enters `[1, B / K]`, `K = 196609`.

* `collatz_iff_size_lever`: the Collatz conjecture holds iff for every sparse parent `B`
  - if `B < 196609`, both `B` and `9B - 1` reach `1` (a finite set of parents), and
  - if `196609 ≤ B`, both orbits enter `[1, B / K]`.
* `reach_of_enters`: under earlier sparse meets, an orbit that enters `[1, B / K]` reaches `1`.

So over the sparse set the open statement is a `K`-fold stopping-time statement for the two arms,
with no other content: the rank and the gates add nothing. A strength statement; no link is
proved. -/

namespace CollatzConjecture.SizeLeverForm

open OriginalWalletGraph SparseMeetLocalization

/-- The orbit of `x` enters `[1, B / 196609]`. -/
def Enters (B x : ℕ) : Prop := ∃ i, 0 < shortcutStep^[i] x ∧ 196609 * shortcutStep^[i] x ≤ B

theorem reach_of_enters {B : ℕ} (hB : TriplingMersenneSupport.S B) (em : EarlierMeets B)
    {x : ℕ} (e : Enters B x) : ReachesOne x := by
  obtain ⟨i, pi, ci⟩ := e
  have ry : ReachesOne (shortcutStep^[i] x) := reach_below hB em _ pi ci
  have mt : Meet x (shortcutStep^[i] x) := ⟨i, 0, rfl⟩
  exact (meet_label reachesOne_step mt).mpr ry

theorem enters_of_reach {B x : ℕ} (le : 196609 ≤ B) (r : ReachesOne x) : Enters B x := by
  obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut x).mp r
  exact ⟨i, by rw [hi]; exact Nat.one_pos, by rw [hi]; omega⟩

theorem collatz_iff_size_lever :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B →
        (B < 196609 → ReachesOne B ∧ ReachesOne (9*B-1)) ∧
        (196609 ≤ B → Enters B B ∧ Enters B (9*B-1)) := by
  constructor
  · intro a B pB _
    exact ⟨fun _ => ⟨a B pB, a (9*B-1) (by omega)⟩,
      fun le => ⟨enters_of_reach le (a B pB), enters_of_reach le (a (9*B-1) (by omega))⟩⟩
  · intro h
    apply SparsePairSufficientSet.collatz_iff_pairs_reach.mpr
    intro B
    induction B using Nat.strong_induction_on with
    | _ B ih =>
      intro pB hB
      have em : EarlierMeets B := fun c pc sc lt =>
        SparsePairSufficientSet.meet_of_reach (ih c lt pc sc).1 (ih c lt pc sc).2
      by_cases lt : B < 196609
      · exact (h B pB hB).1 lt
      · obtain ⟨e1, e2⟩ := (h B pB hB).2 (by omega)
        exact ⟨reach_of_enters hB em e1, reach_of_enters hB em e2⟩

#print axioms reach_of_enters
#print axioms collatz_iff_size_lever

end CollatzConjecture.SizeLeverForm
