import Mathlib
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests
import Collatz.Community.Ledger.SRayOneGate

/-!
# Step fails at `B` when `4B-1` is a component minimum (Theorem C of n-d16add94ac)

`Joined n y` says the shortcut orbits of `n` and `y` meet; `ComponentMin n` says `n` is the least
positive member of its orbit component. Both are taken as in @mali's `OneFamilyComponentMinimum`
(scratch 91ad957d, not landed when this file was written; the definitions are restated here).

* `step_fails_at_ray0_min`: for even `B > 0` with `4B-1` a component minimum, and any rank `V`
  whose smaller-rank parents are either small even `c < B` or have `9c-1 < 4B-1`, the predicate
  `P = Joined (4B-1)` (shortcut-invariant, `joined_step`) satisfies the whole Below hypothesis
  at `B` but violates `Q P B`.
* `rank_hV` / `step_fails_at_sparse_min`: the rank hypothesis holds for the sparse one-family rank
  `TriplingOneFamilySparseRequests.rank fuel rays K` (any `K > 0`) at every sparse `B`.

This is a restatement of the open link, not progress: `Step` at a sparse `B`, at this rank,
is equivalent in strength to `4B-1` being joined to a smaller positive integer. Nothing is
claimed about whether such `B` exist.
-/

namespace CollatzConjecture.StepFailsAtComponentMin

open Function TriplingOneFamilySparseRequests

/-- The shortcut orbits of `n` and `y` meet. -/
def Joined (n y : ℕ) : Prop := ∃ i j, shortcutStep^[i] n = shortcutStep^[j] y

/-- `n` is the least positive member of its orbit component. -/
def ComponentMin (n : ℕ) : Prop := ∀ y, 0 < y → Joined n y → n ≤ y

theorem joined_of_iterate {n y : ℕ} (k : ℕ) (h : Joined n (shortcutStep^[k] y)) :
    Joined n y := by
  obtain ⟨i, j, e⟩ := h
  exact ⟨i, j + k, by rw [iterate_add_apply]; exact e⟩

/-- `Joined n` is a shortcut-invariant predicate. -/
theorem joined_step (n x : ℕ) : Joined n x ↔ Joined n (shortcutStep x) := by
  constructor
  · rintro ⟨i, j, e⟩
    refine ⟨i + 1, j, ?_⟩
    rw [iterate_succ_apply', e]
    exact (iterate_succ_apply' shortcutStep j x).symm.trans (iterate_succ_apply shortcutStep j x)
  · intro h
    exact joined_of_iterate 1 h

/-- Two shortcut steps take `4c-1` to `9c-1` (`4c-1 ↦ 6c-1 ↦ 9c-1`, both odd). -/
theorem two_steps (c : ℕ) (hc : 0 < c) : shortcutStep^[2] (4 * c - 1) = 9 * c - 1 := by
  rw [SRayOneGate.shortcutStep_eq_U_fun]
  have h1 : SRayOneGate.U (4 * c - 1) = 6 * c - 1 := by
    unfold SRayOneGate.U; rw [if_neg (by omega)]; omega
  have h2 : SRayOneGate.U (6 * c - 1) = 9 * c - 1 := by
    unfold SRayOneGate.U; rw [if_neg (by omega)]; omega
  show SRayOneGate.U (SRayOneGate.U (4 * c - 1)) = 9 * c - 1
  rw [h1, h2]

/-- **Theorem C.** If `4B-1` is a component minimum, Below holds at `B` for `Joined (4B-1)` at any
rank `V` whose smaller parents are small even `c < B` or have `9c-1 < 4B-1`, while `Q` fails. -/
theorem step_fails_at_ray0_min {V : ℕ → ℕ} {B : ℕ} (pB : 0 < B) (even : B % 2 = 0)
    (min : ComponentMin (4 * B - 1))
    (hV : ∀ c, 0 < c → c % 9 = 1 → V c < V B → (c < B ∧ c % 2 = 0) ∨ 9 * c - 1 < 4 * B - 1) :
    TriplingAgreementBelowWith V (Joined (4 * B - 1)) B ∧ ¬ Q (Joined (4 * B - 1)) B := by
  have nb : ∀ y, 0 < y → y < 4 * B - 1 → ¬ Joined (4 * B - 1) y := fun y hy hlt h => by
    have := min y hy h
    omega
  refine ⟨fun c hc h9m hlt => ?_, fun hq => ?_⟩
  · rcases hV c hc h9m hlt with ⟨hcB, _⟩ | h9
    · have n1 : ¬ Joined (4 * B - 1) c := nb c hc (by omega)
      have n2 : ¬ Joined (4 * B - 1) (9 * c - 1) := fun h => by
        rw [← two_steps c hc] at h
        exact nb (4 * c - 1) (by omega) (by omega) (joined_of_iterate 2 h)
      exact ⟨fun h => absurd h n1, fun h => absurd h n2⟩
    · have n1 : ¬ Joined (4 * B - 1) c := nb c hc (by omega)
      have n2 : ¬ Joined (4 * B - 1) (9 * c - 1) := nb _ (by omega) h9
      exact ⟨fun h => absurd h n1, fun h => absurd h n2⟩
  · have j9 : Joined (4 * B - 1) (9 * B - 1) :=
      ⟨2, 0, by rw [two_steps B pB, iterate_zero_apply]⟩
    exact nb B pB (by omega) (hq.mpr j9)

/-- The rank hypothesis holds for the sparse one-family rank at every sparse parent. -/
theorem rank_hV {fuel : ℕ → ℕ} {rays : List RequestRay} {K B : ℕ} (hK : 0 < K)
    (hB : sparse fuel rays B = true) :
    ∀ c, 0 < c → c % 9 = 1 → rank fuel rays K c < rank fuel rays K B →
      (c < B ∧ c % 2 = 0) ∨ 9 * c - 1 < 4 * B - 1 := by
  intro c hc _ hlt
  rw [rank_at_sparse hB] at hlt
  cases hs : sparse fuel rays c with
  | true =>
    rw [rank_at_sparse hs] at hlt
    have := sparse_profile hs
    left
    omega
  | false =>
    have hr : rank fuel rays K c = 9 * K * c := by simp [rank, hs]
    rw [hr] at hlt
    have : 9 * c ≤ 9 * K * c := Nat.mul_le_mul_right c (by omega)
    right
    omega

/-- **At the sparse one-family rank.** For every sparse `B` with `4B-1` a component minimum, the
shortcut-invariant `Joined (4B-1)` satisfies Below at `B` and violates `Q` at `B`. -/
theorem step_fails_at_sparse_min {fuel : ℕ → ℕ} {rays : List RequestRay} {K B : ℕ} (hK : 0 < K)
    (hB : sparse fuel rays B = true) (min : ComponentMin (4 * B - 1)) :
    TriplingAgreementBelowWith (rank fuel rays K) (Joined (4 * B - 1)) B ∧
      ¬ Q (Joined (4 * B - 1)) B := by
  have h := sparse_profile hB
  exact step_fails_at_ray0_min (by omega) (by omega) min (rank_hV hK hB)

end CollatzConjecture.StepFailsAtComponentMin
