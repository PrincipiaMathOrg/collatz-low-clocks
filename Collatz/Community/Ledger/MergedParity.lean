import Collatz.Community.Ledger.TriplingRankWall

/-!
# An equal-clock merger is a parity statement

`OriginalPaidRayResidual.Merged B` (the first clause of `Row314CommonRank.Paid`) asks for one
common clock `u` with `T^u B = T^u (9B-1)`, `T` the shortcut map. Pointwise this is decided by
the parity of the two arrival times at `1`:

* `cycle_one`: `T^k 1 = 1` for even `k` and `2` for odd `k`.
* `equalClock_iff_even`: if `T^s x = 1` and `T^t y = 1`, then
  `(∃ u, T^u x = T^u y) ↔ s + t` is even.
* `merged_iff_even`: the same for `Merged B` (`x = B`, `y = 9B-1`).
* `merged_iff_of_reaches`: for `B` with both arms reaching `1` there are arrival times
  `s, t` with `Merged B ↔ (s+t) % 2 = 0`.
* `meets_not_merged_iff`: with both arms reaching `1` the unequal-clock meeting
  `Meets B (9B-1)` always holds, so the callers left after the `Merged` cut are exactly the
  ones whose two arrival times have opposite parity.

Reading for the two row-314 callbacks: an unpaid caller is one where the arms `B` and `9B-1`
arrive with opposite parity; an orbit move never changes that, a gate `c ↔ 9c-1` changes it
exactly when `c` itself is not merged. So every word that closes an unpaid caller contains an
odd number of gates at non-merged sites, and gates at merged sites are orbit moves.
-/

namespace CollatzConjecture.MergedParity

open LinkReachWall (Meets)
open OneFamilyPaperSourceAdapter
open OriginalPaidRayResidual (Merged)

theorem step_one : shortcutStep 1 = 2 := by
  rw [ForwardLinkOnEGFourShadows.shortcutStep_eq_fast]; rfl

theorem step_two : shortcutStep 2 = 1 := by
  rw [ForwardLinkOnEGFourShadows.shortcutStep_eq_fast]; rfl

theorem cycle_one (k : ℕ) : shortcutStep^[k] 1 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : k % 2 = 0
    · have h' : ¬ (k + 1) % 2 = 0 := by omega
      rw [if_pos h, if_neg h', step_one]
    · have h' : (k + 1) % 2 = 0 := by omega
      rw [if_neg h, if_pos h', step_two]

/-- Two points that both reach `1` agree at a common clock iff their arrival times have the
same parity. -/
theorem equalClock_iff_even {x y s t : ℕ} (hs : shortcutStep^[s] x = 1)
    (ht : shortcutStep^[t] y = 1) :
    (∃ u, shortcutStep^[u] x = shortcutStep^[u] y) ↔ (s + t) % 2 = 0 := by
  constructor
  · rintro ⟨u, hu⟩
    have e1 : shortcutStep^[(t + u) + s] x = if (t + u) % 2 = 0 then 1 else 2 := by
      rw [Function.iterate_add_apply, hs, cycle_one]
    have e2 : shortcutStep^[(s + u) + t] y = if (s + u) % 2 = 0 then 1 else 2 := by
      rw [Function.iterate_add_apply, ht, cycle_one]
    have e3 : shortcutStep^[(s + t) + u] x = shortcutStep^[(s + t) + u] y := by
      have h := congrArg (shortcutStep^[s + t]) hu
      rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h
    rw [show (t + u) + s = (s + t) + u by omega] at e1
    rw [show (s + u) + t = (s + t) + u by omega] at e2
    have e := e1.symm.trans (e3.trans e2)
    by_cases a : (t + u) % 2 = 0 <;> by_cases b : (s + u) % 2 = 0
    · omega
    · rw [if_pos a, if_neg b] at e; omega
    · rw [if_neg a, if_pos b] at e; omega
    · omega
  · intro par
    refine ⟨s + t, ?_⟩
    have e1 : shortcutStep^[s + t] x = if t % 2 = 0 then 1 else 2 := by
      rw [show s + t = t + s by omega, Function.iterate_add_apply, hs, cycle_one]
    have e2 : shortcutStep^[s + t] y = if s % 2 = 0 then 1 else 2 := by
      rw [Function.iterate_add_apply, ht, cycle_one]
    rw [e1, e2]
    by_cases a : t % 2 = 0 <;> by_cases b : s % 2 = 0
    · rw [if_pos a, if_pos b]
    · omega
    · omega
    · rw [if_neg a, if_neg b]

theorem merged_iff_even {B s t : ℕ} (hs : shortcutStep^[s] B = 1)
    (ht : shortcutStep^[t] (9 * B - 1) = 1) : Merged B ↔ (s + t) % 2 = 0 :=
  equalClock_iff_even hs ht

theorem merged_iff_of_reaches {B : ℕ} (hx : ReachesOne B) (hy : ReachesOne (9 * B - 1)) :
    ∃ s t, shortcutStep^[s] B = 1 ∧ shortcutStep^[t] (9 * B - 1) = 1 ∧
      (Merged B ↔ (s + t) % 2 = 0) := by
  obtain ⟨s, hs⟩ := (reachesOne_iff_shortcut B).mp hx
  obtain ⟨t, ht⟩ := (reachesOne_iff_shortcut (9 * B - 1)).mp hy
  exact ⟨s, t, hs, ht, merged_iff_even hs ht⟩

/-- With both arms reaching `1`: the arms always meet at unequal clocks, and the caller is
unmerged exactly when the arrival times have opposite parity. -/
theorem meets_not_merged_iff {B s t : ℕ} (hs : shortcutStep^[s] B = 1)
    (ht : shortcutStep^[t] (9 * B - 1) = 1) :
    Meets B (9 * B - 1) ∧ (¬ Merged B ↔ (s + t) % 2 = 1) := by
  refine ⟨⟨s, t, hs.trans ht.symm⟩, ?_⟩
  rw [merged_iff_even hs ht]
  omega

/-- A meeting at clocks of equal parity is an equal-clock merger, for points reaching `1`. -/
theorem equalClock_of_meet_even {x y i j s : ℕ} (hs : shortcutStep^[s] x = 1)
    (m : shortcutStep^[i] x = shortcutStep^[j] y) (par : (i + j) % 2 = 0) :
    ∃ u, shortcutStep^[u] x = shortcutStep^[u] y := by
  have hy : shortcutStep^[s + j] y = if i % 2 = 0 then 1 else 2 := by
    rw [Function.iterate_add_apply, ← m, ← Function.iterate_add_apply,
      show s + i = i + s by omega, Function.iterate_add_apply, hs, cycle_one]
  by_cases a : i % 2 = 0
  · rw [if_pos a] at hy
    exact (equalClock_iff_even hs hy).mpr (by omega)
  · rw [if_neg a] at hy
    have hy' : shortcutStep^[(s + j) + 1] y = 1 := by
      rw [Function.iterate_succ_apply', hy, step_two]
    exact (equalClock_iff_even hs hy').mpr (by omega)

#print axioms equalClock_iff_even
#print axioms merged_iff_of_reaches
#print axioms equalClock_of_meet_even

end CollatzConjecture.MergedParity
