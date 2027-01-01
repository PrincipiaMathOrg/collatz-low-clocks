import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.MonksProgressions

/-! # Counterexamples of either kind show up in every arithmetic progression

Two consequences of the coalescence form of Monks' theorem
(`MonksProgressions.exists_meet_in_progression`): the conjecture cannot fail on a thin set of
residues.

* `exists_iterate_eq_of_periodic`: every cycle of the shortcut map is entered from every
  arithmetic progression `A + B ℕ`.
* `exists_unbounded_in_progression`: if one positive orbit is unbounded, every arithmetic
  progression contains a start with an unbounded orbit.
-/

namespace CollatzConjecture.ProgressionOrbits

open CollatzConjecture

/-- Every cycle is entered from every arithmetic progression: if `T^k x = x` with `k ≥ 1` and
`x ≥ 1`, some member of `A + B ℕ` reaches `x`. -/
theorem exists_iterate_eq_of_periodic {x k : ℕ} (hx : 0 < x) (hk0 : 0 < k)
    (hk : shortcutStep^[k] x = x) (A B : ℕ) (hB : 0 < B) :
    ∃ v i, shortcutStep^[i] (A + B * v) = x := by
  obtain ⟨v, i, j, h⟩ := MonksProgressions.exists_meet_in_progression hx A B hB
  have hle : j ≤ k * j := by
    have h1 := Nat.mul_le_mul_right j (show 1 ≤ k from hk0)
    rw [Nat.one_mul] at h1
    exact h1
  refine ⟨v, k * j - j + i, ?_⟩
  rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.sub_add_cancel hle,
    Function.iterate_mul]
  exact Function.iterate_fixed hk j

/-- An unbounded orbit forces one in every arithmetic progression. -/
theorem exists_unbounded_in_progression {x : ℕ} (hx : 0 < x)
    (hunb : ∀ M, ∃ k, M < shortcutStep^[k] x) (A B : ℕ) (hB : 0 < B) :
    ∃ v, ∀ M, ∃ k, M < shortcutStep^[k] (A + B * v) := by
  obtain ⟨v, i, j, h⟩ := MonksProgressions.exists_meet_in_progression hx A B hB
  refine ⟨v, fun M => ?_⟩
  obtain ⟨k, hk⟩ := hunb (M + ∑ l ∈ Finset.range j, shortcutStep^[l] x)
  have hjk : j ≤ k := by
    by_contra hlt
    have h1 : shortcutStep^[k] x ≤ ∑ l ∈ Finset.range j, shortcutStep^[l] x :=
      Finset.single_le_sum (f := fun l => shortcutStep^[l] x) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    omega
  refine ⟨k - j + i, ?_⟩
  rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.sub_add_cancel hjk]
  omega

end CollatzConjecture.ProgressionOrbits
