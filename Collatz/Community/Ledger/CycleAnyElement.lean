import Mathlib
import Collatz.Community.Ledger.CycleOdd305

/-!
# Cycle statements without the minimality hypothesis

`T = shortcutStep`. `oc_add`: `oddCount (s + t) x = oddCount s x + oddCount t (T^s x)`.
For a cycle `T^p x = x` (`0 < p`) the orbit minimum `a = T^m x` has the same odd count over a
period, and `a ≤ T^s a` for all `s`. Hence **every** positive cycle with at most 305 odd steps
per period reaches `1` (`cycle_reaches_one_305`).
-/

namespace CollatzConjecture.CycleAnyElement

open Function CollatzConjecture.SignedPrefixGate

theorem oc_add : ∀ (s t x : ℕ),
    oddCount (s + t) x = oddCount s x + oddCount t (shortcutStep^[s] x)
  | 0, t, x => by simp [oddCount]
  | s + 1, t, x => by
    rw [show s + 1 + t = (s + t) + 1 by ring, CylinderBlockMoments.oc_succ,
      oc_add s t (shortcutStep x), CylinderBlockMoments.oc_succ, iterate_succ_apply]
    omega

theorem cycle_min_exists {x p : ℕ} (hp : 0 < p) (hc : shortcutStep^[p] x = x) :
    ∃ m, shortcutStep^[p] (shortcutStep^[m] x) = shortcutStep^[m] x ∧
      oddCount p (shortcutStep^[m] x) = oddCount p x ∧
      (∀ s, shortcutStep^[m] x ≤ shortcutStep^[s] (shortcutStep^[m] x)) := by
  obtain ⟨m, hm, hmin⟩ := (Finset.range p).exists_min_image (fun s => shortcutStep^[s] x)
    ⟨0, Finset.mem_range.mpr hp⟩
  have per : IsPeriodicPt shortcutStep p x := hc
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [← iterate_add_apply, add_comm, iterate_add_apply, hc]
  · have h1 := oc_add m p x
    have h2 := oc_add p m x
    rw [hc, show p + m = m + p from add_comm p m] at h2
    omega
  · intro s
    rw [← iterate_add_apply, ← per.iterate_mod_apply (s + m)]
    exact hmin _ (Finset.mem_range.mpr (Nat.mod_lt _ hp))

/-- **Every positive cycle with at most 305 odd steps per period passes through 1.** -/
theorem cycle_reaches_one_305 {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (hc : shortcutStep^[p] x = x)
    (hJ : oddCount p x ≤ 305) : ∃ k, shortcutStep^[k] x = 1 := by
  obtain ⟨m, hc', hJ', hmin⟩ := cycle_min_exists hp hc
  obtain ⟨k, hk⟩ := CycleOdd305.cycle_odd_305 (LeastEscaperPrefix.iter_pos m hx) hp hc' hmin
    (by rw [hJ']; exact hJ)
  exact ⟨k + m, by rw [iterate_add_apply]; exact hk⟩

end CollatzConjecture.CycleAnyElement
