import Collatz.Community.Ledger.TriplingLowerFirstDepthZeroFrontier

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace CollatzConjecture.MovedCentrePerturbation

/-- Moved-centre perturbation identity: iterating the shortcut step `k` times
alongside the centre `7570` moves the dyadic perturbation
`9 * 2^j * (2t + 1)` by the slope `3 ^ o_k`, where `o_k = shortcutOddCount k 7570`
counts the odd centre inputs `c_0, …, c_{k-1}`. -/
theorem perturb (j t k : ℕ) (_hj : 14 ≤ j) (hk : k ≤ j - 1) :
    shortcutStep^[k] (7570 + 9 * 2 ^ j * (2 * t + 1)) =
      shortcutStep^[k] 7570 +
        9 * 3 ^ (shortcutOddCount k 7570) * 2 ^ (j - k) * (2 * t + 1) := by
  have h2 : (2 : ℕ) ^ j = 2 ^ k * 2 ^ (j - k) := by
    rw [← pow_add]
    congr 1
    omega
  have shape : 7570 + 9 * 2 ^ j * (2 * t + 1) =
      7570 + 2 ^ k * (9 * 2 ^ (j - k) * (2 * t + 1)) := by
    rw [h2]
    ring
  rw [shape, shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
  ring

/-- One fixed shortcut step drops the centre `7570` to `3785`. -/
theorem centre_one : shortcutStep^[1] 7570 = 3785 := by decide

/-- The one-step drop at level `j - 1` around the centre `3785`:
`c_0 = 7570` is even, so `o_1 = 0` and no ternary factor appears. -/
theorem perturb_one (j t : ℕ) (hj : 14 ≤ j) :
    shortcutStep^[1] (7570 + 9 * 2 ^ j * (2 * t + 1)) =
      3785 + 9 * 2 ^ (j - 1) * (2 * t + 1) := by
  have h := perturb j t 1 hj (by omega)
  rw [centre_one] at h
  have ho : shortcutOddCount 1 7570 = 0 := by decide
  rw [ho] at h
  simpa using h

/-- After 300 steps the centre orbit is on the trivial cycle `{1, 2}` and
stays there: each further step swaps `1` and `2`. -/
theorem orbit_tail (m : ℕ) :
    shortcutStep^[300 + m] 7570 = 1 ∨ shortcutStep^[300 + m] 7570 = 2 := by
  have h300 : shortcutStep^[300] 7570 = 1 ∨ shortcutStep^[300] 7570 = 2 := by decide
  induction m with
  | zero => simpa only [Nat.add_zero] using h300
  | succ m ih =>
    rw [show 300 + (m + 1) = (300 + m) + 1 by ring, Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

/-- No centre iterate after the initial value lies in the row-314 parent
class `82 (mod 288)`: finite check below step 300, trivial-cycle tail above. -/
theorem centre_mod288 (k : ℕ) (hk : 1 ≤ k) :
    shortcutStep^[k] 7570 % 288 ≠ 82 := by
  rcases lt_or_ge k 300 with hlt | hge
  · have hfin : ∀ i < 300, i = 0 ∨ shortcutStep^[i] 7570 % 288 ≠ 82 := by decide
    rcases hfin k hlt with h0 | hne
    · omega
    · exact hne
  · obtain ⟨m, rfl⟩ : ∃ m, k = 300 + m := ⟨k - 300, by omega⟩
    rcases orbit_tail m with h | h <;> rw [h] <;> decide

#print axioms perturb
#print axioms centre_one
#print axioms perturb_one
#print axioms orbit_tail
#print axioms centre_mod288

end CollatzConjecture.MovedCentrePerturbation
