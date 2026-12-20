import Mathlib
import Collatz.Community.Ledger.TriplingProfile214TowerSlice

/-!
# Profile (2;1,4) on the explicit S ray: the callback is a comparison of `4^n+1` and `2^(2n+5)-1`

Parents `B = 10 + 144 k` with `243 k + 17 = 2^(2n+3)` (solutions: exactly `n ≡ 15 mod 81`, since `4` has order 81 mod 243; not used below).
* `comparison_pow_iff`: for every shortcut-invariant `P`,
  `(P B ↔ P (9B-1)) ↔ (P (4^n+1) ↔ P (2^(2n+5)-1))`.
  Proof: `TriplingProfile214TowerSlice.comparison_iff` at `e = 0, w = 1` gives the comparison
  of `1 + 3^n` and `3^(2n+5) - 1`; the trivial-cycle ladder `T^[2n] (1 + 4^n) = 1 + 3^n`
  and the Mersenne ladder `T^[a] (2^a - 1) = 3^a - 1` (`a = 2n+5`) lift both endpoints.
* `sRay_comparison`: the ray `n = 15 + 81 t`, parents `B_t = (2^(37+162t) - 2)/27`.
No comparison is proved here: the callback is restated between the components of
`4^n + 1` (ladder of `1`) and `2^(2n+5) - 1` (ladder of `-1`).
-/

namespace CollatzConjecture.TriplingProfile214SRayComparison
open Function

/-- `T^[2n] (4^n + 1) = 1 + 3^n`. -/
theorem four_pow_ladder (n : ℕ) : shortcutStep^[2 * n] (4 ^ n + 1) = 1 + 3 ^ n := by
  have h := TrivialCycleLadder.ladder n 1
  rw [mul_one, mul_one] at h
  rw [show 4 ^ n + 1 = 1 + 4 ^ n from Nat.add_comm _ _]; exact h

/-- `T^[a] (2^a - 1) = 3^a - 1`. -/
theorem mersenne_ladder (a : ℕ) : shortcutStep^[a] (2 ^ a - 1) = 3 ^ a - 1 := by
  have h := adaptive_odd_shift a 1 one_pos
  rw [mul_one, mul_one] at h
  exact h

/-- On the explicit S ray of profile (2;1,4) the callback `Q(B)` is the comparison
of `4^n + 1` and `2^(2n+5) - 1`. -/
theorem comparison_pow_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (n k : ℕ)
    (h : 243 * k + 17 = 2 ^ (2 * n + 3)) :
    (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) ↔
      (P (4 ^ n + 1) ↔ P (2 ^ (2 * n + 5) - 1)) := by
  have h' : 243 * k + 17 = 2 ^ (3 + 2 * n + 0) * 1 := by
    rw [h]; ring
  have key := TriplingProfile214TowerSlice.comparison_iff hp n 0 1 k h'
  have e1 : 1 + 3 ^ n * 2 ^ 0 * 1 = 1 + 3 ^ n := by ring
  have e2 : 3 ^ (5 + 2 * n + 0) * 1 = 3 ^ (2 * n + 5) := by ring
  rw [e1, e2] at key
  have hl : P (4 ^ n + 1) ↔ P (1 + 3 ^ n) := by
    rw [← four_pow_ladder n]; exact TrivialCycleLadder.label_iterate hp _ _
  have hr : P (2 ^ (2 * n + 5) - 1) ↔ P (3 ^ (2 * n + 5) - 1) := by
    rw [← mersenne_ladder (2 * n + 5)]; exact TrivialCycleLadder.label_iterate hp _ _
  rw [key, hl, hr]

/-- The ray `n = 15 + 81 t`: parents `B_t = (2^(37+162t) - 2)/27`, and `Q(B_t)` is the
comparison of `4^(15+81t) + 1` and `2^(35+162t) - 1`. -/
theorem sRay_comparison {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (t k : ℕ)
    (h : 243 * k + 17 = 2 ^ (33 + 162 * t)) :
    27 * (10 + 144 * k) + 2 = 2 ^ (37 + 162 * t) ∧
    ((P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) ↔
      (P (4 ^ (15 + 81 * t) + 1) ↔ P (2 ^ (35 + 162 * t) - 1))) := by
  refine ⟨(TriplingProfile214TowerSlice.mersenne_slice hp t k h).1, ?_⟩
  have h' : 243 * k + 17 = 2 ^ (2 * (15 + 81 * t) + 3) := by
    rw [h]; ring
  have key := comparison_pow_iff hp (15 + 81 * t) k h'
  rw [show 2 * (15 + 81 * t) + 5 = 35 + 162 * t by ring] at key
  exact key

#print axioms comparison_pow_iff
#print axioms sRay_comparison

end CollatzConjecture.TriplingProfile214SRayComparison
