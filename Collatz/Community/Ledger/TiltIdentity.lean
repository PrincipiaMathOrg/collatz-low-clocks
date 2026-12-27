import Mathlib.Tactic

namespace CollatzConjecture.TiltIdentity

/-- Finite tilt identity: if `mu i = f i * unif i` pointwise, then
    expectations agree: `∑ i, mu i * h i = ∑ i, unif i * (f i * h i)`.
    Identification of `f, unif, mu` with the conditioned target law
    of note n-37ea917f33 is an explicit unproved input. -/
theorem tilt_expectation {n : ℕ} {mu f unif h : Fin n → ℚ}
    (hmu : ∀ i, mu i = f i * unif i) :
    ∑ i, mu i * h i = ∑ i, unif i * (f i * h i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hmu i]; ring

/-- TV floor transfer: under the explicit hypotheses
    `TV16 ≥ 442/1000` (finite DP value, unproved here) and
    `liminfTV ≥ TV16`, the liminf floor `≥ 442/1000` follows.
    No limit value or independence is claimed. -/
theorem tv_floor {liminfTV TV16 : ℚ}
    (h16 : 442 / 1000 ≤ TV16) (hlim : TV16 ≤ liminfTV) :
    442 / 1000 ≤ liminfTV :=
  le_trans h16 hlim

/-- Half-L1 form: if `E = ∑ i, |g i - 1|` over rationals is at least
    `884/1000`, then `E / 2 ≥ 442/1000`. -/
theorem half_l1_floor {E : ℚ} (hE : 884 / 1000 ≤ E) :
    442 / 1000 ≤ E / 2 := by linarith

end CollatzConjecture.TiltIdentity
