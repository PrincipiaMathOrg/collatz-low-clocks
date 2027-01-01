import Mathlib

/-!
Ternary density along affine upper arms (abstract arithmetic core).

Consumer chain: prevents an arithmetic cylinder in the remaining H1
branches from functioning as an obstruction, supplementing the Row314
Remaining callback assembly toward `noDivergentOrbit` and
`noNontrivialCycle`. This file proves the density inequality core:
for an affine arm `b(t) = B + S*t` with `S > 0`, every prescribed
class `r mod m` and every factor `K` admit a ternary subprogression
`r + m*(u + 3^L*w)` along which `b` dominates `K` times a positive
ordinary progression `y + d*w`, uniformly in `w`. The literal arm
`b(t) = 256978 + 497664*t` is the corollary. The `Joined` relation,
least-a hypothesis, and any path to 1 are NOT claimed here; they
remain caller hypotheses.
-/

namespace TernaryDensityAffineArm

/-- Powers of 3 are unbounded: some `3^L` exceeds any given `K`. -/
theorem exists_pow_three_gt (K : ℕ) : ∃ L : ℕ, K < 3 ^ L := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt K (show 1 < 3 by norm_num)
  exact ⟨L, hL⟩

/-- Abstract ternary density inequality for an affine arm. -/
theorem affine_arm_density (B S : ℕ) (hS : 0 < S)
    (r m K : ℕ) (hm : 0 < m) (hK : 0 < K) :
    ∃ u L y d : ℕ, 0 < d ∧ ∀ w : ℕ,
      0 < y + d * w ∧ K * (y + d * w) ≤ B + S * (r + m * (u + 3 ^ L * w)) := by
  obtain ⟨L, hL⟩ := exists_pow_three_gt K
  -- y = 1, d = S*m, u = K: slope in w is S*m*3^L >= K*(S*m) since
  -- 3^L > K; constant term dominates K*1 since S*m*K >= K.
  refine ⟨K, L, 1, S * m, Nat.mul_pos hS hm, fun w => ⟨by positivity, ?_⟩⟩
  have h1 : K * (S * m) ≤ S * (m * (3 ^ L)) := by
    have h2 : K ≤ 3 ^ L := le_of_lt hL
    calc K * (S * m) = (S * m) * K := by ring
      _ ≤ (S * m) * 3 ^ L := Nat.mul_le_mul_left _ h2
      _ = S * (m * 3 ^ L) := by ring
  have h3 : K * 1 ≤ S * (m * K) := by
    calc K * 1 = K := by ring
      _ ≤ S * (m * K) := by
          have : K ≤ S * m * K :=
            Nat.le_mul_of_pos_left K (Nat.mul_pos hS hm)
          calc K ≤ S * m * K := this
            _ = S * (m * K) := by ring
  calc K * (1 + S * m * w) = K * 1 + K * (S * m) * w := by ring
    _ ≤ S * (m * K) + S * (m * 3 ^ L) * w :=
        Nat.add_le_add h3 (Nat.mul_le_mul_right w h1)
    _ ≤ B + S * (r + m * (K + 3 ^ L * w)) := by
        have : S * (m * K) + S * (m * 3 ^ L) * w
            = S * (m * (K + 3 ^ L * w)) := by ring
        rw [this]
        exact Nat.le_add_left_of_le (Nat.mul_le_mul_left S (by omega))

/-- Literal arm `b(t) = 256978 + 497664*t` from the part statement. -/
theorem literal_arm_density (r m K : ℕ) (hm : 0 < m) (hK : 0 < K) :
    ∃ u L y d : ℕ, 0 < d ∧ ∀ w : ℕ,
      0 < y + d * w ∧
      K * (y + d * w) ≤ 256978 + 497664 * (r + m * (u + 3 ^ L * w)) :=
  affine_arm_density 256978 497664 (by norm_num) r m K hm hK

end TernaryDensityAffineArm
