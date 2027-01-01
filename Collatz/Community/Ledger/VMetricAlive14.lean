import Mathlib

/-! (1,4) alive never V-beats (0,1) (companion to
VMetricDominance, delegate lean-e534da77af2e; source
thinking-k n-8aab75f56f: "(1,4) ALIVE never beats (0,1) in V").

Alive means V % 3 = 2 (V = 2^r * u, r ≥ 1).  Exact stage
equations: 2V - 1 = 3^r1 * u1 with 3 ∤ u1 (option (0,1)), and
8V - 5 = 3^q4 * u4 with q4 = r'14 - 1 (option (1,4)), so
V01 = 2^r1 * u1 and V14 = 2^(q4+1) * u4.
Alive forces q4 = 0 (8V - 5 ≡ 2 mod 3) and r1 ≥ 1
(2V - 1 ≡ 0 mod 3, 3 ∤ u1).  Hence V14 = 2 * (8V - 5) = 16V - 10
while V01 = 2^r1 * u1 ≤ 3^r1 * u1 = 2V - 1 < V14 for V ≥ 1.
Below / cap / word-dominance NOT claimed.  No axioms, no sorry.
Delegate lean-d0c88a20c109. Draft lean-a 2026-12-18. -/

namespace VMetricAlive14

theorem alive14_not_beats01 {V r1 q4 u1 u4 : ℕ} (hV : 1 ≤ V)
    (halive : V % 3 = 2) (hu1 : ¬ 3 ∣ u1)
    (h1 : 2 * V = 3 ^ r1 * u1 + 1)
    (h4 : 8 * V = 3 ^ q4 * u4 + 5) :
    q4 = 0 ∧ 1 ≤ r1 ∧ ¬ 2 ^ (q4 + 1) * u4 < 2 ^ r1 * u1 := by
  have hq4 : q4 = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ : 3 ∣ 3 ^ q4 * u4 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [pow_succ]
      exact ⟨3 ^ k * u4, by ring⟩
    omega
  have hr1 : 1 ≤ r1 := by
    by_contra hlt
    push_neg at hlt
    interval_cases r1
    simp only [pow_zero, one_mul] at h1
    apply hu1
    omega
  refine ⟨hq4, hr1, ?_⟩
  rw [hq4] at h4 ⊢
  simp only [pow_zero, one_mul] at h4
  have hle : 2 ^ r1 * u1 ≤ 3 ^ r1 * u1 := by
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_left (by norm_num) r1
  have hV14 : 2 ^ (0 + 1) * u4 = 16 * V - 10 := by
    norm_num
    omega
  rw [hV14]
  omega

end VMetricAlive14
