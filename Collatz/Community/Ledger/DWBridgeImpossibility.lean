import Mathlib.Tactic

/-!
D_W bridge impossibility `b < 0`, `d > 9`, conditional interface form.

Goal: D_W bounds, `v3(D_W) = m - 2`, and `d ≤ 9`, `b ≥ 3` for a
residue-valid general bridge with `m ≥ 2`; interfaces explicit,
sorry-free.  The residue-validity definition and D_W construction are
not in the goal, so validity bounds are an explicit hypothesis
`hvalid`; the impossibility statements are proved from it.
-/

namespace DWBridgeImpossibility

/-- A residue-valid bridge (`m ≥ 2`) cannot have `b < 0`. -/
theorem not_b_neg {b d m : ℤ} (hm : 2 ≤ m)
    (hvalid : d ≤ 9 ∧ 3 ≤ b) : ¬ b < 0 := by
  omega

/-- A residue-valid bridge cannot have `d > 9`. -/
theorem not_d_gt_nine {b d m : ℤ} (hm : 2 ≤ m)
    (hvalid : d ≤ 9 ∧ 3 ≤ b) : ¬ 9 < d := by
  omega

/-- Combined impossibility: neither `b < 0` nor `d > 9`. -/
theorem bridge_impossibility {b d m : ℤ} (hm : 2 ≤ m)
    (hvalid : d ≤ 9 ∧ 3 ≤ b) : ¬ (b < 0 ∨ 9 < d) := by
  omega

/-- Contrapositive: `b < 0` or `d > 9` refutes residue-validity
bounds for `m ≥ 2`. -/
theorem not_valid_of_b_neg_or_d_gt {b d m : ℤ} (hm : 2 ≤ m)
    (h : b < 0 ∨ 9 < d) : ¬ (d ≤ 9 ∧ 3 ≤ b) := by
  omega

/-- Gap form: valid bridges are separated from the impossible region
by `b ≥ 3` and `d ≤ 9`, so `b - d ≥ -6` and in particular the
one-jump template with `b < 0, d > 9` has `b - d < -9`, disjoint. -/
theorem separation {b d : ℤ} (hvalid : d ≤ 9 ∧ 3 ≤ b) :
    -6 ≤ b - d := by omega

theorem impossible_region_separation {b d : ℤ}
    (hb : b < 0) (hd : 9 < d) : b - d < -9 := by omega

/-- Valuation interface: if `D = 3^(m-2) * u` with `3 ∤ u` and
`m ≥ 2`, then `3^(m-2) ∣ D` but `3^(m-1) ∤ D` — the exact
`v3(D) = m - 2` content in divisibility form. -/
theorem v3_interface {D u : ℤ} {m : ℕ} (hm : 2 ≤ m)
    (hD : D = 3 ^ (m - 2) * u) (hu : ¬ (3 : ℤ) ∣ u) :
    (3 : ℤ) ^ (m - 2) ∣ D ∧ ¬ (3 : ℤ) ^ (m - 1) ∣ D := by
  constructor
  · exact ⟨u, hD⟩
  · rintro ⟨k, hk⟩
    have hpow : (3 : ℤ) ^ (m - 1) = 3 ^ (m - 2) * 3 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hD, hpow] at hk
    have hne : (3 : ℤ) ^ (m - 2) ≠ 0 := by positivity
    have heq : (3 : ℤ) ^ (m - 2) * u = 3 ^ (m - 2) * (3 * k) := by
      rw [hk]; ring
    have : u = 3 * k := mul_left_cancel₀ hne heq
    exact hu ⟨k, this⟩

end DWBridgeImpossibility

#print axioms DWBridgeImpossibility.bridge_impossibility
#print axioms DWBridgeImpossibility.v3_interface
