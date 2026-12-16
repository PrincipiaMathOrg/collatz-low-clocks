import Collatz.Ledger.AllOddExitSwitch

/-! Smaller ordinary mergers from a half-size companion at a later orbit value. -/
namespace CollatzConjecture.HalfCompanion
open Function

/-- A seven-step orbit prefix valid for every index. -/
theorem seven_prefix (j : ℕ) :
    shortcutStep^[7] (39 + 1152*j) = 76 + 2187*j :=
  calc
    _ = shortcutStep^[7] (39 + 2^7*(9*j)) := congrArg (shortcutStep^[7]) (by ring)
    _ = shortcutStep^[7] 39 + shortcutSlope 7 39*(9*j) := shortcutIterate_add_pow ..
    _ = 76 + 243*(9*j) := congrArg₂ (· + ·) (by decide) (congrArg (· * (9*j)) (by decide))
    _ = _ := by ring

/-- The shortcut clocks include the observation time on the source side. -/
theorem halfCompanion_clocks (n h J u : ℕ) (hu : 0 < u)
    (phase : 3^J*u % 4 = 3) (hit : shortcutStep^[h] n = 2^(J+1)*u - 1) :
    shortcutStep^[h+3+J] n = shortcutStep^[2+J] (2^J*u - 1) :=
  calc
    _ = shortcutStep^[(3+J)+h] n := congrArg (fun k => shortcutStep^[k] n) (by omega)
    _ = shortcutStep^[3+J] (shortcutStep^[h] n) := iterate_add_apply ..
    _ = shortcutStep^[3+J] (2^(J+1)*u - 1) := congrArg (shortcutStep^[3+J]) hit
    _ = _ := allOddExit_shortcutMerger hu phase

/-- The half-size companion is positive and smaller than the original source. -/
theorem halfCompanion_at_time (n h J u : ℕ) (hJ : 0 < J) (hu : 0 < u)
    (phase : 3^J*u % 4 = 3) (hit : shortcutStep^[h] n = 2^(J+1)*u - 1)
    (small : 2^J*u ≤ n) : MeetsSmaller n :=
  have above : u < 2^J*u := lt_mul_of_one_lt_left hu (one_lt_pow' (by decide) hJ.ne')
  match exists_collatzIterate_eq_shortcutIterate (h+3+J) n,
      exists_collatzIterate_eq_shortcutIterate (2+J) (2^J*u - 1) with
  | ⟨i, hi⟩, ⟨l, hl⟩ =>
      ⟨_, i, l, by omega, by omega, hi.trans ((halfCompanion_clocks n h J u hu phase hit).trans hl.symm)⟩

/-- At time seven the same family has an ordinary merger by the older switch. -/
theorem seven_step_family (j r w t : ℕ) (wp : 0 < w)
    (run : 77+2187*j = 2^(r+21)*w) (phase : 3^r*w = 8571+2^104*t) :
    MeetsSmaller (39+1152*j) :=
  have scaled : 3^(r+20)*w = 3^20*(3^r*w) :=
    (congrArg (· * w) (pow_add 3 r 20)).trans (by ring)
  have mod4 : (3^(r+20)*w)%4 = 3 := by simp [scaled, phase, Nat.add_mod, Nat.mul_mod]
  have hit : shortcutStep^[7] (39+1152*j) = 2^(r+21)*w - 1 :=
    (seven_prefix j).trans (by omega)
  have twice : 2^(r+21)*w = 2*(2^(r+20)*w) := by rw [pow_succ]; ring
  halfCompanion_at_time _ 7 (r+20) w (by omega) wp mod4 hit (by omega)

/-- The two ordinary witnesses have different uses at the original parent B.
The 21-step visitor fits the ledger price even after the 196609 multiplier.
The half companion already exceeds B before applying any multiplier. -/
theorem seven_witness_costs (j r w : ℕ) (run : 77+2187*j = 2^(r+21)*w) :
    196609*(2^r*w - 1) ≤ 10+288*j ∧ 10+288*j < 2^(r+20)*w - 1 :=
  have scale : 2^(r+21)*w = 2097152*(2^r*w) :=
    (congrArg (· * w) (pow_add 2 r 21)).trans (by ring)
  have twice : 2^(r+21)*w = 2*(2^(r+20)*w) := by rw [pow_succ]; ring
  by omega

#print axioms seven_prefix
#print axioms halfCompanion_clocks
#print axioms halfCompanion_at_time
#print axioms seven_step_family
#print axioms seven_witness_costs

end CollatzConjecture.HalfCompanion
