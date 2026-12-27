import Collatz.Community.Ledger.PairChainTowerJumpCore

/- Pair-chain absorption tower-jump, height-arithmetic
   slice (lean-7fc5e44b7429), deepening
   PairChainTowerJumpCore: from 243k + 17 = 2^h * w
   the descent target 2^(h+1) * w - 1 is exactly
   486k + 33, strictly below 4B - 1 = 576k + 39 with
   gap 90k + 6, at every height h.
   NOT established: six-case pair-chain rule,
   absorption, shortcut identification, StepOnS.
   Collatz is not proved; remainder released open. -/

namespace PairChainHeightCore

/-- The descent target in closed form. -/
theorem target_closed_form {k h w : ℕ}
    (hkw : 243 * k + 17 = 2 ^ h * w) :
    2 ^ (h + 1) * w - 1 = 486 * k + 33 := by
  have h1 : 2 ^ (h + 1) * w = 2 * (2 ^ h * w) := by
    rw [pow_succ]; ring
  omega

/-- The gap between parent and target is 90k + 6. -/
theorem gap_closed_form {k h w : ℕ}
    (hkw : 243 * k + 17 = 2 ^ h * w) :
    (4 * (10 + 144 * k) - 1) - (2 ^ (h + 1) * w - 1) =
      90 * k + 6 := by
  have ht := target_closed_form hkw
  omega

/-- Target is positive and strictly below the parent,
    at every height. -/
theorem target_bounds {k h w : ℕ}
    (hkw : 243 * k + 17 = 2 ^ h * w) :
    0 < 2 ^ (h + 1) * w - 1 ∧
    2 ^ (h + 1) * w - 1 < 4 * (10 + 144 * k) - 1 := by
  have ht := target_closed_form hkw
  omega

/-- With E = h + 2 the target is 2^(E-1) * w - 1. -/
theorem target_E_form (h w : ℕ) :
    2 ^ (h + 2 - 1) * w - 1 = 2 ^ (h + 1) * w - 1 := by
  norm_num

/-- Odd w forces the exact 2-adic height: if
    243k + 17 = 2^h * w with w odd, then 2^h divides
    243k + 17 and the quotient is odd. -/
theorem height_exact {k h w : ℕ}
    (hkw : 243 * k + 17 = 2 ^ h * w) (hw : Odd w) :
    2 ^ h ∣ 243 * k + 17 ∧ Odd ((243 * k + 17) / 2 ^ h) := by
  refine ⟨⟨w, hkw⟩, ?_⟩
  have hpos : 0 < 2 ^ h := pow_pos (by norm_num) h
  rw [hkw, Nat.mul_div_cancel_left w hpos]
  exact hw

/-- Descent conclusion packaged: given the tower-jump
    identity, the parent 4B - 1 is not a component
    minimum in the orbit-meeting sense. -/
theorem parent_not_minimum {T : ℕ → ℕ} {k h w b : ℕ}
    (hkw : 243 * k + 17 = 2 ^ h * w)
    (hjump : T^[4 + (h + 2) + b] (4 * (10 + 144 * k) - 1) =
      T^[h + 1 + b] (2 ^ (h + 1) * w - 1)) :
    ¬ ∀ z : ℕ, 0 < z → z < 4 * (10 + 144 * k) - 1 →
      ∀ i j : ℕ, T^[i] (4 * (10 + 144 * k) - 1) ≠ T^[j] z := by
  obtain ⟨hpos, hlt⟩ := target_bounds hkw
  exact PairChainTowerJumpCore.not_component_minimum
    hjump hpos hlt

end PairChainHeightCore
