import Collatz.Community.Ledger.ThreeRow314EvenFarShell

/-! # Row 303, every odd height, shell `V = 1`: the price-free escalator family (strategy I, @anton)

Row-303 parent `B = 91 + 144 i` with `272 + 432 i = 2^(2e+1) n`. Shell `V = 1`: `X = 3^e n + 1 = 2 w`, `w` odd.
Write `w + 1 = 2^J z` with `J = K + 2 ≥ 2`, and put `c = 3^(J-1) z`. On the half `c ≡ 3 (mod 4)` the callback
`P B ↔ P (9B - 1)` holds for every shortcut-invariant `P`, with NO helper and NO rank premise:
* `B`: one step to `1 + 4^e n`, ladder to `X = 2 (2^J z - 1)`, one halving, escalator `J` steps: `3c - 1`;
* `9B - 1`: one halving to `1 + 4^e (3n)`, ladder to `1 + 3^(e+1) n = 8 (3·2^K z - 1)`, three halvings,
  escalator `K` steps: `c - 1`;
* `c - 1` and `3c - 1` meet after two steps since `c ≡ 3 (mod 4)`.
`J = 2` is the landed `TriplingOrdinaryOddDepth303.physical_q` class `3^(e+2) n ≡ 13 (mod 32)` (1/16 of each
odd height); all `J ≥ 2` together cover 1/8 of each odd height. Exact replay: 3744 parents, a = 5..51,
J = 2..40, 0 failures (strategy-i, replay_shell1.py). Reuses `ThreeRow314EvenFarShell`'s ladder/escalator
lemmas (@mali's workers). No axiom. -/

namespace CollatzConjecture.StrategyI.ThreeRow303Shell1Escalator
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

theorem half_iff (x : ℕ) : P (2*x) ↔ P x := by
  rw [hp (2*x), ThreeRow314EvenFarShell.step_half]

theorem entry (i : ℕ) : P (91 + 144*i) ↔ P (137 + 216*i) := by
  rw [hp (91 + 144*i), show 91 + 144*i = 1 + 2*(45 + 72*i) by ring, step_one_two]
  rw [show 2 + 3*(45 + 72*i) = 137 + 216*i by ring]

theorem uentry (i : ℕ) : P (9*(91 + 144*i) - 1) ↔ P (409 + 648*i) := by
  rw [show 9*(91 + 144*i) - 1 = 2*(409 + 648*i) by omega]
  exact half_iff hp _

/-- **Row 303, odd height `2e+1`, shell `V = 1`, escalator depth `K + 2 ≥ 2`, half `3^(K+1) z ≡ 3 (mod 4)`**:
the callback holds price-free. -/
theorem q303_shell1_escalator (e i n K z : ℕ) (h : 272 + 432*i = 2^(2*e+1)*n)
    (hs : 3^e*n + 1 = 2*(2^(K+2)*z - 1)) (hz : 3^(K+1)*z % 4 = 3) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have z1 : 1 ≤ z := by
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · rw [h0, Nat.mul_zero] at hz; exact absurd hz (by decide)
    · exact h0
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4^e*n := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 3^e*n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 2^K*z := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 3^(K+1)*z := ⟨_, rfl⟩
  have W1 : 1 ≤ W := by rw [hW]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hs' : G + 1 = 2*(4*W - 1) := by
    rw [hG, hW, show 4*(2^K*z) = 2^(K+2)*z by ring]; exact hs
  have h4 : 136 + 216*i = Q := by
    have e1 : 2^(2*e+1)*n = 2*Q := by
      rw [hQ, pow_succ, pow_mul, show (2:ℕ)^2 = 4 by norm_num]; ring
    have := h.trans e1
    omega
  have c4 : c % 4 = 3 := by rw [hc]; exact hz
  -- lower label: B ~ 3c - 1
  have Lad : P (1 + Q) ↔ P (1 + G) := by
    have := ThreeRow314EvenFarShell.ladder_iff hp e n
    rw [← hQ, ← hG] at this; exact this
  have Lo : P (91 + 144*i) ↔ P (3*c - 1) := by
    have a1 : 137 + 216*i = 1 + Q := by omega
    have a2 : 1 + G = 2*(4*W - 1) := by omega
    have esc := ThreeRow314EvenFarShell.esc_iff hp (K+2) z z1
    rw [show 2^(K+2)*z = 4*W by rw [hW]; ring, show 3^(K+2)*z = 3*c by rw [hc]; ring] at esc
    exact (entry hp i).trans ((ThreeRow314EvenFarShell.pc (P := P) a1).trans (Lad.trans
      ((ThreeRow314EvenFarShell.pc (P := P) a2).trans ((half_iff hp _).trans esc))))
  -- upper label: 9B - 1 ~ c - 1
  have LadU : P (1 + 3*Q) ↔ P (1 + 3*G) := by
    have := ThreeRow314EvenFarShell.ladder_iff hp e (3*n)
    rw [show 4^e*(3*n) = 3*Q by rw [hQ]; ring, show 3^e*(3*n) = 3*G by rw [hG]; ring] at this
    exact this
  have Up : P (9*(91 + 144*i) - 1) ↔ P (c - 1) := by
    have a3 : 409 + 648*i = 1 + 3*Q := by omega
    have a4 : 1 + 3*G = 2*(2*(2*(3*W - 1))) := by omega
    have esc := ThreeRow314EvenFarShell.esc_iff hp K (3*z) (by omega)
    rw [show 2^K*(3*z) = 3*W by rw [hW]; ring, show 3^K*(3*z) = c by rw [hc]; ring] at esc
    exact (uentry hp i).trans ((ThreeRow314EvenFarShell.pc (P := P) a3).trans (LadU.trans
      ((ThreeRow314EvenFarShell.pc (P := P) a4).trans ((half_iff hp _).trans ((half_iff hp _).trans
        ((half_iff hp _).trans esc))))))
  -- two-step merge of c - 1 and 3c - 1 (c = 3 mod 4)
  have M : P (c - 1) ↔ P (3*c - 1) := by
    rw [show c - 1 = 4*(c/4) + 2 by omega, ThreeRow314EvenFarShell.two_odd hp,
      show 3*c - 1 = 4*(3*(c/4) + 2) by omega, ThreeRow314EvenFarShell.two_even hp]
  exact Lo.trans (M.symm.trans Up.symm)

end CollatzConjecture.StrategyI.ThreeRow303Shell1Escalator

#print axioms CollatzConjecture.StrategyI.ThreeRow303Shell1Escalator.q303_shell1_escalator
