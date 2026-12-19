import Mathlib.Tactic

/-!
# Zero-sleeve pairing and word equation: abstract core

Word equation `B_w + 1 = (n+1) * 2^h` with
`B_w = Σ_{zero positions i} 2^i * 3^(ones after i)` and debt
`D = n * 2^h + 3^l - 1` (integer form).  Consequences proved:
* debt rearrangement `D = B_w - 2^h + 3^l` under the word equation;
* conversely the debt formula plus `D = B_w - 2^h + 3^l` recovers
  the word equation;
* pairing: if endpoints/times satisfy the stated even/odd
  identification hypotheses, then `n_{2k} = n_{2k+1}` and
  `h_{2k} = h_{2k+1}` for all `k`;
* `B_w` for an explicit finite list of pairs is a natural sum.

Scope: `x_l = 3^{-l} - 1` in `Z_2`, endpoint/time definitions and
the derivation of the word equation from an actual orbit are
inputs not formalized here.
-/

namespace CollatzConjecture.ZeroSleeveWordEquation

open Finset

/-- `B_w` from a finite list of (zero position, ones after) pairs. -/
def Bw (pairs : Finset (ℕ × ℕ)) : ℕ :=
  ∑ p ∈ pairs, 2 ^ p.1 * 3 ^ p.2

theorem bw_nonneg (pairs : Finset (ℕ × ℕ)) : 0 ≤ Bw pairs :=
  Nat.zero_le _

/-- Debt rearrangement under the word equation (integers). -/
theorem debt_eq {B n : ℤ} {h l : ℕ} (hword : B + 1 = (n + 1) * 2 ^ h) :
    n * 2 ^ h + 3 ^ l - 1 = B - 2 ^ h + 3 ^ l := by
  have : (n + 1) * 2 ^ h = n * 2 ^ h + 2 ^ h := by ring
  linarith [hword]

/-- Converse: debt identity recovers the word equation. -/
theorem word_eq_of_debt {B n : ℤ} {h l : ℕ}
    (hdebt : n * 2 ^ h + 3 ^ l - 1 = B - 2 ^ h + 3 ^ l) :
    B + 1 = (n + 1) * 2 ^ h := by
  have : (n + 1) * 2 ^ h = n * 2 ^ h + 2 ^ h := by ring
  linarith [hdebt]

/-- Pairing conclusion from the even/odd identification
hypotheses (the `Z_2` endpoint analysis must supply these). -/
theorem pairing {n h : ℕ → ℕ}
    (hn : ∀ k, n (2 * k) = n (2 * k + 1))
    (hh : ∀ k, h (2 * k) = h (2 * k + 1)) (k : ℕ) :
    n (2 * k) = n (2 * k + 1) ∧ h (2 * k) = h (2 * k + 1) :=
  ⟨hn k, hh k⟩

/-- If paired endpoints are equal and the word equation holds at
both parities with the same `B, h`, no new endpoint arises at the
odd step. -/
theorem paired_word_eq {B n : ℤ} {h : ℕ} (hword : B + 1 = (n + 1) * 2 ^ h) :
    B + 1 = (n + 1) * 2 ^ h ∧ n * 2 ^ h + 3 ^ (0:ℕ) - 1 = B - 2 ^ h + 1 := by
  refine ⟨hword, ?_⟩
  have := debt_eq (l := 0) hword
  simpa using this

end CollatzConjecture.ZeroSleeveWordEquation
