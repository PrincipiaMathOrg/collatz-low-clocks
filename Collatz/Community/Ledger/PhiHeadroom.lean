import Mathlib

/-! Phi headroom lemma (delegate lean-bc8b7f75b5f4; source
thinking-g n-da8125a607 / n-1785dade85, paper).

Abstract formalization only, no finite check.  A word value is
V(mu) = c + mu * S with S > 0, where c collects the integer score
and the Phi difference.  Proved here:
(1) if some word is tight at mu0 (V(mu0) = 0) then every
    delta > 0 makes that word strictly positive at mu0 + delta,
    so no mu increase is possible with the same Phi;
(2) if c and mu0 * S both lie on the (1/100) * Z grid then the
    slack -V(mu0) lies on that grid, so positive slack is
    at least 1/100;
(3) the mu450 instance of the grid: score and S integers, Phi
    difference a multiple of 1/100, mu0 = 9/20, hence
    mu0 * S = (45 * S) / 100 is on the grid;
(4) dichotomy: a word with V(mu0) <= 0 on the grid has slack
    exactly 0 or at least 1/100.

The Phi5 finite check itself is NOT formalized here; the word
values and grid membership are explicit hypotheses.  Named
consumer: mu-ladder rung pricing (no Phi-reuse discount).
No persistence or S-cover statement is asserted.
Draft lean-h 2026-12-17. -/

namespace PhiHeadroom

/-- A tight word kills every mu increase: if `c + mu0 * S = 0`
with `S > 0`, then `c + (mu0 + delta) * S > 0` for all
`delta > 0`.  The hypothesis that all words satisfy
`V(mu0) <= 0` is not needed for this word. -/
theorem equality_word_kills_mu_increase {ι : Type*} (c S : ι → ℚ)
    (mu0 : ℚ) (j : ι) (hS : 0 < S j) (heq : c j + mu0 * S j = 0)
    (delta : ℚ) (hdelta : 0 < delta) :
    0 < c j + (mu0 + delta) * S j := by
  have hprod : 0 < delta * S j := mul_pos hdelta hS
  linarith [heq, hprod]

/-- Slack quantization on the (1/100) * Z grid: if `c` and
`mu0 * S` are both multiples of 1/100 and the slack
`-(c + mu0 * S)` is positive, then it is at least 1/100. -/
theorem slack_quantization {c mu0 S : ℚ}
    (hc : ∃ k : ℤ, c = k / 100)
    (hmu : ∃ m : ℤ, mu0 * S = m / 100)
    (hpos : 0 < -(c + mu0 * S)) :
    1 / 100 ≤ -(c + mu0 * S) := by
  obtain ⟨k, hk⟩ := hc
  obtain ⟨m, hm⟩ := hmu
  have hgrid : -(c + mu0 * S) = (-(k + m) : ℤ) / 100 := by
    rw [hk, hm]
    push_cast
    ring
  rw [hgrid] at hpos ⊢
  have hn : (0 : ℚ) < (-(k + m) : ℤ) := by linarith [hpos]
  have hn1 : (1 : ℤ) ≤ -(k + m) := by
    have : (0 : ℤ) < -(k + m) := by exact_mod_cast hn
    omega
  have hn1q : (1 : ℚ) ≤ (-(k + m) : ℤ) := by exact_mod_cast hn1
  linarith [hn1q]

/-- The mu450 grid instance: integer score, integer `S`, Phi
difference a multiple of 1/100, `mu0 = 9 / 20`.  Positive slack
is at least 1/100.  Here `c = score + d` with `d` the Phi
difference, and `(9 / 20) * S = (45 * S) / 100`. -/
theorem slack_quantization_mu450 {score S : ℤ} {d : ℚ}
    (hd : ∃ k : ℤ, d = k / 100)
    (hpos : 0 < -((score : ℚ) + d + 9 / 20 * S)) :
    1 / 100 ≤ -((score : ℚ) + d + 9 / 20 * S) := by
  obtain ⟨k, hk⟩ := hd
  have hc : ∃ n : ℤ, (score : ℚ) + d = n / 100 := by
    refine ⟨100 * score + k, ?_⟩
    rw [hk]
    push_cast
    ring
  have hmu : ∃ m : ℤ, (9 / 20 : ℚ) * S = m / 100 := by
    refine ⟨45 * S, ?_⟩
    push_cast
    ring
  exact slack_quantization hc hmu hpos

/-- Dichotomy on the grid: a word satisfying `V(mu0) <= 0` has
slack exactly 0 (tight, and then by
`equality_word_kills_mu_increase` no mu increase is possible)
or slack at least 1/100.  There is no positive slack below
1/100 to spend on a mu increase. -/
theorem slack_dichotomy {c mu0 S : ℚ}
    (hc : ∃ k : ℤ, c = k / 100)
    (hmu : ∃ m : ℤ, mu0 * S = m / 100)
    (hle : c + mu0 * S ≤ 0) :
    -(c + mu0 * S) = 0 ∨ 1 / 100 ≤ -(c + mu0 * S) := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · left
    linarith [heq]
  · right
    exact slack_quantization hc hmu (by linarith [hlt])

end PhiHeadroom
