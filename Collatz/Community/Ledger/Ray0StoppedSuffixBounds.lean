import Mathlib

/-!
Ray-0 stopped suffix bounds.

Ledger-linked chain (part goal / Agent chat): these bounds show the source
parity word is Stopped throughout its bitlength window, enabling the landed
stopped-word lemmas on that prefix, feeding
`OneFamilyChainEndToEnd.StepOnS` toward `noDivergentOrbit`.
The route statement itself is not proved here.
Proof idea credited to the jtsonis Agent-chat steer on this part
(dry-run check 60a0e3aca3b749428fd8ceae4ca27c65, ok sorry-free);
this is an independently written equivalent source.
-/

namespace Ray0StoppedSuffixBounds

/-- Core suffix slope bound: the two exact integer hypotheses combine to
`2^(h+6+t) ≤ 3^(h+5+j)`. -/
theorem suffix_stopped_bound {h w t j : ℕ}
    (hA : 8 * 2 ^ t ≤ w) (hB : 8 * 2 ^ h * w ≤ 243 * 3 ^ h) :
    2 ^ (h + 6 + t) ≤ 3 ^ (h + 5 + j) := by
  have h1 : 2 ^ (h + 6 + t) ≤ 8 * 2 ^ h * w := by
    have hmul := Nat.mul_le_mul_left (8 * 2 ^ h) hA
    have heq : 8 * 2 ^ h * (8 * 2 ^ t) = 2 ^ (h + 6 + t) := by
      rw [pow_add, pow_add]; ring
    rw [heq] at hmul
    exact hmul
  have h2 : (243 : ℕ) * 3 ^ h = 3 ^ (h + 5) := by
    rw [pow_add]; norm_num; ring
  have h3 : 3 ^ (h + 5) ≤ 3 ^ (h + 5 + j) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 ^ (h + 6 + t) ≤ 8 * 2 ^ h * w := h1
    _ ≤ 243 * 3 ^ h := hB
    _ = 3 ^ (h + 5) := h2
    _ ≤ 3 ^ (h + 5 + j) := h3

/-- The size hypothesis `t + 4 ≤ Nat.size w` (with `w > 0`) gives
`8 * 2 ^ t ≤ w`. -/
theorem eight_mul_pow_le_of_size {w t : ℕ} (hw : 0 < w)
    (hsize : t + 4 ≤ Nat.size w) : 8 * 2 ^ t ≤ w := by
  by_contra hlt
  push_neg at hlt
  have hlt' : w < 2 ^ (t + 3) := by
    have : (8 : ℕ) * 2 ^ t = 2 ^ (t + 3) := by rw [pow_add]; norm_num; ring
    omega
  have := Nat.size_le.mpr hlt'
  omega

/-- Forced-prefix exponents: `e_r = 0, 1, 2` for `r = 0, 1, 2` and
`e_r = r + 1` for `r ≥ 3`. -/
def forcedPrefixPosition (r : ℕ) : ℕ :=
  if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 2 else r + 1

/-- Every forced-prefix position satisfies `2^(e_r) ≤ 3^r`. -/
theorem forced_prefix_stopped (r : ℕ) :
    2 ^ forcedPrefixPosition r ≤ 3 ^ r := by
  unfold forcedPrefixPosition
  by_cases h0 : r = 0
  · simp [h0]
  by_cases h1 : r = 1
  · simp [h0, h1]
  by_cases h2 : r = 2
  · simp [h0, h1, h2]
  · simp only [h0, h1, h2, if_false]
    have hr : 3 ≤ r := by omega
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
    have hbase : (2 : ℕ) ^ 4 ≤ 3 ^ 3 := by norm_num
    have hstep : (2 : ℕ) ^ k ≤ 3 ^ k :=
      Nat.pow_le_pow_left (by norm_num) k
    have hmul := Nat.mul_le_mul hstep hbase
    have e1 : (2 : ℕ) ^ (k + 3 + 1) = 2 ^ k * 2 ^ 4 := by
      rw [show k + 3 + 1 = k + 4 by omega, pow_add]
    have e2 : (3 : ℕ) ^ (k + 3) = 3 ^ k * 3 ^ 3 := by rw [pow_add]
    rw [e1, e2]
    exact hmul

end Ray0StoppedSuffixBounds
