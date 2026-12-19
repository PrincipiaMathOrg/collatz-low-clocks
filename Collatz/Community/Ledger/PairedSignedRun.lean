import Collatz.Community.Ledger.PairedSignedReturns

/-!
# Signed returns along a run of `7 mod 8` indices

For an odd index `r ≡ 7 (mod 8)` the sign change `K r` is analysed in
`PairedSignedReturns` by peeling `n = (r - 1)/2` to `(2n - 1)/3` while `n ≡ 2 (mod 3)`.
Each peel replaces `r + 1` by `(2/3)(r + 1)`. So when `3^e` divides `r + 1`, a sign change
at `r` gives an odd discrepancy at some `j` with `3j + 1 ≤ (2/3)^e (r + 1)` (`peel_bound`,
`smaller_peeled`).

Consequently a run index `r + 1 = 9^k s` with `k ≥ 1` keeps its exact sign when it returns,
as long as `8^k s ≤ T + 1` for the least odd discrepancy `T`. In that case the peeled
discrepancy would lie below `4^k s ≤ T/2^k` (`run_propagate`, and `label_run_propagate` for a
predicate). This is the remark at the end of anton's note n-6dc2866827: indices
`r_i + 1 = (9/8)^i (T + 1)` keep the sign far beyond `4T`.
-/

namespace CollatzConjecture.PairedSignedRun

open PairedSignedReturns

variable {f : ℕ → ℤ}

/-- Peeling `e` times when `3^e` divides `2n + 2`. -/
theorem peel_bound (i : Inv f) (e : ℕ) : ∀ n s, n % 4 = 3 → 2 * n + 2 = 3 ^ e * s →
    f (2 * n + 1) - f n ≠ 0 → ∃ j, j % 2 = 1 ∧ 3 * j + 1 ≤ 2 ^ e * s ∧ X f j ≠ 0 := by
  induction e with
  | zero =>
    intro n s hn hs hk
    rw [← k_seven i hn] at hk
    obtain ⟨j, hj, h3, -, hx⟩ := smaller i (by omega) hk
    exact ⟨j, hj, by simp at hs ⊢; omega, hx⟩
  | succ e ih =>
    intro n s hn hs hk
    rw [show 3 ^ (e + 1) * s = 3 * (3 ^ e * s) by ring] at hs
    have h12 : n % 12 = 11 := by omega
    rw [peel_step i h12] at hk
    obtain ⟨j, hj, hb, hx⟩ := ih ((2 * n - 1) / 3) (2 * s) (by omega)
      (by rw [show 3 ^ e * (2 * s) = 2 * (3 ^ e * s) by ring]; omega) hk
    exact ⟨j, hj, by rw [show 2 ^ (e + 1) * s = 2 ^ e * (2 * s) by ring]; exact hb, hx⟩

/-- A sign change at `r ≡ 7 (mod 8)` with `r + 1 = 3^e s` gives an odd discrepancy at `j`
with `3j + 1 ≤ 2^e s`. -/
theorem smaller_peeled (i : Inv f) {r e s : ℕ} (hr : r % 8 = 7) (hs : r + 1 = 3 ^ e * s)
    (hk : K f r ≠ 0) : ∃ j, j % 2 = 1 ∧ 3 * j + 1 ≤ 2 ^ e * s ∧ X f j ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = 2 * n + 1 := ⟨r / 2, by omega⟩
  rw [k_seven i (by omega)] at hk
  exact peel_bound i e n s (by omega) (by omega) hk

/-- Along a run `r + 1 = 9^k s` with `8^k s ≤ T + 1` and `k ≥ 1`, the return keeps the exact
sign below the least odd discrepancy `T`. -/
theorem run_propagate (i : Inv f) {r h z a F T k s : ℕ} (c : Data r h z a F)
    (least : ∀ j, j % 2 = 1 → j < T → X f j = 0) (hr : r % 8 = 7)
    (hs : r + 1 = 9 ^ k * s) (hT : 8 ^ k * s ≤ T + 1) (hk : 1 ≤ k) : X f F = X f r := by
  by_cases hK : K f r = 0
  · rw [transfer i c, hK, zero_add]
  · have hs' : r + 1 = 3 ^ (2 * k) * s := by rw [hs, pow_mul]; norm_num
    obtain ⟨j, hj, hb, hx⟩ := smaller_peeled i hr hs' hK
    have spos : 0 < s := by
      rcases Nat.eq_zero_or_pos s with e | e
      · rw [e, mul_zero] at hs
        omega
      · exact e
    have p48 : 4 ^ k < 8 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
    have q : 2 ^ (2 * k) * s < 8 ^ k * s := by
      rw [pow_mul]
      norm_num
      exact Nat.mul_lt_mul_of_pos_right p48 spos
    exact absurd (least j hj (by omega)) hx

/-- Predicate form of `run_propagate`. -/
theorem label_run_propagate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {r h z a F T k s : ℕ} (c : Data r h z a F)
    (least : ∀ j, j % 2 = 1 → j < T → (P j ↔ P (9 * j + 2))) (hr : r % 8 = 7)
    (hs : r + 1 = 9 ^ k * s) (hT : 8 ^ k * s ≤ T + 1) (hk : 1 ≤ k) :
    (P F ↔ P r) ∧ (P (9 * F + 2) ↔ P (9 * r + 2)) := by
  have i := ind_inv inv
  have least' : ∀ j, j % 2 = 1 → j < T → X (ind P) j = 0 := by
    intro j hj hjT
    by_contra p
    exact (ind_x.mp p) (least j hj hjT)
  have e := run_propagate i c least' hr hs hT hk
  have up : P (9 * F + 2) ↔ P (9 * r + 2) := ind_eq.mp (c.upper i).symm
  refine ⟨?_, up⟩
  unfold X at e
  have u := c.upper i
  have : ind P F = ind P r := by linarith
  exact ind_eq.mp this

#print axioms peel_bound
#print axioms smaller_peeled
#print axioms run_propagate
#print axioms label_run_propagate

end CollatzConjecture.PairedSignedRun
