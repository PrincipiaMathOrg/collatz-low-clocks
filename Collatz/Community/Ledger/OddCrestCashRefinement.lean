import Mathlib

/-!
# Additional odd crest and original-cash safe refinement (n-b37190d126), arithmetic core

* `ones_run`: `y = 2^(M−d) s − 1` reaches `X = 3^(M−d) s − 1` by `M − d` odd steps, and the
  upper `Y = 3^M s − 1` satisfies `Y + 1 = 3^d (X + 1)`.
* `succ_growth`, `iter_growth`: `T(x)+1 ≤ 2(x+1)`, hence `T^[n] x + 1 ≤ 2^n (x+1)`.
* `three_pow_le`: `3u ≤ 5c ⇒ 3^u ≤ 2^(u+c)` (from `3^5 < 2^8`), which is `(3/2)^u ≤ 2^c`.
* `receiver_price`: with `d = E + c + 24`, `3u ≤ 5c`, the exact identities give `K(y+1) < B`.
* `lower_label_cash`: `27K(1+2·3^37)+2 < 2^82`.
-/

namespace CollatzConjecture.OddCrestCashRefinement

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

theorem ones_run : ∀ k m, 0 < m → T^[k] (2 ^ k * m - 1) = 3 ^ k * m - 1
  | 0, m, _ => by simp
  | k + 1, m, hm => by
    have hP : 0 < 2 ^ k * m := by positivity
    have h1 : 2 ^ (k + 1) * m - 1 = 2 * (2 ^ k * m) - 1 := by
      rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
    have hT : T (2 ^ (k + 1) * m - 1) = 2 ^ k * (3 * m) - 1 := by
      rw [h1, show 2 ^ k * (3 * m) = 3 * (2 ^ k * m) by ring]
      unfold T
      generalize 2 ^ k * m = P at hP ⊢
      split_ifs <;> omega
    rw [Function.iterate_succ_apply, hT, ones_run k (3 * m) (by omega)]
    congr 1
    ring

/-- The upper crest and the receiver crest: `3^M s = 3^d (3^(M−d) s)`. -/
theorem upper_eq (s M d : ℕ) (hd : d ≤ M) : 3 ^ M * s = 3 ^ d * (3 ^ (M - d) * s) := by
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hd]

/-- One shortcut step at most doubles `x + 1`. -/
theorem succ_growth (x : ℕ) : T x + 1 ≤ 2 * (x + 1) := by
  unfold T; split_ifs <;> omega

theorem iter_growth : ∀ n x, T^[n] x + 1 ≤ 2 ^ n * (x + 1)
  | 0, x => by simp
  | n + 1, x => by
    rw [Function.iterate_succ_apply', pow_succ]
    calc T (T^[n] x) + 1 ≤ 2 * (T^[n] x + 1) := succ_growth _
      _ ≤ 2 * (2 ^ n * (x + 1)) := Nat.mul_le_mul_left 2 (iter_growth n x)
      _ = 2 ^ n * 2 * (x + 1) := by ring

/-- `(3/2)^u ≤ 2^c` whenever `3u ≤ 5c`, in the form `3^u ≤ 2^(u+c)`. -/
theorem three_pow_le {u c : ℕ} (h : 3 * u ≤ 5 * c) : 3 ^ u ≤ 2 ^ (u + c) := by
  have h1 : (3 ^ u) ^ 5 ≤ (2 ^ (u + c)) ^ 5 := by
    rw [← pow_mul, ← pow_mul, mul_comm u 5, pow_mul]
    calc (3 ^ 5) ^ u ≤ (2 ^ 8) ^ u := Nat.pow_le_pow_left (by norm_num) u
      _ = 2 ^ (8 * u) := by rw [← pow_mul]
      _ ≤ 2 ^ ((u + c) * 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1

/-- The uniform receiver price. Hypotheses: `y + 1 = (A + βz + 1)/2^d` with
`A + βz + 1 ≤ 2^E (C+1)` (by `iter_growth`), `C + 1 ≤ 9 (3/2)^u f`, `f ≤ 2B`,
and `d = E + c + 24` with `3u ≤ 5c` (so `c ≥ ⌈3u/5⌉`). Then `K (y+1) < B`. -/
theorem receiver_price {y B f C E u c : ℕ} (hB : 0 < B)
    (hy : 2 ^ (E + c + 24) * (y + 1) ≤ 2 ^ E * (C + 1))
    (hC : 2 ^ u * (C + 1) ≤ 9 * 3 ^ u * f) (hf : f ≤ 2 * B) (hc : 3 * u ≤ 5 * c) :
    196609 * (y + 1) < B := by
  have h3 := three_pow_le hc
  have key : 2 ^ (E + u + c) * (2 ^ 24 * (y + 1)) ≤ 2 ^ (E + u + c) * (18 * B) :=
    calc 2 ^ (E + u + c) * (2 ^ 24 * (y + 1)) = 2 ^ u * (2 ^ (E + c + 24) * (y + 1)) := by
          ring
      _ ≤ 2 ^ u * (2 ^ E * (C + 1)) := Nat.mul_le_mul_left _ hy
      _ = 2 ^ E * (2 ^ u * (C + 1)) := by ring
      _ ≤ 2 ^ E * (9 * 3 ^ u * f) := Nat.mul_le_mul_left _ hC
      _ ≤ 2 ^ E * (9 * 2 ^ (u + c) * (2 * B)) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 9 h3) hf
      _ = 2 ^ (E + u + c) * (18 * B) := by ring
  have h2 := Nat.le_of_mul_le_mul_left key (by positivity)
  rw [show (2 : ℕ) ^ 24 = 16777216 by norm_num] at h2
  omega

/-- The numeric facts `18K < 2^24` and `3^5 < 2^8`. -/
theorem numeric : 18 * 196609 < 2 ^ 24 ∧ 3 ^ 5 < 2 ^ 8 := by norm_num

/-- The lower ordinary label's strict cash bound. -/
theorem lower_label_cash : 27 * 196609 * (1 + 2 * 3 ^ 37) + 2 < 2 ^ 82 := by norm_num

end CollatzConjecture.OddCrestCashRefinement
