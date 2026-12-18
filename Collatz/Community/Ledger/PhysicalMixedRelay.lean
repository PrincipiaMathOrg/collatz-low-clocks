import Mathlib

/-!
# Physical mixed relay at two fixed crest heights (n-195c56ed7b), arithmetic core

From the endpoint `X` after `O^o H^b`, the remaining word `O^N H O^L H` is exact:
if `X + 1 = 2^N w` and `3^N w + 1 = 2^(L+1) r_c` with `r_c` odd, then
`T^[(L+1)+(N+1)] X = W = (3^L r_c − 1)/2`, and every letter has the stated parity.
`w₀_odd` gives the oddness of `r_c` from the `w₀` congruence modulo `2^(L+2)`.
`helper_price`: `4 < X/B < 27/4` (with the `−1/2` margin) gives `B/2 < c < B` for
`c = (4X+2)/27`.
-/

namespace CollatzConjecture.PhysicalMixedRelay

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

/-- The mixed contact word `O^N H O^L H` from `X`. -/
theorem mixed_word {X w r N L : ℕ} (hw : 0 < w) (hX : X + 1 = 2 ^ N * w)
    (hr : 3 ^ N * w + 1 = 2 ^ (L + 1) * r) (hodd : r % 2 = 1) :
    T^[(L + 1) + (N + 1)] X = (3 ^ L * r - 1) / 2 := by
  have hX' : X = 2 ^ N * w - 1 := by omega
  have hr0 : 0 < r := by omega
  have s1 : T^[N] X = 3 ^ N * w - 1 := by rw [hX']; exact ones_run N w hw
  have hr' : 3 ^ N * w + 1 = 2 * (2 ^ L * r) := by rw [hr, pow_succ]; ring
  have s2 : T (3 ^ N * w - 1) = 2 ^ L * r - 1 := by
    unfold T
    generalize 2 ^ L * r = P at hr' ⊢
    generalize 3 ^ N * w = Q at hr' ⊢
    split_ifs <;> omega
  have s3 : T^[L] (2 ^ L * r - 1) = 3 ^ L * r - 1 := ones_run L r hr0
  have hodd3 : (3 ^ L * r) % 2 = 1 :=
    Nat.odd_iff.mp (((show Odd 3 from ⟨1, rfl⟩).pow).mul (Nat.odd_iff.mpr hodd))
  have s4 : T (3 ^ L * r - 1) = (3 ^ L * r - 1) / 2 := by
    unfold T
    generalize 3 ^ L * r = Q at hodd3 ⊢
    split_ifs <;> omega
  rw [Function.iterate_add_apply, Function.iterate_succ_apply', Function.iterate_succ_apply',
    s1, s2, s3, s4]

/-- The `O^N` letters of the mixed word are odd steps. -/
theorem first_run_odd {X w N : ℕ} (hw : 0 < w) (hX : X + 1 = 2 ^ N * w) {i : ℕ} (hi : i < N) :
    T^[i] X % 2 = 1 := by
  have hX' : X = 2 ^ i * (2 ^ (N - i) * w) - 1 := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi.le]; omega
  rw [hX', ones_run i _ (by positivity)]
  obtain ⟨j, hj⟩ : ∃ j, N - i = j + 1 := ⟨N - i - 1, by omega⟩
  rw [hj, pow_succ]
  have hpos : 0 < 3 ^ i * (2 ^ j * w) := by positivity
  have : 3 ^ i * (2 ^ j * 2 * w) = 2 * (3 ^ i * (2 ^ j * w)) := by ring
  rw [this]
  omega

/-- The `w₀` congruence: `3^N w + 1 = 2^(L+1) + 2^(L+2) t` makes `r_c = 1 + 2t` odd. -/
theorem w0_odd {N L w t : ℕ} (h : 3 ^ N * w + 1 = 2 ^ (L + 1) + 2 ^ (L + 2) * t) :
    3 ^ N * w + 1 = 2 ^ (L + 1) * (1 + 2 * t) ∧ (1 + 2 * t) % 2 = 1 := by
  refine ⟨?_, by omega⟩
  rw [h]; ring

/-- Strict original price: `4B < X < (27/4)B − 1/2` gives `B/2 < c < B` for `c = (4X+2)/27`. -/
theorem helper_price (X B : ℚ) (hlo : 4 * B < X) (hhi : X < 27 / 4 * B - 1 / 2) (hB : 0 < B) :
    B / 2 < (4 * X + 2) / 27 ∧ (4 * X + 2) / 27 < B := by
  constructor <;> linarith

end CollatzConjecture.PhysicalMixedRelay
