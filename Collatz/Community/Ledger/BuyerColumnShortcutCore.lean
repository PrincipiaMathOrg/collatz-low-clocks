import Collatz.Ledger.MixedResiduesMore

/-!
# Buyer column block: the four shortcut identities

For the shortcut map `S n = n/2` (n even), `(3n+1)/2` (n odd)
(`CollatzConjecture.shortcutStep`), let `X` satisfy `3X - 1 = 2^b C` with `b ≥ 6`.
Then `X = 64k + 43` for some `k`, and with `C' = 2^(b-6) C = 3k + 2`:

* `S^5 (X - 5)  = S (2^(b-4) C - 1)`  (both `18k + 11`),
* `S^5 (2X - 5) = S (2^(b-3) C - 1)`  (both `36k + 23`),
* `S^2 (3X - 5) = 2^(b-2) C - 1`      (both `48k + 31`),
* `S^3 (6X - 5) = S (2^(b-1) C - 1)`  (both `144k + 95`).

So for any shortcut-invariant `P`, the values `P (aX - 5)` for `a = 1, 2, 3, 6` transfer to
the four column heights `P (2^(b-4) C - 1)`, …, `P (2^(b-1) C - 1)` (`column_block`).

Only `C > 0` is needed (no parity of `C`); `C = 0, X = 0` shows `C > 0` cannot be dropped. This is the arithmetic core of the S46 Gap B part
"Buyer column block L(b-4..b-1) paid": composed with
`PowerPairedPropagation.buyer_twenty` (which gives `s.P (a * buyerX j u - 5)` for
`a ≤ 6` when `8 ∣ q`) and `d.frame.inv`, it yields `buyer_column_block`.
-/

namespace CollatzConjecture.BuyerColumnShortcutCore

open CollatzConjecture

theorem S_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp [shortcutStep, Nat.even_iff.mpr h]

theorem S_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

/-- `3X - 1 = 2^b C`, `b ≥ 6` forces `X = 64k + 43` and `2^(b-6) C = 3k + 2`. -/
theorem shape {X b C : ℕ} (hb : 6 ≤ b) (hc : 3 * X - 1 = 2 ^ b * C) (hC : 0 < C) :
    ∃ k, X = 64 * k + 43 ∧ 2 ^ (b - 6) * C = 3 * k + 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 6 := ⟨b - 6, by omega⟩
  rw [show r + 6 - 6 = r by omega]
  rw [pow_add, show (2:ℕ)^6 = 64 by norm_num] at hc
  have h' : 3 * X - 1 = 64 * (2 ^ r * C) := by rw [hc]; ring
  have hN : 0 < 2 ^ r * C := by positivity
  generalize 2 ^ r * C = N at h' hN ⊢
  refine ⟨X / 64, by omega, by omega⟩

theorem pow_sub_mul {b C : ℕ} (hb : 6 ≤ b) (r : ℕ) (hr : r ≤ 6) :
    2 ^ (b - r) * C = 2 ^ (6 - r) * (2 ^ (b - 6) * C) := by
  rw [← mul_assoc, ← pow_add, show 6 - r + (b - 6) = b - r by omega]

theorem id1 {X b C : ℕ} (hb : 6 ≤ b) (hc : 3 * X - 1 = 2 ^ b * C) (hC : 0 < C) :
    shortcutStep^[5] (X - 5) = shortcutStep (2 ^ (b - 4) * C - 1) := by
  obtain ⟨k, hX, hN⟩ := shape hb hc hC
  rw [pow_sub_mul hb 4 (by norm_num), hN, hX]
  have e0 : 64 * k + 43 - 5 = 64 * k + 38 := by omega
  have e1 : shortcutStep (64 * k + 38) = 32 * k + 19 := by rw [S_even (by omega)]; omega
  have e2 : shortcutStep (32 * k + 19) = 48 * k + 29 := by rw [S_odd (by omega)]; omega
  have e3 : shortcutStep (48 * k + 29) = 72 * k + 44 := by rw [S_odd (by omega)]; omega
  have e4 : shortcutStep (72 * k + 44) = 36 * k + 22 := by rw [S_even (by omega)]; omega
  have e5 : shortcutStep (36 * k + 22) = 18 * k + 11 := by rw [S_even (by omega)]; omega
  have r0 : 2 ^ (6 - 4) * (3 * k + 2) - 1 = 12 * k + 7 := by norm_num; omega
  have r1 : shortcutStep (12 * k + 7) = 18 * k + 11 := by rw [S_odd (by omega)]; omega
  rw [e0, r0, r1]
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id]
  rw [e1, e2, e3, e4, e5]

theorem id2 {X b C : ℕ} (hb : 6 ≤ b) (hc : 3 * X - 1 = 2 ^ b * C) (hC : 0 < C) :
    shortcutStep^[5] (2 * X - 5) = shortcutStep (2 ^ (b - 3) * C - 1) := by
  obtain ⟨k, hX, hN⟩ := shape hb hc hC
  rw [pow_sub_mul hb 3 (by norm_num), hN, hX]
  have e0 : 2 * (64 * k + 43) - 5 = 128 * k + 81 := by omega
  have e1 : shortcutStep (128 * k + 81) = 192 * k + 122 := by rw [S_odd (by omega)]; omega
  have e2 : shortcutStep (192 * k + 122) = 96 * k + 61 := by rw [S_even (by omega)]; omega
  have e3 : shortcutStep (96 * k + 61) = 144 * k + 92 := by rw [S_odd (by omega)]; omega
  have e4 : shortcutStep (144 * k + 92) = 72 * k + 46 := by rw [S_even (by omega)]; omega
  have e5 : shortcutStep (72 * k + 46) = 36 * k + 23 := by rw [S_even (by omega)]; omega
  have r0 : 2 ^ (6 - 3) * (3 * k + 2) - 1 = 24 * k + 15 := by norm_num; omega
  have r1 : shortcutStep (24 * k + 15) = 36 * k + 23 := by rw [S_odd (by omega)]; omega
  rw [e0, r0, r1]
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id]
  rw [e1, e2, e3, e4, e5]

theorem id3 {X b C : ℕ} (hb : 6 ≤ b) (hc : 3 * X - 1 = 2 ^ b * C) (hC : 0 < C) :
    shortcutStep^[2] (3 * X - 5) = 2 ^ (b - 2) * C - 1 := by
  obtain ⟨k, hX, hN⟩ := shape hb hc hC
  rw [pow_sub_mul hb 2 (by norm_num), hN, hX]
  have e0 : 3 * (64 * k + 43) - 5 = 192 * k + 124 := by omega
  have e1 : shortcutStep (192 * k + 124) = 96 * k + 62 := by rw [S_even (by omega)]; omega
  have e2 : shortcutStep (96 * k + 62) = 48 * k + 31 := by rw [S_even (by omega)]; omega
  have r0 : 2 ^ (6 - 2) * (3 * k + 2) - 1 = 48 * k + 31 := by norm_num; omega
  rw [e0, r0]
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id]
  rw [e1, e2]

theorem id6 {X b C : ℕ} (hb : 6 ≤ b) (hc : 3 * X - 1 = 2 ^ b * C) (hC : 0 < C) :
    shortcutStep^[3] (6 * X - 5) = shortcutStep (2 ^ (b - 1) * C - 1) := by
  obtain ⟨k, hX, hN⟩ := shape hb hc hC
  rw [pow_sub_mul hb 1 (by norm_num), hN, hX]
  have e0 : 6 * (64 * k + 43) - 5 = 384 * k + 253 := by omega
  have e1 : shortcutStep (384 * k + 253) = 576 * k + 380 := by rw [S_odd (by omega)]; omega
  have e2 : shortcutStep (576 * k + 380) = 288 * k + 190 := by rw [S_even (by omega)]; omega
  have e3 : shortcutStep (288 * k + 190) = 144 * k + 95 := by rw [S_even (by omega)]; omega
  have r0 : 2 ^ (6 - 1) * (3 * k + 2) - 1 = 96 * k + 63 := by norm_num; omega
  have r1 : shortcutStep (96 * k + 63) = 144 * k + 95 := by rw [S_odd (by omega)]; omega
  rw [e0, r0, r1]
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id]
  rw [e1, e2, e3]

theorem inv_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ) :
    P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, ← ih]; exact inv n

/-- **Column block.** For a shortcut-invariant `P`, the four values `P (aX - 5)`,
`a ∈ {1,2,3,6}`, give `P` at the four column heights `2^(b-4)C-1, …, 2^(b-1)C-1`. -/
theorem column_block {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {X b C : ℕ} (hb : 6 ≤ b) (hc : 3 * X - 1 = 2 ^ b * C) (hC : 0 < C)
    (h1 : P (X - 5)) (h2 : P (2 * X - 5)) (h3 : P (3 * X - 5)) (h6 : P (6 * X - 5)) :
    P (2 ^ (b - 4) * C - 1) ∧ P (2 ^ (b - 3) * C - 1) ∧
      P (2 ^ (b - 2) * C - 1) ∧ P (2 ^ (b - 1) * C - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inv, ← id1 hb hc hC, ← inv_iterate inv]; exact h1
  · rw [inv, ← id2 hb hc hC, ← inv_iterate inv]; exact h2
  · rw [← id3 hb hc hC, ← inv_iterate inv]; exact h3
  · rw [inv, ← id6 hb hc hC, ← inv_iterate inv]; exact h6

/-- The same statement in the "for every `a ∈ {1,2,3,6}`" form used by
`PowerPairedPropagation.buyer_twenty`, where `1 * X - 5` appears as `1 * X - 5`. -/
theorem column_block_of_twenty {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {X b C : ℕ} (hb : 6 ≤ b) (hc : 3 * X - 1 = 2 ^ b * C) (hC : 0 < C)
    (h : ∀ a, 0 < a → a ≤ 6 → P (a * X - 5)) :
    P (2 ^ (b - 4) * C - 1) ∧ P (2 ^ (b - 3) * C - 1) ∧
      P (2 ^ (b - 2) * C - 1) ∧ P (2 ^ (b - 1) * C - 1) := by
  have h1 := h 1 (by norm_num) (by norm_num)
  rw [one_mul] at h1
  exact column_block inv hb hc hC h1 (h 2 (by norm_num) (by norm_num))
    (h 3 (by norm_num) (by norm_num)) (h 6 (by norm_num) (by norm_num))

end CollatzConjecture.BuyerColumnShortcutCore
