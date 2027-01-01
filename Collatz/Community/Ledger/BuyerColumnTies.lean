import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.ShortcutLabel

/-!
# Four column ties at a point with `3X - 1 = 2^b C`

Let `P` be a label of `shortcutStep` (`∀ n, P n ↔ P (shortcutStep n)`), and let
`3X - 1 = 2^b C` with `6 ≤ b`. Write `L h = 2^h C - 1`. Short parity words give

* `S^5 (X - 5) = S (L (b-4))`,
* `S^5 (2X - 5) = S (L (b-3))`,
* `S^2 (3X - 5) = L (b-2)`,
* `S^3 (6X - 5) = S (L (b-1))`,

so `P` takes the same value at `aX - 5` and at `L (b - c)` for `(a, c) = (1,4), (2,3), (3,2), (6,1)`.
Put `K = 2^(b-6) C`; then `K = 3a+2` and `X = 64a + 43` for some `a`.

S46 use (note n-ab66a4b43a). At the original reversed buyer `q = 8^j u` with `j ≥ 1`,
`PowerPairedPropagation.buyer_twenty` pays `aX - 5` for `a ≤ 6` (`8 ∣ q`), where
`X = buyerX j u`. Then `column_block` pays `L h` for `b - 4 ≤ h < b`. If the column of `C` has
two failed heights `k+1` and `k+2` (FirstColumn with `C = toll t`, its Loss and `Exit.free`),
`column_gap` gives `b ≤ k + 1 ∨ k + 7 ≤ b`; in particular `b ≠ k + 5`.
-/

namespace CollatzConjecture.BuyerColumnTies

open CollatzConjecture

private theorem stE (n m : ℕ) (h : n % 2 = 0) (e : n = 2 * m) : shortcutStep n = m := by
  rw [shortcutStep_of_mod_two_eq_zero h]
  omega

private theorem stO (n m : ℕ) (h : n % 2 = 1) (e : 3 * n + 1 = 2 * m) : shortcutStep n = m := by
  rw [shortcutStep_of_mod_two_eq_one h]
  omega

/-- The parameter form: `3X - 1 = 2^b C`, `6 ≤ b`, `0 < X` give `a` with
`2^(b-6) C = 3a + 2` and `X = 64a + 43`. -/
theorem param {X b C : ℕ} (hc : 3 * X - 1 = 2 ^ b * C) (hb : 6 ≤ b) (hX : 0 < X) :
    ∃ a, 2 ^ (b - 6) * C = 3 * a + 2 ∧ X = 64 * a + 43 := by
  have e : 2 ^ b * C = 64 * (2 ^ (b - 6) * C) := by
    rw [← mul_assoc, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add, show 6 + (b - 6) = b by omega]
  rw [e] at hc
  refine ⟨2 ^ (b - 6) * C / 3, ?_, ?_⟩ <;> omega

/-- The four short words, in the parameter `a`. -/
theorem words (a : ℕ) :
    shortcutStep^[5] (64 * a + 38) = shortcutStep^[1] (12 * a + 7) ∧
    shortcutStep^[5] (128 * a + 81) = shortcutStep^[1] (24 * a + 15) ∧
    shortcutStep^[2] (192 * a + 124) = 48 * a + 31 ∧
    shortcutStep^[3] (384 * a + 253) = shortcutStep^[1] (96 * a + 63) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [stE (64 * a + 38) (32 * a + 19) (by omega) (by omega),
      stO (32 * a + 19) (48 * a + 29) (by omega) (by omega),
      stO (48 * a + 29) (72 * a + 44) (by omega) (by omega),
      stE (72 * a + 44) (36 * a + 22) (by omega) (by omega),
      stE (36 * a + 22) (18 * a + 11) (by omega) (by omega),
      stO (12 * a + 7) (18 * a + 11) (by omega) (by omega)]
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [stO (128 * a + 81) (192 * a + 122) (by omega) (by omega),
      stE (192 * a + 122) (96 * a + 61) (by omega) (by omega),
      stO (96 * a + 61) (144 * a + 92) (by omega) (by omega),
      stE (144 * a + 92) (72 * a + 46) (by omega) (by omega),
      stE (72 * a + 46) (36 * a + 23) (by omega) (by omega),
      stO (24 * a + 15) (36 * a + 23) (by omega) (by omega)]
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [stE (192 * a + 124) (96 * a + 62) (by omega) (by omega),
      stE (96 * a + 62) (48 * a + 31) (by omega) (by omega)]
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [stO (384 * a + 253) (576 * a + 380) (by omega) (by omega),
      stE (576 * a + 380) (288 * a + 190) (by omega) (by omega),
      stE (288 * a + 190) (144 * a + 95) (by omega) (by omega),
      stO (96 * a + 63) (144 * a + 95) (by omega) (by omega)]

/-- **The four ties.** A label of `shortcutStep` agrees at `aX - 5` and at the column value
`2^(b-c) C - 1` for `(a, c) = (1,4), (2,3), (3,2), (6,1)`. -/
theorem ties {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {X b C : ℕ}
    (hc : 3 * X - 1 = 2 ^ b * C) (hb : 6 ≤ b) (hX : 0 < X) :
    (P (X - 5) ↔ P (2 ^ (b - 4) * C - 1)) ∧ (P (2 * X - 5) ↔ P (2 ^ (b - 3) * C - 1)) ∧
      (P (3 * X - 5) ↔ P (2 ^ (b - 2) * C - 1)) ∧
      (P (6 * X - 5) ↔ P (2 ^ (b - 1) * C - 1)) := by
  obtain ⟨a, hK, rfl⟩ := param hc hb hX
  have p : ∀ c, c ≤ 6 → 2 ^ (b - c) * C = 2 ^ (6 - c) * (3 * a + 2) := by
    intro c hc6
    rw [← hK, ← mul_assoc, ← pow_add, show 6 - c + (b - 6) = b - c by omega]
  have p4 : 2 ^ (b - 4) * C = 4 * (3 * a + 2) := p 4 (by omega)
  have p3 : 2 ^ (b - 3) * C = 8 * (3 * a + 2) := p 3 (by omega)
  have p2 : 2 ^ (b - 2) * C = 16 * (3 * a + 2) := p 2 (by omega)
  have p1 : 2 ^ (b - 1) * C = 32 * (3 * a + 2) := p 1 (by omega)
  rw [p4, p3, p2, p1]
  obtain ⟨w1, w2, w3, w6⟩ := words a
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert shortcutLabel_of_meet inv w1 using 2 <;> omega
  · convert shortcutLabel_of_meet inv w2 using 2 <;> omega
  · convert shortcutLabel_of_iterate_eq inv w3 using 2 <;> omega
  · convert shortcutLabel_of_meet inv w6 using 2 <;> omega

/-- **Four paid heights.** If `aX - 5` is paid for `a = 1, 2, 3, 6`, the column of `C` is paid at
every height `h` with `b - 4 ≤ h < b`. -/
theorem column_block {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {X b C : ℕ}
    (hc : 3 * X - 1 = 2 ^ b * C) (hb : 6 ≤ b) (hX : 0 < X)
    (p1 : P (X - 5)) (p2 : P (2 * X - 5)) (p3 : P (3 * X - 5)) (p6 : P (6 * X - 5))
    {h : ℕ} (lo : b - 4 ≤ h) (hi : h < b) : P (2 ^ h * C - 1) := by
  obtain ⟨t1, t2, t3, t6⟩ := ties inv hc hb hX
  rcases (show h = b - 4 ∨ h = b - 3 ∨ h = b - 2 ∨ h = b - 1 by omega) with e | e | e | e <;>
    subst e
  · exact t1.mp p1
  · exact t2.mp p2
  · exact t3.mp p3
  · exact t6.mp p6

/-- **The gap.** With the four payments, two failed column heights `k+1` and `k+2` force
`b ≤ k + 1` or `k + 7 ≤ b`. -/
theorem column_gap {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {X b C k : ℕ}
    (hc : 3 * X - 1 = 2 ^ b * C) (hb : 6 ≤ b) (hX : 0 < X)
    (p1 : P (X - 5)) (p2 : P (2 * X - 5)) (p3 : P (3 * X - 5)) (p6 : P (6 * X - 5))
    (f1 : ¬P (2 ^ (k + 1) * C - 1)) (f2 : ¬P (2 ^ (k + 2) * C - 1)) :
    b ≤ k + 1 ∨ k + 7 ≤ b := by
  by_contra hne
  by_cases e : b - 4 ≤ k + 1
  · exact f1 (column_block inv hc hb hX p1 p2 p3 p6 e (by omega))
  · exact f2 (column_block inv hc hb hX p1 p2 p3 p6 (by omega) (by omega))

/-- In particular `b ≠ k + 5`. -/
theorem ne_k_add_five {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {X b C k : ℕ}
    (hc : 3 * X - 1 = 2 ^ b * C) (hb : 6 ≤ b) (hX : 0 < X)
    (p1 : P (X - 5)) (p2 : P (2 * X - 5)) (p3 : P (3 * X - 5)) (p6 : P (6 * X - 5))
    (f1 : ¬P (2 ^ (k + 1) * C - 1)) (f2 : ¬P (2 ^ (k + 2) * C - 1)) : b ≠ k + 5 := by
  rcases column_gap inv hc hb hX p1 p2 p3 p6 f1 f2 with e | e <;> omega

end CollatzConjecture.BuyerColumnTies

#print axioms CollatzConjecture.BuyerColumnTies.param
#print axioms CollatzConjecture.BuyerColumnTies.words
#print axioms CollatzConjecture.BuyerColumnTies.ties
#print axioms CollatzConjecture.BuyerColumnTies.column_block
#print axioms CollatzConjecture.BuyerColumnTies.column_gap
#print axioms CollatzConjecture.BuyerColumnTies.ne_k_add_five
