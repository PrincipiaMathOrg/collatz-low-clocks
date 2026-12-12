import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # The −8 lower arm pays at the original wallet (the `−5` cycle tower)

For every `B ≡ 10 (mod 16)` the lower arm `B` merges with `(B − 2)/2`:
writing `B = 10 + 16 j`, `T^4 B = 2 + 3 j = T^3 (4 + 8 j)` (`lower_merge`).

The negative cycle `−5 → −7 → −10 → −5` (3 shortcut steps, 2 odd) gives, over `ℕ`,
`T^3 (8 s − 5) = 9 s − 5` for `s ≥ 1` (`lap`), hence `T^(3k) (8^k t − 5) = 9^k t − 5` (`laps`).
If `B + 8 = 2 · 9^k · t`, then `(B − 2)/2 = 9^k t − 5`, so for every shortcut-invariant `P`

  `P B ↔ P (8^k t − 5)`                                                     (`lower_iff`),

a word whose clock `3k + 3` grows with the ternary depth of `B + 8`. In terms of the 3-adic shadow
(the word evaluated at `B = −8`): `(B − 2)/2 = m − 5` with `m = (B+8)/2 ≡ 0 (mod 3^q)`, so the lower arm
sits 3-adically on the `−5` cycle, and every backward lap multiplies by `8/9` at the price of two trits.

At `k = 98`: `196609 · 8^98 < 2 · 9^98` (ratio `0.9542`; it fails at `k = 97`), so
`0 < 8^98 t − 5` and `196609 · (8^98 t − 5) ≤ B` (`wallet`). Hence for every `B ≡ 10 (mod 16)` with
`3^196 ∣ B + 8`, the labels of the original wallet `{x : 196609 x ≤ B}` give `P B ↔ P 1`
(`lower_pays`), with no comparison at any parent; and `OneFamilyBoundedRank.Step` at such a parent
reduces exactly to the upper arm (`q_iff_upper`).

Part m-f3191c395625 (−8 family; second worker, opus). -/

namespace CollatzConjecture.MinusEightLowerArmWallet
open Function

theorem sc (n : ℕ) : shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold shortcutStep
  simp only [Nat.even_iff]

/-- `P` is constant along any stretch of the shortcut orbit. -/
theorem label_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    ∀ x, P x ↔ P (shortcutStep^[n] x) := by
  induction n with
  | zero => intro x; exact Iff.rfl
  | succ n ih => intro x; rw [iterate_succ_apply]; exact (hp x).trans (ih _)

/-- `B = 10 + 16 j` and `(B − 2)/2 = 4 + 8 j` meet at `2 + 3 j`. -/
theorem lower_merge (j : ℕ) :
    shortcutStep^[4] (10 + 16 * j) = shortcutStep^[3] (4 + 8 * j) := by
  have h1 : shortcutStep (10 + 16 * j) = 5 + 8 * j := by rw [sc]; split <;> omega
  have h2 : shortcutStep (5 + 8 * j) = 8 + 12 * j := by rw [sc]; split <;> omega
  have h3 : shortcutStep (8 + 12 * j) = 4 + 6 * j := by rw [sc]; split <;> omega
  have h4 : shortcutStep (4 + 6 * j) = 2 + 3 * j := by rw [sc]; split <;> omega
  have g1 : shortcutStep (4 + 8 * j) = 2 + 4 * j := by rw [sc]; split <;> omega
  have g2 : shortcutStep (2 + 4 * j) = 1 + 2 * j := by rw [sc]; split <;> omega
  have g3 : shortcutStep (1 + 2 * j) = 2 + 3 * j := by rw [sc]; split <;> omega
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (10 + 16 * j)))) =
    shortcutStep (shortcutStep (shortcutStep (4 + 8 * j)))
  rw [h1, h2, h3, h4, g1, g2, g3]

/-- One backward lap of the `−5` cycle, read forward: `8 s − 5 → 12 s − 7 → 18 s − 10 → 9 s − 5`. -/
theorem lap (s : ℕ) (hs : 1 ≤ s) : shortcutStep^[3] (8 * s - 5) = 9 * s - 5 := by
  have a1 : shortcutStep (8 * s - 5) = 12 * s - 7 := by rw [sc]; split <;> omega
  have a2 : shortcutStep (12 * s - 7) = 18 * s - 10 := by rw [sc]; split <;> omega
  have a3 : shortcutStep (18 * s - 10) = 9 * s - 5 := by rw [sc]; split <;> omega
  show shortcutStep (shortcutStep (shortcutStep (8 * s - 5))) = 9 * s - 5
  rw [a1, a2, a3]

/-- `k` laps: `T^(3k) (8^k t − 5) = 9^k t − 5` for every `t ≥ 1`. -/
theorem laps (k : ℕ) : ∀ t, 1 ≤ t → shortcutStep^[3 * k] (8 ^ k * t - 5) = 9 ^ k * t - 5 := by
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    have e : 3 * (k + 1) = 3 * k + 3 := by ring
    rw [e, iterate_add_apply]
    have hpos : 1 ≤ 8 ^ k * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e2 : 8 ^ (k + 1) * t = 8 * (8 ^ k * t) := by ring
    rw [e2, lap _ hpos]
    have e3 : 9 * (8 ^ k * t) = 8 ^ k * (9 * t) := by ring
    rw [e3, ih _ (by omega)]
    congr 1
    ring

/-- **Variable-clock lower arm.** If `B ≡ 10 (mod 16)` and `B + 8 = 2 · 9^k · t`, then
`P B ↔ P (8^k t − 5)` for every shortcut-invariant `P` (no comparison used). -/
theorem lower_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B k t : ℕ)
    (h16 : B % 16 = 10) (ht : 1 ≤ t) (hB : B + 8 = 2 * (9 ^ k * t)) :
    P B ↔ P (8 ^ k * t - 5) := by
  obtain ⟨j, rfl⟩ : ∃ j, B = 10 + 16 * j := ⟨B / 16, by omega⟩
  have hm : 9 ^ k * t - 5 = 4 + 8 * j := by
    generalize 9 ^ k * t = M at hB ⊢
    omega
  have h1 := label_iter hp 4 (10 + 16 * j)
  rw [lower_merge j] at h1
  have h2 := label_iter hp 3 (4 + 8 * j)
  have h3 := label_iter hp (3 * k) (8 ^ k * t - 5)
  rw [laps k t ht, hm] at h3
  exact h1.trans (h2.symm.trans h3.symm)

theorem wallet_const : 196609 * 8 ^ 98 < 2 * 9 ^ 98 := by norm_num

/-- At `k = 98` the endpoint is a positive point of the original wallet. -/
theorem wallet (B t : ℕ) (ht : 1 ≤ t) (hB : B + 8 = 2 * (9 ^ 98 * t)) :
    0 < 8 ^ 98 * t - 5 ∧ 196609 * (8 ^ 98 * t - 5) ≤ B := by
  have c := wallet_const
  have b : 5 < 8 ^ 98 := by norm_num
  generalize 8 ^ 98 = A at c b ⊢
  generalize 9 ^ 98 = C at c hB
  have h1 : 196609 * (A * t) ≤ 2 * (C * t) := by
    calc 196609 * (A * t) = (196609 * A) * t := by ring
      _ ≤ (2 * C) * t := Nat.mul_le_mul_right t c.le
      _ = 2 * (C * t) := by ring
  have h2 : A ≤ A * t := Nat.le_mul_of_pos_right _ ht
  generalize A * t = X at h1 h2 ⊢
  generalize C * t = Y at h1 hB
  constructor <;> omega

/-- `3^196 ∣ B + 8` with `B` even puts `B + 8` in the form `2 · 9^98 · t`. -/
theorem shape (B : ℕ) (h16 : B % 16 = 10) (h3 : 3 ^ 196 ∣ B + 8) :
    ∃ t, 1 ≤ t ∧ B + 8 = 2 * (9 ^ 98 * t) := by
  have e : (3 : ℕ) ^ 196 = 9 ^ 98 := by norm_num
  have odd9 : 9 ^ 98 % 2 = 1 := by norm_num
  rw [e] at h3
  obtain ⟨c, hc⟩ := h3
  generalize 9 ^ 98 = A at hc odd9 ⊢
  have hev : (A * c) % 2 = 0 := by rw [← hc]; omega
  rw [Nat.mul_mod, odd9, one_mul, Nat.mod_mod] at hev
  obtain ⟨t, rfl⟩ : ∃ t, c = 2 * t := ⟨c / 2, by omega⟩
  refine ⟨t, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp only [Nat.mul_zero] at hc; omega
    · exact h
  · rw [hc]; ring

/-- **The −8 lower arm pays at the original wallet** for every `B ≡ 10 (mod 16)` with
`3^196 ∣ B + 8`. -/
theorem lower_pays {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B : ℕ)
    (h16 : B % 16 = 10) (h3 : 3 ^ 196 ∣ B + 8)
    (wal : ∀ x, 0 < x → 196609 * x ≤ B → (P x ↔ P 1)) : P B ↔ P 1 := by
  obtain ⟨t, ht, hB⟩ := shape B h16 h3
  obtain ⟨pos, bd⟩ := wallet B t ht hB
  exact (lower_iff hp B 98 t h16 ht hB).trans (wal _ pos bd)

/-- On such a parent the comparison `P B ↔ P (9B − 1)` is exactly the upper-arm label. -/
theorem q_iff_upper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B : ℕ)
    (h16 : B % 16 = 10) (h3 : 3 ^ 196 ∣ B + 8)
    (wal : ∀ x, 0 < x → 196609 * x ≤ B → (P x ↔ P 1)) :
    (P B ↔ P (9 * B - 1)) ↔ (P (9 * B - 1) ↔ P 1) := by
  have h := lower_pays hp B h16 h3 wal
  constructor
  · intro hq; exact hq.symm.trans h
  · intro hu; exact h.trans hu.symm

end CollatzConjecture.MinusEightLowerArmWallet
