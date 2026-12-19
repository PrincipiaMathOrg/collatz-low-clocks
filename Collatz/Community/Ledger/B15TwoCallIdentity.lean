import Collatz.Ledger.MixedResiduesMore

/-!
# B15 two-call identity (n-5aee5868d9)

For `t = 28 + 64j`, `S = 182834 + 524288t`, `D = 8S + 2`, `B = 36S + 10 = 6582034 + 18874368t`,
with `A = 706205 + 3^13 j` and `H = 19067501 + 3^16 j`, the arm pairs are
`S` at clock 25: `(A, H)`; `D` at clock 28: `(A, H-3)`; `B` at clock 27: `(H, H-3)`.
Hence `Q P B ↔ (Q P S ↔ Q P D)` for every shortcut-invariant `P`, where
`Q P b := P b ↔ P (9b-1)` (as `WalletFiveEqualRank.Q`).
-/

namespace CollatzConjecture.B15TwoCallIdentity

open CollatzConjecture

/-- `WalletFiveEqualRank.Q`, verbatim. -/
abbrev Q (P : ℕ → Prop) (b : ℕ) := P b ↔ P (9*b-1)

theorem nine_sub (A X : ℕ) (hA : 1 ≤ A) (c : ℕ) :
    9 * (A + 2 ^ c * X) - 1 = (9 * A - 1) + 2 ^ c * (9 * X) := by
  rw [show 2 ^ c * (9 * X) = 9 * (2 ^ c * X) by ring]
  generalize 2 ^ c * X = Y
  omega

def S (j : ℕ) : ℕ := 182834 + 524288 * (28 + 64 * j)
def D (j : ℕ) : ℕ := 8 * S j + 2
def B (j : ℕ) : ℕ := 36 * S j + 10

theorem B_header (j : ℕ) : B j = 6582034 + 18874368 * (28 + 64 * j) := by
  unfold B S; ring

theorem S_eq (j : ℕ) : S j = 14862898 + 2 ^ 25 * j := by unfold S; ring
theorem D_eq (j : ℕ) : D j = 118903186 + 2 ^ 28 * j := by unfold D S; ring
theorem B_eq (j : ℕ) : B j = 535064338 + 2 ^ 27 * (9 * j) := by unfold B S; ring

theorem bS : shortcutStep^[25] 14862898 = 706205 := by decide +kernel
theorem b9S : shortcutStep^[25] (9 * 14862898 - 1) = 19067501 := by decide +kernel
theorem bD : shortcutStep^[28] 118903186 = 706205 := by decide +kernel
theorem b9D : shortcutStep^[28] (9 * 118903186 - 1) = 19067498 := by decide +kernel
theorem bB : shortcutStep^[27] 535064338 = 19067501 := by decide +kernel
theorem b9B : shortcutStep^[27] (9 * 535064338 - 1) = 19067498 := by decide +kernel
theorem sS : shortcutSlope 25 14862898 = 3 ^ 13 := by decide +kernel
theorem s9S : shortcutSlope 25 (9 * 14862898 - 1) = 3 ^ 14 := by decide +kernel
theorem sD : shortcutSlope 28 118903186 = 3 ^ 13 := by decide +kernel
theorem s9D : shortcutSlope 28 (9 * 118903186 - 1) = 3 ^ 14 := by decide +kernel
theorem sB : shortcutSlope 27 535064338 = 3 ^ 14 := by decide +kernel
theorem s9B : shortcutSlope 27 (9 * 535064338 - 1) = 3 ^ 12 := by decide +kernel

theorem armS (j : ℕ) : shortcutStep^[25] (S j) = 706205 + 3 ^ 13 * j := by
  rw [S_eq, shortcutIterate_add_pow, bS, sS]
theorem arm9S (j : ℕ) : shortcutStep^[25] (9 * S j - 1) = 19067501 + 3 ^ 16 * j := by
  rw [S_eq, nine_sub _ _ (by norm_num), shortcutIterate_add_pow, b9S, s9S]; ring
theorem armD (j : ℕ) : shortcutStep^[28] (D j) = 706205 + 3 ^ 13 * j := by
  rw [D_eq, shortcutIterate_add_pow, bD, sD]
theorem arm9D (j : ℕ) : shortcutStep^[28] (9 * D j - 1) = 19067498 + 3 ^ 16 * j := by
  rw [D_eq, nine_sub _ _ (by norm_num), shortcutIterate_add_pow, b9D, s9D]; ring
theorem armB (j : ℕ) : shortcutStep^[27] (B j) = 19067501 + 3 ^ 16 * j := by
  rw [B_eq, shortcutIterate_add_pow, bB, sB]; ring
theorem arm9B (j : ℕ) : shortcutStep^[27] (9 * B j - 1) = 19067498 + 3 ^ 16 * j := by
  rw [B_eq, nine_sub _ _ (by norm_num), shortcutIterate_add_pow, b9B, s9B]; ring

theorem iterate_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (hp n).trans (ih _)

/-- The two-call identity. -/
theorem two_call {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    Q P (B j) ↔ (Q P (S j) ↔ Q P (D j)) := by
  unfold Q
  rw [iterate_iff hp 27 (B j), iterate_iff hp 27 (9 * B j - 1), iterate_iff hp 25 (S j),
    iterate_iff hp 25 (9 * S j - 1), iterate_iff hp 28 (D j), iterate_iff hp 28 (9 * D j - 1),
    armB, arm9B, armS, arm9S, armD, arm9D]
  tauto

end CollatzConjecture.B15TwoCallIdentity
