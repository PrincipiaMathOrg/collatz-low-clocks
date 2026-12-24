import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric

/-!
# Sibling opposite case: `D ≤ 45` closed by `(Hneg)` alone

Abstract, hypothesis-only. In the near sibling-clock setting
(`SiblingClockParametric.SiblingClockTuple`, `P ≥ 8`, `p = P`), with
`a = h + 2 + d`, `D = 3^a - 2^(P+m-q) > 0`, opposite sign
`w > w⁺(P) = (19·2^(P-3) + 229) / 13` (natural division), and
`w * D = -u - B < 2^d` where `u = 2^(P-q)`, the gap hypothesis

  `(Hneg)  ∀ a t, a ∉ {2,3,4} → 2^t < 3^a → 272 * 3^a < 45 * (3^a - 2^t) * 2^a`

alone forces `D > 45`. Hence with the size bound `D ≤ 5` the opposite
case is impossible, with no `D ∈ {1,5}` classification. The threshold
45 is sharp for this argument: at `a = 5`, `D = 46` satisfies the
`(Hneg)` inequality arithmetically.

No Step/S-membership claim; the clock-to-Step bridge is unproved.
-/

namespace SiblingOppositeHneg

/-- The `(Hneg)` gap hypothesis, as an explicit hypothesis (never an axiom). -/
def Hneg : Prop :=
  ∀ a t : ℕ, a ∉ ({2, 3, 4} : Finset ℕ) → (2 : ℤ) ^ t < 3 ^ a →
    272 * (3 : ℤ) ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a

/-- Sharpness arithmetic: at `a = 5` the `(Hneg)` bound does not exclude
`D = 46`, since `272 * 3^5 < 45 * 46 * 2^5`. -/
theorem sharp_46 : 272 * (3 : ℤ) ^ 5 < 45 * 46 * 2 ^ 5 := by norm_num

/-- Opposite near case: `(Hneg)` alone forces `D = 3^a - 2^(P+m-q) > 45`. -/
theorem opposite_D_gt_45
    (P h m d p q : ℕ) (B w : ℤ) (a : ℕ)
    (_htuple : SiblingClockParametric.SiblingClockTuple P h m d p q B w)
    (hP : 8 ≤ P) (_hp : p = P) (ha : a = h + 2 + d)
    (hDpos : 0 < (3 : ℤ) ^ a - 2 ^ (P + m - q))
    (hw : (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) < w)
    (_hwD : w * ((3 : ℤ) ^ a - 2 ^ (P + m - q)) = -((2 ^ (P - q) : ℕ) : ℤ) - B)
    (hwDlt : w * ((3 : ℤ) ^ a - 2 ^ (P + m - q)) < 2 ^ d)
    (hneg : Hneg) :
    45 < (3 : ℤ) ^ a - 2 ^ (P + m - q) := by
  -- `w ≥ 65`: at `P ≥ 8`, `w⁺(P) ≥ (19·32 + 229)/13 = 837/13 ≥ 64`.
  have hpow : 32 ≤ 2 ^ (P - 3) := by
    calc 32 = 2 ^ 5 := by norm_num
    _ ≤ 2 ^ (P - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwplus : 64 ≤ (19 * 2 ^ (P - 3) + 229) / 13 := by omega
  have hw65 : (65 : ℤ) ≤ w := by
    have : (64 : ℤ) ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
      exact_mod_cast hwplus
    linarith
  by_contra hle
  push Not at hle
  -- hle : 3^a - 2^(P+m-q) ≤ 45
  by_cases ha5 : 5 ≤ a
  · -- Large `a`: `(Hneg)` gives `(3/2)^a < 45·45/272 < (3/2)^5 ≤ (3/2)^a`.
    have hlt : (2 : ℤ) ^ (P + m - q) < 3 ^ a := by linarith
    have hmem : a ∉ ({2, 3, 4} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hH := hneg a (P + m - q) hmem hlt
    have h2a : (0 : ℤ) < 2 ^ a := by positivity
    have hbound : 45 * ((3 : ℤ) ^ a - 2 ^ (P + m - q)) * 2 ^ a ≤ 2025 * 2 ^ a := by
      have h1 : 45 * ((3 : ℤ) ^ a - 2 ^ (P + m - q)) ≤ 45 * 45 :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      calc 45 * ((3 : ℤ) ^ a - 2 ^ (P + m - q)) * 2 ^ a
          ≤ (45 * 45) * 2 ^ a := mul_le_mul_of_nonneg_right h1 h2a.le
      _ = 2025 * 2 ^ a := by ring
    -- `243 * 2^a ≤ 32 * 3^a` for `a ≥ 5`, i.e. `(3/2)^5 ≤ (3/2)^a`.
    obtain ⟨k, rfl⟩ : ∃ k, a = 5 + k := ⟨a - 5, by omega⟩
    have hXY : (2 : ℤ) ^ k ≤ 3 ^ k := by
      exact_mod_cast Nat.pow_le_pow_left (by norm_num) k
    have hratio : 243 * (2 : ℤ) ^ (5 + k) ≤ 32 * 3 ^ (5 + k) := by
      rw [pow_add, pow_add]
      norm_num
      linarith
    -- 272·3^a < 2025·2^a and 243·2^a ≤ 32·3^a give
    -- 66096·2^a = 272·243·2^a ≤ 8704·3^a < 64800·2^a, impossible.
    have h2ak : (0 : ℤ) < 2 ^ (5 + k) := by positivity
    linarith
  · -- Small `a ≤ 4`: then `d ≤ 2`, so `w * D < 2^d ≤ 4`, but `w ≥ 65`, `D ≥ 1`.
    have hd : d ≤ 2 := by omega
    have h2d : (2 : ℤ) ^ d ≤ 4 := by
      calc (2 : ℤ) ^ d ≤ 2 ^ 2 :=
            pow_le_pow_right₀ (by norm_num) hd
      _ = 4 := by norm_num
    have hD1 : (1 : ℤ) ≤ (3 : ℤ) ^ a - 2 ^ (P + m - q) := by linarith
    have hge : (65 : ℤ) ≤ w * ((3 : ℤ) ^ a - 2 ^ (P + m - q)) := by
      calc (65 : ℤ) = 65 * 1 := by ring
      _ ≤ w * ((3 : ℤ) ^ a - 2 ^ (P + m - q)) :=
            mul_le_mul hw65 hD1 (by norm_num) (by linarith)
    linarith

/-- Corollary: with the size bound `D ≤ 5`, the opposite case is impossible
under `(Hneg)` alone — no `D ∈ {1,5}` classification needed. -/
theorem opposite_impossible_of_D_le_5
    (P h m d p q : ℕ) (B w : ℤ) (a : ℕ)
    (htuple : SiblingClockParametric.SiblingClockTuple P h m d p q B w)
    (hP : 8 ≤ P) (hp : p = P) (ha : a = h + 2 + d)
    (hDpos : 0 < (3 : ℤ) ^ a - 2 ^ (P + m - q))
    (hD5 : (3 : ℤ) ^ a - 2 ^ (P + m - q) ≤ 5)
    (hw : (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) < w)
    (hwD : w * ((3 : ℤ) ^ a - 2 ^ (P + m - q)) = -((2 ^ (P - q) : ℕ) : ℤ) - B)
    (hwDlt : w * ((3 : ℤ) ^ a - 2 ^ (P + m - q)) < 2 ^ d)
    (hneg : Hneg) :
    False := by
  have h45 := opposite_D_gt_45 P h m d p q B w a htuple hP hp ha hDpos hw hwD hwDlt hneg
  linarith

end SiblingOppositeHneg
