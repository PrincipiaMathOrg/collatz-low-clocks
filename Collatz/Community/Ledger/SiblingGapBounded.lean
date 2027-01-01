import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingExactRangeFarOpposite
import Collatz.Community.Ledger.SiblingExactRangeCorrected

/- Sibling gap hypotheses for bounded a (lean-f successor prep).
   Hpos/Hneg of n-8ffd431b28 verified for 2 <= a <= 16 off the
   exceptions: for fixed a the worst t is the extremal one with
   2^t just above (Hpos) resp. just below (Hneg) 3^a, checked exactly.
   Hence full_range needs Hpos/Hneg only for a >= 17.
   Absorption NOT asserted; SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.SiblingGapBounded

open SiblingClockParametric

theorem hpos_of_le16 {a t : ℕ} (ha2 : 2 ≤ a) (ha16 : a ≤ 16)
    (ha : a ∉ ({3, 5} : Finset ℕ)) (hlt : (3 : ℤ) ^ a < (2 : ℤ) ^ t) :
    5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a := by
  interval_cases a <;> simp_all
  · -- a = 2, t >= 4
    have ht : 4 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 8 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 3 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (16 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 4, t >= 7
    have ht : 7 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 64 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 6 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (128 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 6, t >= 10
    have ht : 10 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 512 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 9 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (1024 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 7, t >= 12
    have ht : 12 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 2048 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 11 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (4096 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 8, t >= 13
    have ht : 13 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 4096 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 12 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (8192 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 9, t >= 15
    have ht : 15 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 16384 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 14 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (32768 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 10, t >= 16
    have ht : 16 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 32768 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 15 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (65536 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 11, t >= 18
    have ht : 18 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 131072 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 17 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (262144 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 12, t >= 20
    have ht : 20 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 524288 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 19 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (1048576 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 13, t >= 21
    have ht : 21 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 1048576 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 20 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (2097152 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 14, t >= 23
    have ht : 23 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 4194304 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 22 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (8388608 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 15, t >= 24
    have ht : 24 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 8388608 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 23 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (16777216 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 16, t >= 26
    have ht : 26 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 33554432 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 25 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (67108864 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]

theorem hneg_of_le16 {a t : ℕ} (ha2 : 2 ≤ a) (ha16 : a ≤ 16)
    (ha : a ∉ ({2, 3, 4} : Finset ℕ)) (hlt : (2 : ℤ) ^ t < (3 : ℤ) ^ a) :
    13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a := by
  interval_cases a <;> simp_all
  · -- a = 5, t <= 7
    have ht : t ≤ 7 := by
      by_contra hcon
      push_neg at hcon
      have hge : (256 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 8 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 128 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 6, t <= 9
    have ht : t ≤ 9 := by
      by_contra hcon
      push_neg at hcon
      have hge : (1024 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 10 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 512 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 7, t <= 11
    have ht : t ≤ 11 := by
      by_contra hcon
      push_neg at hcon
      have hge : (4096 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 12 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 2048 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 8, t <= 12
    have ht : t ≤ 12 := by
      by_contra hcon
      push_neg at hcon
      have hge : (8192 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 13 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 4096 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 9, t <= 14
    have ht : t ≤ 14 := by
      by_contra hcon
      push_neg at hcon
      have hge : (32768 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 15 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 16384 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 10, t <= 15
    have ht : t ≤ 15 := by
      by_contra hcon
      push_neg at hcon
      have hge : (65536 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 16 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 32768 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 11, t <= 17
    have ht : t ≤ 17 := by
      by_contra hcon
      push_neg at hcon
      have hge : (262144 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 18 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 131072 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 12, t <= 19
    have ht : t ≤ 19 := by
      by_contra hcon
      push_neg at hcon
      have hge : (1048576 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 20 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 524288 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 13, t <= 20
    have ht : t ≤ 20 := by
      by_contra hcon
      push_neg at hcon
      have hge : (2097152 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 21 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 1048576 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 14, t <= 22
    have ht : t ≤ 22 := by
      by_contra hcon
      push_neg at hcon
      have hge : (8388608 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 23 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 4194304 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 15, t <= 23
    have ht : t ≤ 23 := by
      by_contra hcon
      push_neg at hcon
      have hge : (16777216 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 24 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 8388608 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 16, t <= 25
    have ht : t ≤ 25 := by
      by_contra hcon
      push_neg at hcon
      have hge : (67108864 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 26 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 33554432 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]


theorem full_range_a17 {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hHpos17 : ∀ a t : ℕ, 17 ≤ a → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg17 : ∀ a t : ℕ, 17 ≤ a → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  apply SiblingExactRangeCorrected.full_range_corrected hP htup
  · intro a t ha2 ha hlt
    by_cases ha16 : a ≤ 16
    · exact hpos_of_le16 ha2 ha16 ha hlt
    · exact hHpos17 a t (by omega) ha hlt
  · intro a t ha2 ha hlt
    by_cases ha16 : a ≤ 16
    · exact hneg_of_le16 ha2 ha16 ha hlt
    · exact hHneg17 a t (by omega) ha hlt

end Collatz.Community.Ledger.SiblingGapBounded
