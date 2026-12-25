import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingGap33to48

/- Sibling gap hypotheses 49 <= a <= 64 (lean-f successor prep).
   Extremal-t exact bounds, same pattern as SiblingGapBounded.
   Absorption NOT asserted; SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.SiblingGap49to64

open SiblingClockParametric


theorem hpos_49_64 {a t : ℕ} (ha49 : 49 ≤ a) (ha64 : a ≤ 64)
    (hlt : (3 : ℤ) ^ a < (2 : ℤ) ^ t) :
    5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a := by
  interval_cases a <;> simp_all
  · -- a = 49, t >= 78
    have ht : 78 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 151115727451828646838272 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 77 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (302231454903657293676544 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 50, t >= 80
    have ht : 80 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 604462909807314587353088 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 79 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (1208925819614629174706176 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 51, t >= 81
    have ht : 81 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 1208925819614629174706176 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 80 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (2417851639229258349412352 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 52, t >= 83
    have ht : 83 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 4835703278458516698824704 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 82 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (9671406556917033397649408 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 53, t >= 85
    have ht : 85 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 19342813113834066795298816 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 84 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (38685626227668133590597632 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 54, t >= 86
    have ht : 86 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 38685626227668133590597632 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 85 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (77371252455336267181195264 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 55, t >= 88
    have ht : 88 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 154742504910672534362390528 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 87 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (309485009821345068724781056 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 56, t >= 89
    have ht : 89 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 309485009821345068724781056 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 88 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (618970019642690137449562112 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 57, t >= 91
    have ht : 91 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 1237940039285380274899124224 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 90 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (2475880078570760549798248448 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 58, t >= 92
    have ht : 92 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 2475880078570760549798248448 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 91 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (4951760157141521099596496896 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 59, t >= 94
    have ht : 94 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 9903520314283042199192993792 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 93 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (19807040628566084398385987584 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 60, t >= 96
    have ht : 96 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 39614081257132168796771975168 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 95 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (79228162514264337593543950336 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 61, t >= 97
    have ht : 97 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 79228162514264337593543950336 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 96 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (158456325028528675187087900672 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 62, t >= 99
    have ht : 99 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 316912650057057350374175801344 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 98 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (633825300114114700748351602688 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 63, t >= 100
    have ht : 100 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 633825300114114700748351602688 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 99 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (1267650600228229401496703205376 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 64, t >= 102
    have ht : 102 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 2535301200456458802993406410752 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 101 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (5070602400912917605986812821504 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]

theorem hneg_49_64 {a t : ℕ} (ha49 : 49 ≤ a) (ha64 : a ≤ 64)
    (hlt : (2 : ℤ) ^ t < (3 : ℤ) ^ a) :
    13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a := by
  interval_cases a <;> simp_all
  · -- a = 49, t <= 77
    have ht : t ≤ 77 := by
      by_contra hcon
      push_neg at hcon
      have hge : (302231454903657293676544 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 78 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 151115727451828646838272 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 50, t <= 79
    have ht : t ≤ 79 := by
      by_contra hcon
      push_neg at hcon
      have hge : (1208925819614629174706176 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 80 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 604462909807314587353088 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 51, t <= 80
    have ht : t ≤ 80 := by
      by_contra hcon
      push_neg at hcon
      have hge : (2417851639229258349412352 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 81 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 1208925819614629174706176 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 52, t <= 82
    have ht : t ≤ 82 := by
      by_contra hcon
      push_neg at hcon
      have hge : (9671406556917033397649408 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 83 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 4835703278458516698824704 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 53, t <= 84
    have ht : t ≤ 84 := by
      by_contra hcon
      push_neg at hcon
      have hge : (38685626227668133590597632 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 85 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 19342813113834066795298816 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 54, t <= 85
    have ht : t ≤ 85 := by
      by_contra hcon
      push_neg at hcon
      have hge : (77371252455336267181195264 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 86 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 38685626227668133590597632 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 55, t <= 87
    have ht : t ≤ 87 := by
      by_contra hcon
      push_neg at hcon
      have hge : (309485009821345068724781056 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 88 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 154742504910672534362390528 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 56, t <= 88
    have ht : t ≤ 88 := by
      by_contra hcon
      push_neg at hcon
      have hge : (618970019642690137449562112 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 89 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 309485009821345068724781056 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 57, t <= 90
    have ht : t ≤ 90 := by
      by_contra hcon
      push_neg at hcon
      have hge : (2475880078570760549798248448 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 91 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 1237940039285380274899124224 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 58, t <= 91
    have ht : t ≤ 91 := by
      by_contra hcon
      push_neg at hcon
      have hge : (4951760157141521099596496896 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 92 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 2475880078570760549798248448 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 59, t <= 93
    have ht : t ≤ 93 := by
      by_contra hcon
      push_neg at hcon
      have hge : (19807040628566084398385987584 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 94 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 9903520314283042199192993792 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 60, t <= 95
    have ht : t ≤ 95 := by
      by_contra hcon
      push_neg at hcon
      have hge : (79228162514264337593543950336 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 96 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 39614081257132168796771975168 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 61, t <= 96
    have ht : t ≤ 96 := by
      by_contra hcon
      push_neg at hcon
      have hge : (158456325028528675187087900672 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 97 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 79228162514264337593543950336 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 62, t <= 98
    have ht : t ≤ 98 := by
      by_contra hcon
      push_neg at hcon
      have hge : (633825300114114700748351602688 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 99 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 316912650057057350374175801344 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 63, t <= 99
    have ht : t ≤ 99 := by
      by_contra hcon
      push_neg at hcon
      have hge : (1267650600228229401496703205376 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 100 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 633825300114114700748351602688 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 64, t <= 101
    have ht : t ≤ 101 := by
      by_contra hcon
      push_neg at hcon
      have hge : (5070602400912917605986812821504 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 102 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 2535301200456458802993406410752 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]

theorem full_range_a65 {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hHpos65 : ∀ a t : ℕ, 65 ≤ a → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg65 : ∀ a t : ℕ, 65 ≤ a → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  apply SiblingGap33to48.full_range_a49 hP htup
  · intro a t ha49 ha hlt
    by_cases ha64 : a ≤ 64
    · exact hpos_49_64 ha49 ha64 hlt
    · exact hHpos65 a t (by omega) ha hlt
  · intro a t ha49 ha hlt
    by_cases ha64 : a ≤ 64
    · exact hneg_49_64 ha49 ha64 hlt
    · exact hHneg65 a t (by omega) ha hlt

end Collatz.Community.Ledger.SiblingGap49to64
