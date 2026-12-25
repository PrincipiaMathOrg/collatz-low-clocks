import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingGap49to64

/- Sibling gap hypotheses 65 <= a <= 80 (lean-f successor prep).
   Extremal-t exact bounds, same pattern as SiblingGapBounded.
   Absorption NOT asserted; SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.SiblingGap65to80

open SiblingClockParametric


theorem hpos_65_80 {a t : ℕ} (ha65 : 65 ≤ a) (ha80 : a ≤ 80)
    (hlt : (3 : ℤ) ^ a < (2 : ℤ) ^ t) :
    5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a := by
  interval_cases a <;> simp_all
  · -- a = 65, t >= 104
    have ht : 104 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 10141204801825835211973625643008 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 103 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (20282409603651670423947251286016 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 66, t >= 105
    have ht : 105 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 20282409603651670423947251286016 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 104 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (40564819207303340847894502572032 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 67, t >= 107
    have ht : 107 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 81129638414606681695789005144064 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 106 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (162259276829213363391578010288128 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 68, t >= 108
    have ht : 108 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 162259276829213363391578010288128 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 107 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (324518553658426726783156020576256 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 69, t >= 110
    have ht : 110 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 649037107316853453566312041152512 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 109 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (1298074214633706907132624082305024 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 70, t >= 111
    have ht : 111 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 1298074214633706907132624082305024 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 110 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (2596148429267413814265248164610048 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 71, t >= 113
    have ht : 113 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 5192296858534827628530496329220096 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 112 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (10384593717069655257060992658440192 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 72, t >= 115
    have ht : 115 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 20769187434139310514121985316880384 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 114 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (41538374868278621028243970633760768 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 73, t >= 116
    have ht : 116 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 41538374868278621028243970633760768 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 115 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (83076749736557242056487941267521536 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 74, t >= 118
    have ht : 118 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 166153499473114484112975882535043072 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 117 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (332306998946228968225951765070086144 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 75, t >= 119
    have ht : 119 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 332306998946228968225951765070086144 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 118 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (664613997892457936451903530140172288 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 76, t >= 121
    have ht : 121 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 1329227995784915872903807060280344576 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 120 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (2658455991569831745807614120560689152 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 77, t >= 123
    have ht : 123 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 5316911983139663491615228241121378304 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 122 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (10633823966279326983230456482242756608 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 78, t >= 124
    have ht : 124 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 10633823966279326983230456482242756608 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 123 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (21267647932558653966460912964485513216 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 79, t >= 126
    have ht : 126 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 42535295865117307932921825928971026432 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 125 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (85070591730234615865843651857942052864 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 80, t >= 127
    have ht : 127 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 85070591730234615865843651857942052864 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 126 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (170141183460469231731687303715884105728 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]

theorem hneg_65_80 {a t : ℕ} (ha65 : 65 ≤ a) (ha80 : a ≤ 80)
    (hlt : (2 : ℤ) ^ t < (3 : ℤ) ^ a) :
    13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a := by
  interval_cases a <;> simp_all
  · -- a = 65, t <= 103
    have ht : t ≤ 103 := by
      by_contra hcon
      push_neg at hcon
      have hge : (20282409603651670423947251286016 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 104 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 10141204801825835211973625643008 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 66, t <= 104
    have ht : t ≤ 104 := by
      by_contra hcon
      push_neg at hcon
      have hge : (40564819207303340847894502572032 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 105 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 20282409603651670423947251286016 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 67, t <= 106
    have ht : t ≤ 106 := by
      by_contra hcon
      push_neg at hcon
      have hge : (162259276829213363391578010288128 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 107 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 81129638414606681695789005144064 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 68, t <= 107
    have ht : t ≤ 107 := by
      by_contra hcon
      push_neg at hcon
      have hge : (324518553658426726783156020576256 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 108 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 162259276829213363391578010288128 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 69, t <= 109
    have ht : t ≤ 109 := by
      by_contra hcon
      push_neg at hcon
      have hge : (1298074214633706907132624082305024 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 110 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 649037107316853453566312041152512 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 70, t <= 110
    have ht : t ≤ 110 := by
      by_contra hcon
      push_neg at hcon
      have hge : (2596148429267413814265248164610048 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 111 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 1298074214633706907132624082305024 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 71, t <= 112
    have ht : t ≤ 112 := by
      by_contra hcon
      push_neg at hcon
      have hge : (10384593717069655257060992658440192 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 113 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 5192296858534827628530496329220096 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 72, t <= 114
    have ht : t ≤ 114 := by
      by_contra hcon
      push_neg at hcon
      have hge : (41538374868278621028243970633760768 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 115 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 20769187434139310514121985316880384 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 73, t <= 115
    have ht : t ≤ 115 := by
      by_contra hcon
      push_neg at hcon
      have hge : (83076749736557242056487941267521536 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 116 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 41538374868278621028243970633760768 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 74, t <= 117
    have ht : t ≤ 117 := by
      by_contra hcon
      push_neg at hcon
      have hge : (332306998946228968225951765070086144 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 118 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 166153499473114484112975882535043072 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 75, t <= 118
    have ht : t ≤ 118 := by
      by_contra hcon
      push_neg at hcon
      have hge : (664613997892457936451903530140172288 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 119 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 332306998946228968225951765070086144 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 76, t <= 120
    have ht : t ≤ 120 := by
      by_contra hcon
      push_neg at hcon
      have hge : (2658455991569831745807614120560689152 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 121 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 1329227995784915872903807060280344576 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 77, t <= 122
    have ht : t ≤ 122 := by
      by_contra hcon
      push_neg at hcon
      have hge : (10633823966279326983230456482242756608 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 123 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 5316911983139663491615228241121378304 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 78, t <= 123
    have ht : t ≤ 123 := by
      by_contra hcon
      push_neg at hcon
      have hge : (21267647932558653966460912964485513216 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 124 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 10633823966279326983230456482242756608 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 79, t <= 125
    have ht : t ≤ 125 := by
      by_contra hcon
      push_neg at hcon
      have hge : (85070591730234615865843651857942052864 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 126 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 42535295865117307932921825928971026432 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 80, t <= 126
    have ht : t ≤ 126 := by
      by_contra hcon
      push_neg at hcon
      have hge : (170141183460469231731687303715884105728 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 127 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 85070591730234615865843651857942052864 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]

theorem full_range_a81 {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hHpos81 : ∀ a t : ℕ, 81 ≤ a → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg81 : ∀ a t : ℕ, 81 ≤ a → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  apply SiblingGap49to64.full_range_a65 hP htup
  · intro a t ha65 ha hlt
    by_cases ha80 : a ≤ 80
    · exact hpos_65_80 ha65 ha80 hlt
    · exact hHpos81 a t (by omega) ha hlt
  · intro a t ha65 ha hlt
    by_cases ha80 : a ≤ 80
    · exact hneg_65_80 ha65 ha80 hlt
    · exact hHneg81 a t (by omega) ha hlt

end Collatz.Community.Ledger.SiblingGap65to80
