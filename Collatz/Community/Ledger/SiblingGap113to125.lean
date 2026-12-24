import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingGap97to112

/- Sibling gap hypotheses 113 <= a <= 125 (lean-f successor prep).
   Extremal-t exact bounds, same pattern as SiblingGapBounded.
   Absorption NOT asserted; SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.SiblingGap113to125

open SiblingClockParametric


theorem hpos_113_125 {a t : ℕ} (ha113 : 113 ≤ a) (ha125 : a ≤ 125)
    (hlt : (3 : ℤ) ^ a < (2 : ℤ) ^ t) :
    5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a := by
  interval_cases a <;> simp_all
  · -- a = 113, t >= 180
    have ht : 180 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 766247770432944429179173513575154591809369561091801088 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 179 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (1532495540865888858358347027150309183618739122183602176 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 114, t >= 181
    have ht : 181 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 1532495540865888858358347027150309183618739122183602176 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 180 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (3064991081731777716716694054300618367237478244367204352 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 115, t >= 183
    have ht : 183 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 6129982163463555433433388108601236734474956488734408704 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 182 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (12259964326927110866866776217202473468949912977468817408 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 116, t >= 184
    have ht : 184 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 12259964326927110866866776217202473468949912977468817408 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 183 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (24519928653854221733733552434404946937899825954937634816 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 117, t >= 186
    have ht : 186 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 49039857307708443467467104868809893875799651909875269632 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 185 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (98079714615416886934934209737619787751599303819750539264 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 118, t >= 188
    have ht : 188 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 196159429230833773869868419475239575503198607639501078528 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 187 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (392318858461667547739736838950479151006397215279002157056 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 119, t >= 189
    have ht : 189 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 392318858461667547739736838950479151006397215279002157056 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 188 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (784637716923335095479473677900958302012794430558004314112 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 120, t >= 191
    have ht : 191 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 1569275433846670190958947355801916604025588861116008628224 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 190 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (3138550867693340381917894711603833208051177722232017256448 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 121, t >= 192
    have ht : 192 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 3138550867693340381917894711603833208051177722232017256448 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 191 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (6277101735386680763835789423207666416102355444464034512896 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 122, t >= 194
    have ht : 194 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 12554203470773361527671578846415332832204710888928069025792 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 193 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (25108406941546723055343157692830665664409421777856138051584 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 123, t >= 195
    have ht : 195 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 25108406941546723055343157692830665664409421777856138051584 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 194 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (50216813883093446110686315385661331328818843555712276103168 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 124, t >= 197
    have ht : 197 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 100433627766186892221372630771322662657637687111424552206336 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 196 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (200867255532373784442745261542645325315275374222849104412672 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 125, t >= 199
    have ht : 199 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 401734511064747568885490523085290650630550748445698208825344 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 198 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (803469022129495137770981046170581301261101496891396417650688 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]

theorem hneg_113_125 {a t : ℕ} (ha113 : 113 ≤ a) (ha125 : a ≤ 125)
    (hlt : (2 : ℤ) ^ t < (3 : ℤ) ^ a) :
    13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a := by
  interval_cases a <;> simp_all
  · -- a = 113, t <= 179
    have ht : t ≤ 179 := by
      by_contra hcon
      push_neg at hcon
      have hge : (1532495540865888858358347027150309183618739122183602176 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 180 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 766247770432944429179173513575154591809369561091801088 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 114, t <= 180
    have ht : t ≤ 180 := by
      by_contra hcon
      push_neg at hcon
      have hge : (3064991081731777716716694054300618367237478244367204352 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 181 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 1532495540865888858358347027150309183618739122183602176 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 115, t <= 182
    have ht : t ≤ 182 := by
      by_contra hcon
      push_neg at hcon
      have hge : (12259964326927110866866776217202473468949912977468817408 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 183 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 6129982163463555433433388108601236734474956488734408704 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 116, t <= 183
    have ht : t ≤ 183 := by
      by_contra hcon
      push_neg at hcon
      have hge : (24519928653854221733733552434404946937899825954937634816 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 184 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 12259964326927110866866776217202473468949912977468817408 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 117, t <= 185
    have ht : t ≤ 185 := by
      by_contra hcon
      push_neg at hcon
      have hge : (98079714615416886934934209737619787751599303819750539264 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 186 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 49039857307708443467467104868809893875799651909875269632 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 118, t <= 187
    have ht : t ≤ 187 := by
      by_contra hcon
      push_neg at hcon
      have hge : (392318858461667547739736838950479151006397215279002157056 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 188 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 196159429230833773869868419475239575503198607639501078528 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 119, t <= 188
    have ht : t ≤ 188 := by
      by_contra hcon
      push_neg at hcon
      have hge : (784637716923335095479473677900958302012794430558004314112 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 189 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 392318858461667547739736838950479151006397215279002157056 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 120, t <= 190
    have ht : t ≤ 190 := by
      by_contra hcon
      push_neg at hcon
      have hge : (3138550867693340381917894711603833208051177722232017256448 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 191 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 1569275433846670190958947355801916604025588861116008628224 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 121, t <= 191
    have ht : t ≤ 191 := by
      by_contra hcon
      push_neg at hcon
      have hge : (6277101735386680763835789423207666416102355444464034512896 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 192 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 3138550867693340381917894711603833208051177722232017256448 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 122, t <= 193
    have ht : t ≤ 193 := by
      by_contra hcon
      push_neg at hcon
      have hge : (25108406941546723055343157692830665664409421777856138051584 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 194 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 12554203470773361527671578846415332832204710888928069025792 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 123, t <= 194
    have ht : t ≤ 194 := by
      by_contra hcon
      push_neg at hcon
      have hge : (50216813883093446110686315385661331328818843555712276103168 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 195 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 25108406941546723055343157692830665664409421777856138051584 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 124, t <= 196
    have ht : t ≤ 196 := by
      by_contra hcon
      push_neg at hcon
      have hge : (200867255532373784442745261542645325315275374222849104412672 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 197 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 100433627766186892221372630771322662657637687111424552206336 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 125, t <= 198
    have ht : t ≤ 198 := by
      by_contra hcon
      push_neg at hcon
      have hge : (803469022129495137770981046170581301261101496891396417650688 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 199 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 401734511064747568885490523085290650630550748445698208825344 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]

theorem full_range_a126 {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hHpos126 : ∀ a t : ℕ, 126 ≤ a → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg126 : ∀ a t : ℕ, 126 ≤ a → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  apply SiblingGap97to112.full_range_a113 hP htup
  · intro a t ha113 ha hlt
    by_cases ha125 : a ≤ 125
    · exact hpos_113_125 ha113 ha125 hlt
    · exact hHpos126 a t (by omega) ha hlt
  · intro a t ha113 ha hlt
    by_cases ha125 : a ≤ 125
    · exact hneg_113_125 ha113 ha125 hlt
    · exact hHneg126 a t (by omega) ha hlt

end Collatz.Community.Ledger.SiblingGap113to125
