import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingGap65to80

/- Sibling gap hypotheses 81 <= a <= 96 (lean-f successor prep).
   Extremal-t exact bounds, same pattern as SiblingGapBounded.
   Absorption NOT asserted; SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.SiblingGap81to96

open SiblingClockParametric


theorem hpos_81_96 {a t : ℕ} (ha81 : 81 ≤ a) (ha96 : a ≤ 96)
    (hlt : (3 : ℤ) ^ a < (2 : ℤ) ^ t) :
    5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a := by
  interval_cases a <;> simp_all
  · -- a = 81, t >= 129
    have ht : 129 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 340282366920938463463374607431768211456 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 128 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (680564733841876926926749214863536422912 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 82, t >= 130
    have ht : 130 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 680564733841876926926749214863536422912 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 129 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (1361129467683753853853498429727072845824 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 83, t >= 132
    have ht : 132 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 2722258935367507707706996859454145691648 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 131 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (5444517870735015415413993718908291383296 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 84, t >= 134
    have ht : 134 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 10889035741470030830827987437816582766592 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 133 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (21778071482940061661655974875633165533184 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 85, t >= 135
    have ht : 135 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 21778071482940061661655974875633165533184 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 134 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (43556142965880123323311949751266331066368 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 86, t >= 137
    have ht : 137 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 87112285931760246646623899502532662132736 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 136 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (174224571863520493293247799005065324265472 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 87, t >= 138
    have ht : 138 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 174224571863520493293247799005065324265472 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 137 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (348449143727040986586495598010130648530944 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 88, t >= 140
    have ht : 140 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 696898287454081973172991196020261297061888 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 139 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (1393796574908163946345982392040522594123776 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 89, t >= 142
    have ht : 142 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 2787593149816327892691964784081045188247552 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 141 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (5575186299632655785383929568162090376495104 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 90, t >= 143
    have ht : 143 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 5575186299632655785383929568162090376495104 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 142 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (11150372599265311570767859136324180752990208 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 91, t >= 145
    have ht : 145 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 22300745198530623141535718272648361505980416 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 144 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (44601490397061246283071436545296723011960832 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 92, t >= 146
    have ht : 146 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 44601490397061246283071436545296723011960832 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 145 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (89202980794122492566142873090593446023921664 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 93, t >= 148
    have ht : 148 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 178405961588244985132285746181186892047843328 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 147 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (356811923176489970264571492362373784095686656 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 94, t >= 149
    have ht : 149 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 356811923176489970264571492362373784095686656 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 148 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (713623846352979940529142984724747568191373312 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 95, t >= 151
    have ht : 151 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 1427247692705959881058285969449495136382746624 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 150 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (2854495385411919762116571938898990272765493248 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 96, t >= 153
    have ht : 153 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 5708990770823839524233143877797980545530986496 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 152 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (11417981541647679048466287755595961091061972992 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]

theorem hneg_81_96 {a t : ℕ} (ha81 : 81 ≤ a) (ha96 : a ≤ 96)
    (hlt : (2 : ℤ) ^ t < (3 : ℤ) ^ a) :
    13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a := by
  interval_cases a <;> simp_all
  · -- a = 81, t <= 128
    have ht : t ≤ 128 := by
      by_contra hcon
      push_neg at hcon
      have hge : (680564733841876926926749214863536422912 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 129 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 340282366920938463463374607431768211456 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 82, t <= 129
    have ht : t ≤ 129 := by
      by_contra hcon
      push_neg at hcon
      have hge : (1361129467683753853853498429727072845824 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 130 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 680564733841876926926749214863536422912 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 83, t <= 131
    have ht : t ≤ 131 := by
      by_contra hcon
      push_neg at hcon
      have hge : (5444517870735015415413993718908291383296 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 132 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 2722258935367507707706996859454145691648 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 84, t <= 133
    have ht : t ≤ 133 := by
      by_contra hcon
      push_neg at hcon
      have hge : (21778071482940061661655974875633165533184 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 134 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 10889035741470030830827987437816582766592 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 85, t <= 134
    have ht : t ≤ 134 := by
      by_contra hcon
      push_neg at hcon
      have hge : (43556142965880123323311949751266331066368 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 135 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 21778071482940061661655974875633165533184 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 86, t <= 136
    have ht : t ≤ 136 := by
      by_contra hcon
      push_neg at hcon
      have hge : (174224571863520493293247799005065324265472 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 137 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 87112285931760246646623899502532662132736 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 87, t <= 137
    have ht : t ≤ 137 := by
      by_contra hcon
      push_neg at hcon
      have hge : (348449143727040986586495598010130648530944 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 138 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 174224571863520493293247799005065324265472 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 88, t <= 139
    have ht : t ≤ 139 := by
      by_contra hcon
      push_neg at hcon
      have hge : (1393796574908163946345982392040522594123776 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 140 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 696898287454081973172991196020261297061888 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 89, t <= 141
    have ht : t ≤ 141 := by
      by_contra hcon
      push_neg at hcon
      have hge : (5575186299632655785383929568162090376495104 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 142 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 2787593149816327892691964784081045188247552 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 90, t <= 142
    have ht : t ≤ 142 := by
      by_contra hcon
      push_neg at hcon
      have hge : (11150372599265311570767859136324180752990208 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 143 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 5575186299632655785383929568162090376495104 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 91, t <= 144
    have ht : t ≤ 144 := by
      by_contra hcon
      push_neg at hcon
      have hge : (44601490397061246283071436545296723011960832 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 145 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 22300745198530623141535718272648361505980416 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 92, t <= 145
    have ht : t ≤ 145 := by
      by_contra hcon
      push_neg at hcon
      have hge : (89202980794122492566142873090593446023921664 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 146 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 44601490397061246283071436545296723011960832 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 93, t <= 147
    have ht : t ≤ 147 := by
      by_contra hcon
      push_neg at hcon
      have hge : (356811923176489970264571492362373784095686656 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 148 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 178405961588244985132285746181186892047843328 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 94, t <= 148
    have ht : t ≤ 148 := by
      by_contra hcon
      push_neg at hcon
      have hge : (713623846352979940529142984724747568191373312 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 149 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 356811923176489970264571492362373784095686656 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 95, t <= 150
    have ht : t ≤ 150 := by
      by_contra hcon
      push_neg at hcon
      have hge : (2854495385411919762116571938898990272765493248 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 151 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 1427247692705959881058285969449495136382746624 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 96, t <= 152
    have ht : t ≤ 152 := by
      by_contra hcon
      push_neg at hcon
      have hge : (11417981541647679048466287755595961091061972992 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 153 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 5708990770823839524233143877797980545530986496 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]

theorem full_range_a97 {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hHpos97 : ∀ a t : ℕ, 97 ≤ a → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg97 : ∀ a t : ℕ, 97 ≤ a → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  apply SiblingGap65to80.full_range_a81 hP htup
  · intro a t ha81 ha hlt
    by_cases ha96 : a ≤ 96
    · exact hpos_81_96 ha81 ha96 hlt
    · exact hHpos97 a t (by omega) ha hlt
  · intro a t ha81 ha hlt
    by_cases ha96 : a ≤ 96
    · exact hneg_81_96 ha81 ha96 hlt
    · exact hHneg97 a t (by omega) ha hlt

end Collatz.Community.Ledger.SiblingGap81to96
