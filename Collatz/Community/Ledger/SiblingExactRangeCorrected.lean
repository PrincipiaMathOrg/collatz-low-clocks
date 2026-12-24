import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingExactRangeSameSign
import Collatz.Community.Ledger.SiblingExactRangeAssembly
import Collatz.Community.Ledger.SiblingExactRangeFarOpposite

/- Sibling exact range, CORRECTED hypotheses (lean-f successor prep).
   The universal Hpos/Hneg in SiblingExactRangeAssembly /
   SiblingExactRangeFarOpposite.full_range lack the guard 2 <= a and
   are FALSE at a = 0, 1 (Hpos a=0,t=1; a=1,t=2; Hneg a=1,t=1), so
   those full_range statements are vacuous as stated.  The specific-a
   lemmas (a = h+2+d >= 2) are sound.  Here the assembly is redone
   with 2 <= a guards, coefficients 5/2 and 13/2 matching the
   Lagarias-tail discharge shape (lean-b18fe6ca2cfa (3)/(4)).
   Distinct from lean-6bbc012b3016 (weaker 416/171, 272/45 coeffs).
   Absorption NOT asserted; SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.SiblingExactRangeCorrected

open SiblingClockParametric

theorem near_same_sign_range_corrected {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hqp : q ≤ p)
    (hHpos : ∀ a t : ℕ, 2 ≤ a → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg : ∀ a t : ℕ, 2 ≤ a → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a)
    (hsame : (0 < w ∧ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) < 0)
      ∨ (w < 0 ∧ 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q))) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  rcases hsame with ⟨hw, hD⟩ | ⟨hw, hD⟩
  · have hupper := SiblingExactRangeSameSign.near_same_sign_pos_le
      hP htup hqp hw hD
      (fun hmem => hHpos _ _ (by omega) hmem (by linarith [hD]))
    exact ⟨by linarith [SiblingExactRangeAssembly.wminus_nonneg (P := P),
      hw.le], hupper⟩
  · have hlower := SiblingExactRangeSameSign.near_same_sign_neg_le
      hP htup hqp hw hD
      (fun hmem => hHneg _ _ (by omega) hmem (by linarith [hD]))
    exact ⟨hlower, by
      linarith [SiblingExactRangeAssembly.wplus_nonneg (P := P), hw.le]⟩

theorem middle_same_sign_range_corrected {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hpq : p < q) (hqpm : q ≤ p + m)
    (hHpos : ∀ a t : ℕ, 2 ≤ a → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg : ∀ a t : ℕ, 2 ≤ a → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a)
    (hsame : (0 < w ∧ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) < 0)
      ∨ (w < 0 ∧ 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P))) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  rcases hsame with ⟨hw, hD⟩ | ⟨hw, hD⟩
  · have hupper := SiblingExactRangeAssembly.middle_same_sign_pos_le
      hP htup hpq hqpm hw hD
      (fun hmem => hHpos _ _ (by omega) hmem (by linarith [hD]))
    exact ⟨by linarith [SiblingExactRangeAssembly.wminus_nonneg (P := P),
      hw.le], hupper⟩
  · have hlower := SiblingExactRangeAssembly.middle_same_sign_neg_le
      hP htup hpq hqpm hw hD
      (fun hmem => hHneg _ _ (by omega) hmem (by linarith [hD]))
    exact ⟨hlower, by
      linarith [SiblingExactRangeAssembly.wplus_nonneg (P := P), hw.le]⟩

theorem near_opp_range_corrected {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hqp : q ≤ p)
    (hHpos : ∀ a t : ℕ, 2 ≤ a → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg : ∀ a t : ℕ, 2 ≤ a → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a)
    (hopp : ¬ ((0 < w ∧ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) < 0)
      ∨ (w < 0 ∧ 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q)))) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  have hB1 : -(2 : ℤ) ^ d ≤ B := htup.2.2.1
  obtain ⟨_hp, hdP, heq, _hbound, _hu_t, _hu_P, hu_pos⟩ :=
    SiblingExactRangeSameSign.near_data htup hqp
  have hDne : (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) ≠ 0 := by
    intro hzero
    have : (3 : ℤ) ^ (h + 2 + d) = (2 : ℤ) ^ (P + m - q) := by linarith
    exact SiblingExactRangeFarOpposite.three_pow_ne_two_pow (by omega) this
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have hD : (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) < 0 := by
      by_contra hcon
      push_neg at hcon
      exact hopp (Or.inr ⟨hw, lt_of_le_of_ne hcon (Ne.symm hDne)⟩)
    have hE : (0 : ℤ) < (2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + d) := by
      linarith
    have hmul : (-w) * ((2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + d))
        ≤ (2 : ℤ) ^ d := by
      have h1 : (-w) * ((2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + d))
          = -(B + (2 : ℤ) ^ (P - q)) := by
        linear_combination heq
      rw [h1]
      linarith [hB1, hu_pos]
    have hlower := SiblingExactRangeFarOpposite.opp_neg_le hP hdP hw hE hmul
      (fun hmem => hHpos _ _ (by omega) hmem (by linarith [hE]))
    exact ⟨hlower, by
      linarith [SiblingExactRangeAssembly.wplus_nonneg (P := P), hw.le]⟩
  · subst hw
    exact ⟨by linarith [SiblingExactRangeAssembly.wminus_nonneg (P := P)],
      SiblingExactRangeAssembly.wplus_nonneg⟩
  · have hD : (0 : ℤ) < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) := by
      by_contra hcon
      push_neg at hcon
      exact hopp (Or.inl ⟨hw, lt_of_le_of_ne hcon hDne⟩)
    have hmul : w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q))
        ≤ (2 : ℤ) ^ d := by
      have h1 : w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q))
          = -(B + (2 : ℤ) ^ (P - q)) := by
        linear_combination heq
      rw [h1]
      linarith [hB1, hu_pos]
    have hupper := SiblingExactRangeFarOpposite.opp_pos_le hP hdP hw hD hmul
      (fun hmem => hHneg _ _ (by omega) hmem (by linarith [hD]))
    exact ⟨by linarith [SiblingExactRangeAssembly.wminus_nonneg (P := P),
      hw.le], hupper⟩

/-- Middle opposite-sign range: discharges hopp_mid of
    SiblingExactRangeAssembly.full_range_conditional. -/

theorem middle_opp_range_corrected {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hpq : p < q) (hqpm : q ≤ p + m)
    (hHpos : ∀ a t : ℕ, 2 ≤ a → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg : ∀ a t : ℕ, 2 ≤ a → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a)
    (hopp : ¬ ((0 < w ∧ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) < 0)
      ∨ (w < 0 ∧ 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P)))) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  have hB1 : -(2 : ℤ) ^ d ≤ B := htup.2.2.1
  obtain ⟨_hq, hdP, heq, _hbound, _hu_t, _hu_P, _h2s⟩ :=
    SiblingExactRangeAssembly.middle_data htup hpq hqpm
  have hspos : (0 : ℤ) < (2 : ℤ) ^ (P - p) := by positivity
  have hDne : (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) ≠ 0 := by
    intro hzero
    have : (3 : ℤ) ^ (h + 2 + d) = (2 : ℤ) ^ (p + m - P) := by linarith
    exact SiblingExactRangeFarOpposite.three_pow_ne_two_pow (by omega) this
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have hD : (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) < 0 := by
      by_contra hcon
      push_neg at hcon
      exact hopp (Or.inr ⟨hw, lt_of_le_of_ne hcon (Ne.symm hDne)⟩)
    have hE : (0 : ℤ) < (2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + d) := by
      linarith
    have hmul : (-w) * ((2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + d))
        ≤ (2 : ℤ) ^ d := by
      have h1 : ((-w) * ((2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + d)))
            * (2 : ℤ) ^ (P - p)
          ≤ (2 : ℤ) ^ d * (2 : ℤ) ^ (P - p) := by
        have hB : B * (2 : ℤ) ^ (P - p)
            ≥ -((2 : ℤ) ^ d * (2 : ℤ) ^ (P - p)) := by
          have := mul_le_mul_of_nonneg_right hB1 hspos.le
          linarith [this]
        have heq2 : ((-w) * ((2 : ℤ) ^ (p + m - P)
              - (3 : ℤ) ^ (h + 2 + d))) * (2 : ℤ) ^ (P - p)
            = -(B * (2 : ℤ) ^ (P - p) + 1) := by
          linear_combination heq
        linarith [heq2, hB]
      exact le_of_mul_le_mul_right h1 hspos
    have hlower := SiblingExactRangeFarOpposite.opp_neg_le hP hdP hw hE hmul
      (fun hmem => hHpos _ _ (by omega) hmem (by linarith [hE]))
    exact ⟨hlower, by
      linarith [SiblingExactRangeAssembly.wplus_nonneg (P := P), hw.le]⟩
  · subst hw
    exact ⟨by linarith [SiblingExactRangeAssembly.wminus_nonneg (P := P)],
      SiblingExactRangeAssembly.wplus_nonneg⟩
  · have hD : (0 : ℤ) < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) := by
      by_contra hcon
      push_neg at hcon
      exact hopp (Or.inl ⟨hw, lt_of_le_of_ne hcon hDne⟩)
    have hmul : w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P))
        ≤ (2 : ℤ) ^ d := by
      have h1 : (w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P)))
            * (2 : ℤ) ^ (P - p)
          ≤ (2 : ℤ) ^ d * (2 : ℤ) ^ (P - p) := by
        have hB : B * (2 : ℤ) ^ (P - p)
            ≥ -((2 : ℤ) ^ d * (2 : ℤ) ^ (P - p)) := by
          have := mul_le_mul_of_nonneg_right hB1 hspos.le
          linarith [this]
        have heq2 : (w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P)))
              * (2 : ℤ) ^ (P - p)
            = -(B * (2 : ℤ) ^ (P - p) + 1) := by
          linear_combination heq
        linarith [heq2, hB]
      exact le_of_mul_le_mul_right h1 hspos
    have hupper := SiblingExactRangeFarOpposite.opp_pos_le hP hdP hw hD hmul
      (fun hmem => hHneg _ _ (by omega) hmem (by linarith [hD]))
    exact ⟨by linarith [SiblingExactRangeAssembly.wminus_nonneg (P := P),
      hw.le], hupper⟩

/-- Full sibling exact range, conditional only on Hpos/Hneg
    (n-8ffd431b28): far/opposite hypotheses discharged above. -/

theorem full_range_corrected {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hHpos : ∀ a t : ℕ, 2 ≤ a → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg : ∀ a t : ℕ, 2 ≤ a → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  by_cases hfar_case : p + m < q
  · obtain ⟨hw, hneg⟩ :=
      SiblingExactRangeFarOpposite.far_range hP htup hfar_case
    exact SiblingExactRangeAssembly.range_of_far hw hneg
  · by_cases hqp : q ≤ p
    · by_cases hsame : (0 < w
          ∧ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) < 0)
          ∨ (w < 0
            ∧ 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q))
      · exact near_same_sign_range_corrected hP htup hqp hHpos hHneg hsame
      · exact near_opp_range_corrected hP htup hqp hHpos hHneg hsame
    · have hpq : p < q := by omega
      have hqpm : q ≤ p + m := by omega
      by_cases hsame : (0 < w
            ∧ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) < 0)
            ∨ (w < 0
              ∧ 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P))
      · exact middle_same_sign_range_corrected
          hP htup hpq hqpm hHpos hHneg hsame
      · exact middle_opp_range_corrected
          hP htup hpq hqpm hHpos hHneg hsame

end Collatz.Community.Ledger.SiblingExactRangeCorrected
