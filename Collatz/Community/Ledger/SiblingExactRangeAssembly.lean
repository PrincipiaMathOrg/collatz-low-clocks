import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingExactRangeSameSign

/- Sibling exact range assembly (lean-f, lean-900cf4a11910).
   Middle case p < q <= p+m (so q = P): s = P-p >= 1, r = p+m-P >= 0,
   D = 3^(h+2+d) - 2^r, scaled equation w*D*2^s + B*2^s + 1 = 0
   (u_eff = 1). Same-sign middle cases are proved conditional on the
   sharpened gap hypotheses Hpos/Hneg of n-8ffd431b28 at t = r, with
   the small-a exceptions handled exactly, mirroring the landed near
   chunk SiblingExactRangeSameSign.
   The full-range assembly is conditional additionally on explicit
   far-case and opposite-sign hypotheses (hfar, hopp_near, hopp_mid):
   SiblingFarOppositeUniform (lean-cdc303bbd64b) was still held
   externally and unlanded when this was written, so those conclusions
   are carried as hypotheses, NOT proved here and not duplicated.
   No Step/S claim, no logs/Rhin in Lean; absorption NOT asserted;
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.SiblingExactRangeAssembly

open SiblingClockParametric

/-- wplus is nonnegative. -/
theorem wplus_nonneg {P : ℕ} :
    (0 : ℤ) ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  positivity

/-- wminus is nonnegative. -/
theorem wminus_nonneg {P : ℕ} :
    (0 : ℤ) ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
  positivity

/-- Middle-case data extracted from a sibling clock tuple with
    p < q <= p+m: q = P, scaled equation with u_eff = 1, and the
    B-bound in the same shape as the near chunk. -/
theorem middle_data {P h m d p q : ℕ} {B w : ℤ}
    (htup : SiblingClockTuple P h m d p q B w)
    (hpq : p < q) (hqpm : q ≤ p + m) :
    q = P ∧ d ≤ P
      ∧ w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P))
          * (2 : ℤ) ^ (P - p) + B * (2 : ℤ) ^ (P - p) + 1 = 0
      ∧ B * (2 : ℤ) ^ (P - p) + 1
          ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) - (2 : ℤ) ^ P + 1
      ∧ (1 : ℤ) ≤ (2 : ℤ) ^ (p + m - P)
      ∧ (1 : ℤ) ≤ (2 : ℤ) ^ P
      ∧ (1 : ℤ) ≤ (2 : ℤ) ^ (P - p) := by
  obtain ⟨hdp, hmax, _hB1, hB2, heq⟩ := htup
  have hq : q = P := by
    have : max p q = q := Nat.max_eq_right hpq.le
    omega
  rw [hq] at heq
  have hpP : p < P := by omega
  have hPm : P ≤ p + m := by omega
  have eP : (2 : ℤ) ^ P = (2 : ℤ) ^ p * (2 : ℤ) ^ (P - p) := by
    rw [← pow_add]
    congr 1
    omega
  have em : (2 : ℤ) ^ m = (2 : ℤ) ^ (p + m - P) * (2 : ℤ) ^ (P - p) := by
    rw [← pow_add]
    congr 1
    omega
  have hppos : (0 : ℤ) < (2 : ℤ) ^ p := by positivity
  have key : ((3 : ℤ) ^ (h + 2 + d) * w + B) * (2 : ℤ) ^ (P - p)
      = (2 : ℤ) ^ m * w - 1 := by
    apply mul_right_cancel₀ hppos.ne'
    calc (((3 : ℤ) ^ (h + 2 + d) * w + B) * (2 : ℤ) ^ (P - p))
          * (2 : ℤ) ^ p
        = ((3 : ℤ) ^ (h + 2 + d) * w + B) * (2 : ℤ) ^ P := by
          rw [eP]; ring
      _ = ((2 : ℤ) ^ m * w - 1) * (2 : ℤ) ^ p := heq
  have heq' : w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P))
        * (2 : ℤ) ^ (P - p) + B * (2 : ℤ) ^ (P - p) + 1 = 0 := by
    rw [em] at key
    linear_combination key
  have hB2' : B ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (p - d) - (3 : ℤ) ^ d
      - (2 : ℤ) ^ p := by
    have hexp : (3 : ℤ) ^ d * ((2 : ℤ) ^ (p - d) - 1)
        = (3 : ℤ) ^ d * (2 : ℤ) ^ (p - d) - (3 : ℤ) ^ d := by ring
    rw [hexp] at hB2
    linarith [hB2]
  have hspos : (0 : ℤ) ≤ (2 : ℤ) ^ (P - p) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hB2' hspos
  have e1 : (2 : ℤ) ^ (p - d) * (2 : ℤ) ^ (P - p) = (2 : ℤ) ^ (P - d) := by
    rw [← pow_add]
    congr 1
    omega
  have e2 : (2 : ℤ) ^ p * (2 : ℤ) ^ (P - p) = (2 : ℤ) ^ P := by
    rw [← pow_add]
    congr 1
    omega
  have hstep : ((3 : ℤ) ^ d * (2 : ℤ) ^ (p - d) - (3 : ℤ) ^ d
        - (2 : ℤ) ^ p) * (2 : ℤ) ^ (P - p)
      = (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) - (3 : ℤ) ^ d * (2 : ℤ) ^ (P - p)
        - (2 : ℤ) ^ P := by
    linear_combination (3 : ℤ) ^ d * e1 - e2
  rw [hstep] at hmul
  have hbound : B * (2 : ℤ) ^ (P - p) + 1
      ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) - (2 : ℤ) ^ P + 1 := by
    have hnn : (0 : ℤ) ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (P - p) := by positivity
    linarith [hmul, hnn]
  refine ⟨hq, by omega, heq', hbound, ?_, ?_, ?_⟩
  · have hpos : (0 : ℤ) < (2 : ℤ) ^ (p + m - P) := by positivity
    omega
  · have hpos : (0 : ℤ) < (2 : ℤ) ^ P := by positivity
    omega
  · have hpos : (0 : ℤ) < (2 : ℤ) ^ (P - p) := by positivity
    omega

/-- Same-sign positive middle case: w > 0, D < 0, conditional on Hpos
    (sharpened gap hypothesis, n-8ffd431b28, at t = p+m-P) off the exceptions
    a in {3,5}, which are handled exactly. Conclusion w <= wplus. -/
theorem middle_same_sign_pos_le {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hpq : p < q) (hqpm : q ≤ p + m) (hw : 0 < w)
    (hD : (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) < 0)
    (hHpos : h + 2 + d ∉ ({3, 5} : Finset ℕ) →
      5 * (3 : ℤ) ^ (h + 2 + d)
        < 2 * ((2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + d))
          * (2 : ℤ) ^ (h + 2 + d)) :
    w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  obtain ⟨_hp, hdP, heq, hbound, hu_t, hu_P, h2s⟩ := middle_data htup hpq hqpm
  obtain ⟨hX32, h2P, h2Pm1, h2Pm2⟩ := SiblingExactRangeSameSign.pow_two_bounds hP
  apply SiblingExactRangeSameSign.le_wplus_of_13le
  -- E = 2^t - 3^a > 0, w * E = B + u
  have hEpos : 0 < (2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + d) := by
    linarith [hD]
  have hwE_eq : w * ((2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + d))
        * (2 : ℤ) ^ (P - p) = B * (2 : ℤ) ^ (P - p) + 1 := by
    linear_combination -heq
  have hwE : w * ((2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + d))
      ≤ B * (2 : ℤ) ^ (P - p) + 1 :=
    (le_mul_of_one_le_right (mul_nonneg hw.le hEpos.le) h2s).trans_eq hwE_eq
  have h3d : (0 : ℤ) < (3 : ℤ) ^ d := by positivity
  have hbound_loose : B * (2 : ℤ) ^ (P - p) + 1
      ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) := by
    linarith [hbound, hu_P, h3d]
  by_cases ha35 : h + 2 + d = 3 ∨ h + 2 + d = 5
  · -- Exceptions a = 3, 5 exact.
    rcases ha35 with ha | ha
    · -- a = 3: d <= 1, t >= 5
      have hd1 : d ≤ 1 := by omega
      have h3a : (3 : ℤ) ^ (h + 2 + d) = 27 := by rw [ha]; norm_num
      have ht5 : 5 ≤ p + m - P := by
        by_contra hcon
        push_neg at hcon
        have hle : (2 : ℤ) ^ (p + m - P) ≤ 16 := by
          have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
            (show p + m - P ≤ 4 by omega)
          norm_num at this
          exact this
        rw [h3a] at hEpos
        linarith
      interval_cases d
      · -- d = 0
        by_cases ht : p + m - P = 5
        · have hE : (2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + 0) = 5 := by
            rw [ht]; norm_num [ha]
          have hu : (1 : ℤ) ≤ 32 := by norm_num
          rw [hE] at hwE
          norm_num at hbound
          omega
        · have hE37 : 37 ≤ (2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + 0) := by
            have hge : (64 : ℤ) ≤ (2 : ℤ) ^ (p + m - P) := by
              have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
                (show 6 ≤ p + m - P by omega)
              norm_num at this
              exact this
            rw [show (3 : ℤ) ^ (h + 2 + 0) = 27 by rw [ha]; norm_num]
            linarith
          have h37w : 37 * w ≤ B * (2 : ℤ) ^ (P - p) + 1 := by
            have hmul := mul_le_mul_of_nonneg_left hE37 hw.le
            linarith [hmul, hwE]
          norm_num at hbound_loose
          omega
      · -- d = 1
        by_cases ht : p + m - P = 5
        · have hE : (2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + 1) = 5 := by
            rw [ht]; norm_num [ha]
          have hu : (1 : ℤ) ≤ 32 := by norm_num
          rw [hE] at hwE
          have hPd : (2 : ℤ) ^ (P - 1) = 4 * (2 : ℤ) ^ (P - 3) := h2Pm1
          norm_num at hbound
          omega
        · have hE37 : 37 ≤ (2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + 1) := by
            have hge : (64 : ℤ) ≤ (2 : ℤ) ^ (p + m - P) := by
              have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
                (show 6 ≤ p + m - P by omega)
              norm_num at this
              exact this
            rw [show (3 : ℤ) ^ (h + 2 + 1) = 27 by rw [ha]; norm_num]
            linarith
          have h37w : 37 * w ≤ B * (2 : ℤ) ^ (P - p) + 1 := by
            have hmul := mul_le_mul_of_nonneg_left hE37 hw.le
            linarith [hmul, hwE]
          have hPd : (2 : ℤ) ^ (P - 1) = 4 * (2 : ℤ) ^ (P - 3) := h2Pm1
          norm_num at hbound_loose
          omega
    · -- a = 5: d <= 3, t >= 8
      have hd3 : d ≤ 3 := by omega
      have h3a : (3 : ℤ) ^ (h + 2 + d) = 243 := by rw [ha]; norm_num
      have ht8 : 8 ≤ p + m - P := by
        by_contra hcon
        push_neg at hcon
        have hle : (2 : ℤ) ^ (p + m - P) ≤ 128 := by
          have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
            (show p + m - P ≤ 7 by omega)
          norm_num at this
          exact this
        rw [h3a] at hEpos
        linarith
      by_cases ht : p + m - P = 8
      · have hE : (2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + d) = 13 := by
          rw [ht, h3a]; norm_num
        have hu : (1 : ℤ) ≤ 256 := by norm_num
        rw [hE] at hwE
        interval_cases d <;> norm_num at hbound ⊢ <;> omega
      · have hE269 : 269 ≤ (2 : ℤ) ^ (p + m - P) - (3 : ℤ) ^ (h + 2 + d) := by
          have hge : (512 : ℤ) ≤ (2 : ℤ) ^ (p + m - P) := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
              (show 9 ≤ p + m - P by omega)
            norm_num at this
            exact this
          rw [h3a]; linarith
        have h269w : 269 * w ≤ B * (2 : ℤ) ^ (P - p) + 1 := by
          have hmul := mul_le_mul_of_nonneg_left hE269 hw.le
          linarith [hmul, hwE]
        interval_cases d <;> norm_num at hbound_loose ⊢ <;> omega
  · -- Generic a not in {3,5}: Hpos gives 45*w < 64*X.
    have hmem : h + 2 + d ∉ ({3, 5} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hH := hHpos hmem
    have hA : (3 : ℤ) ^ (h + 2 + d) = 9 * (3 : ℤ) ^ d * (3 : ℤ) ^ h := by
      rw [show h + 2 + d = d + h + 2 by omega, pow_add, pow_add]
      ring
    have hC : (2 : ℤ) ^ (h + 2 + d) = 4 * (2 : ℤ) ^ h * (2 : ℤ) ^ d := by
      rw [show h + 2 + d = h + d + 2 by omega, pow_add, pow_add]
      ring
    have hCR : (2 : ℤ) ^ (h + 2 + d) * ((3 : ℤ) ^ d * (2 : ℤ) ^ (P - d))
        ≤ 32 * (3 : ℤ) ^ d * (3 : ℤ) ^ h * (2 : ℤ) ^ (P - 3) := by
      have h2h3h : (2 : ℤ) ^ h ≤ (3 : ℤ) ^ h :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) h
      have hdd : (2 : ℤ) ^ d * (2 : ℤ) ^ (P - d) = 8 * (2 : ℤ) ^ (P - 3) := by
        rw [← pow_add, show d + (P - d) = P by omega, h2P]
      have hXpos : (0 : ℤ) < (2 : ℤ) ^ (P - 3) := by positivity
      rw [hC]
      have step : (4 * (2 : ℤ) ^ h * (2 : ℤ) ^ d)
          * ((3 : ℤ) ^ d * (2 : ℤ) ^ (P - d))
          = 32 * (2 : ℤ) ^ h * (3 : ℤ) ^ d * (2 : ℤ) ^ (P - 3) := by
        linear_combination (4 * (2 : ℤ) ^ h * (3 : ℤ) ^ d) * hdd
      rw [step]
      have hmul := mul_le_mul_of_nonneg_left h2h3h
        (show (0 : ℤ) ≤ 32 * (3 : ℤ) ^ d * (2 : ℤ) ^ (P - 3) by positivity)
      ring_nf at hmul ⊢
      linarith [hmul]
    have h45 : 9 * 5 * w < 64 * (2 : ℤ) ^ (P - 3) :=
      SiblingExactRangeSameSign.generic_bound hw h3d (by positivity) (by positivity) hH
        (hwE.trans hbound_loose) hCR hA
    omega


/-- Same-sign negative middle case: w < 0, D > 0, conditional on Hneg
    (sharpened gap hypothesis, n-8ffd431b28) off the exceptions
    a in {2,3,4}, which are handled exactly. Conclusion -wminus <= w. -/
theorem middle_same_sign_neg_le {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hpq : p < q) (hqpm : q ≤ p + m) (hw : w < 0)
    (hD : 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P))
    (hHneg : h + 2 + d ∉ ({2, 3, 4} : Finset ℕ) →
      13 * (3 : ℤ) ^ (h + 2 + d)
        < 2 * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P))
          * (2 : ℤ) ^ (h + 2 + d)) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w := by
  obtain ⟨_hp, hdP, heq, hbound, hu_t, hu_P, h2s⟩ := middle_data htup hpq hqpm
  obtain ⟨hX32, h2P, h2Pm1, h2Pm2⟩ := SiblingExactRangeSameSign.pow_two_bounds hP
  have hY : (0 : ℤ) < -w := by linarith
  have hYD_eq : (-w) * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P))
        * (2 : ℤ) ^ (P - p) = B * (2 : ℤ) ^ (P - p) + 1 := by
    linear_combination -heq
  have hYD : (-w) * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P))
      ≤ B * (2 : ℤ) ^ (P - p) + 1 :=
    (le_mul_of_one_le_right (mul_nonneg hY.le hD.le) h2s).trans_eq hYD_eq
  have h3d : (0 : ℤ) < (3 : ℤ) ^ d := by positivity
  have hbound_loose : B * (2 : ℤ) ^ (P - p) + 1
      ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) := by
    linarith [hbound, hu_P, h3d]
  have htarget : 17 * (-w) ≤ 10 * (2 : ℤ) ^ (P - 3) + 55 := by
    by_cases ha234 : h + 2 + d = 2 ∨ h + 2 + d = 3 ∨ h + 2 + d = 4
    · rcases ha234 with ha | ha | ha
      · -- a = 2: d = 0, t <= 3, D >= 1, u <= 8
        have hd0 : d = 0 := by omega
        subst hd0
        have h3a : (3 : ℤ) ^ (h + 2 + 0) = 9 := by rw [ha]; norm_num
        have ht3 : p + m - P ≤ 3 := by
          by_contra hcon
          push_neg at hcon
          have hge : (16 : ℤ) ≤ (2 : ℤ) ^ (p + m - P) := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
              (show 4 ≤ p + m - P by omega)
            norm_num at this
            exact this
          rw [h3a] at hD
          linarith
        have hD1 : 1 ≤ (3 : ℤ) ^ (h + 2 + 0) - (2 : ℤ) ^ (p + m - P) := by
          have hle : (2 : ℤ) ^ (p + m - P) ≤ 8 := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht3
            norm_num at this
            exact this
          rw [h3a]; linarith
        have hu : (1 : ℤ) ≤ 8 := by norm_num
        have h1Y : 1 * (-w) ≤ B * (2 : ℤ) ^ (P - p) + 1 := by
          have hmul := mul_le_mul_of_nonneg_left hD1 hY.le
          linarith [hmul, hYD]
        norm_num at hbound
        omega
      · -- a = 3: d <= 1, t <= 4, D >= 11, u <= 16
        have hd1 : d ≤ 1 := by omega
        have h3a : (3 : ℤ) ^ (h + 2 + d) = 27 := by rw [ha]; norm_num
        have ht4 : p + m - P ≤ 4 := by
          by_contra hcon
          push_neg at hcon
          have hge : (32 : ℤ) ≤ (2 : ℤ) ^ (p + m - P) := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
              (show 5 ≤ p + m - P by omega)
            norm_num at this
            exact this
          rw [h3a] at hD
          linarith
        have hD11 : 11 ≤ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) := by
          have hle : (2 : ℤ) ^ (p + m - P) ≤ 16 := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht4
            norm_num at this
            exact this
          rw [h3a]; linarith
        have hu : (1 : ℤ) ≤ 16 := by norm_num
        have h11Y : 11 * (-w) ≤ B * (2 : ℤ) ^ (P - p) + 1 := by
          have := mul_le_mul_of_nonneg_left hD11 hY.le
          linarith [this, hYD]
        interval_cases d <;> norm_num at hbound ⊢ <;> omega
      · -- a = 4: d <= 2, t <= 6
        have hd2 : d ≤ 2 := by omega
        have h3a : (3 : ℤ) ^ (h + 2 + d) = 81 := by rw [ha]; norm_num
        have ht6 : p + m - P ≤ 6 := by
          by_contra hcon
          push_neg at hcon
          have hge : (128 : ℤ) ≤ (2 : ℤ) ^ (p + m - P) := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
              (show 7 ≤ p + m - P by omega)
            norm_num at this
            exact this
          rw [h3a] at hD
          linarith
        by_cases ht : p + m - P = 6
        · have hD17 : (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) = 17 := by
            rw [ht, h3a]; norm_num
          have hu : (1 : ℤ) ≤ 64 := by norm_num
          rw [hD17] at hYD
          interval_cases d <;> norm_num at hbound ⊢ <;> omega
        · have hD49 : 49 ≤ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) := by
            have hle : (2 : ℤ) ^ (p + m - P) ≤ 32 := by
              have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
                (show p + m - P ≤ 5 by omega)
              norm_num at this
              exact this
            rw [h3a]; linarith
          have h49Y : 49 * (-w) ≤ B * (2 : ℤ) ^ (P - p) + 1 := by
            have := mul_le_mul_of_nonneg_left hD49 hY.le
            linarith [this, hYD]
          interval_cases d <;> norm_num at hbound_loose ⊢ <;> omega
    · -- Generic a not in {2,3,4}: Hneg gives 117*(-w) < 64*X.
      have hmem : h + 2 + d ∉ ({2, 3, 4} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hH := hHneg hmem
      have hA : (3 : ℤ) ^ (h + 2 + d) = 9 * (3 : ℤ) ^ d * (3 : ℤ) ^ h := by
        rw [show h + 2 + d = d + h + 2 by omega, pow_add, pow_add]
        ring
      have hC : (2 : ℤ) ^ (h + 2 + d) = 4 * (2 : ℤ) ^ h * (2 : ℤ) ^ d := by
        rw [show h + 2 + d = h + d + 2 by omega, pow_add, pow_add]
        ring
      have hCR : (2 : ℤ) ^ (h + 2 + d) * ((3 : ℤ) ^ d * (2 : ℤ) ^ (P - d))
          ≤ 32 * (3 : ℤ) ^ d * (3 : ℤ) ^ h * (2 : ℤ) ^ (P - 3) := by
        have h2h3h : (2 : ℤ) ^ h ≤ (3 : ℤ) ^ h :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) h
        have hdd : (2 : ℤ) ^ d * (2 : ℤ) ^ (P - d) = 8 * (2 : ℤ) ^ (P - 3) := by
          rw [← pow_add, show d + (P - d) = P by omega, h2P]
        have hXpos : (0 : ℤ) < (2 : ℤ) ^ (P - 3) := by positivity
        rw [hC]
        have step : (4 * (2 : ℤ) ^ h * (2 : ℤ) ^ d)
            * ((3 : ℤ) ^ d * (2 : ℤ) ^ (P - d))
            = 32 * (2 : ℤ) ^ h * (3 : ℤ) ^ d * (2 : ℤ) ^ (P - 3) := by
          linear_combination (4 * (2 : ℤ) ^ h * (3 : ℤ) ^ d) * hdd
        rw [step]
        have hmul := mul_le_mul_of_nonneg_left h2h3h
          (show (0 : ℤ) ≤ 32 * (3 : ℤ) ^ d * (2 : ℤ) ^ (P - 3) by positivity)
        ring_nf at hmul ⊢
        linarith [hmul]
      have h117 : 9 * 13 * (-w) < 64 * (2 : ℤ) ^ (P - 3) :=
        SiblingExactRangeSameSign.generic_bound hY h3d (by positivity) (by positivity) hH
          (hYD.trans hbound_loose) hCR hA
      omega
  have hle := SiblingExactRangeSameSign.le_wminus_of_17le hP htarget
  linarith [hle]

/-- Same-sign middle assembly: conditional on Hpos/Hneg
    (n-8ffd431b28), a middle tuple in a same-sign case lies in
    [-wminus, wplus]. -/
theorem middle_same_sign_range {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hpq : p < q) (hqpm : q ≤ p + m)
    (hHpos : ∀ a t : ℕ, a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg : ∀ a t : ℕ, a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a)
    (hsame : (0 < w ∧ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) < 0)
      ∨ (w < 0 ∧ 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P))) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  rcases hsame with ⟨hw, hD⟩ | ⟨hw, hD⟩
  · have hupper := middle_same_sign_pos_le hP htup hpq hqpm hw hD
      (fun hmem => hHpos _ _ hmem (by linarith [hD]))
    exact ⟨by linarith [wminus_nonneg (P := P), hw.le], hupper⟩
  · have hlower := middle_same_sign_neg_le hP htup hpq hqpm hw hD
      (fun hmem => hHneg _ _ hmem (by linarith [hD]))
    exact ⟨hlower, by linarith [wplus_nonneg (P := P), hw.le]⟩

/-- Far-case conclusion shape (w <= 0 and -w < wminus, as in
    lean-cdc303bbd64b) implies the full range. -/
theorem range_of_far {P : ℕ} {w : ℤ} (hw : w ≤ 0)
    (hneg : -w < (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ)) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) :=
  ⟨by linarith, by linarith [wplus_nonneg (P := P)]⟩

/-- Full sibling exact range assembly, conditional on Hpos/Hneg
    (n-8ffd431b28) and on explicit far/opposite hypotheses.
    hfar/hopp_near/hopp_mid are the conclusions owed by
    SiblingFarOppositeUniform (lean-cdc303bbd64b, held externally,
    unlanded at writing); they are hypotheses here, not proved.
    Near and middle same-sign cases are proved (landed near chunk
    plus middle chunk above). Case split: far p+m<q; near q<=p;
    middle p<q<=p+m; within near/middle, same-sign versus the rest
    (opposite signs, D=0, w=0) via the hopp hypotheses. -/
theorem full_range_conditional {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hHpos : ∀ a t : ℕ, a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg : ∀ a t : ℕ, a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a)
    (hfar : p + m < q → w ≤ 0
      ∧ -w < (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ))
    (hopp_near : q ≤ p →
      ¬ ((0 < w ∧ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) < 0)
        ∨ (w < 0 ∧ 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q))) →
      -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
        ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ))
    (hopp_mid : p < q → q ≤ p + m →
      ¬ ((0 < w ∧ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) < 0)
        ∨ (w < 0 ∧ 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P))) →
      -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
        ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ)) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  by_cases hfar_case : p + m < q
  · obtain ⟨hw, hneg⟩ := hfar hfar_case
    exact range_of_far hw hneg
  · by_cases hqp : q ≤ p
    · by_cases hsame : (0 < w
          ∧ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) < 0)
          ∨ (w < 0
            ∧ 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q))
      · exact SiblingExactRangeSameSign.near_same_sign_range
          hP htup hqp hHpos hHneg hsame
      · exact hopp_near hqp hsame
    · have hpq : p < q := by omega
      have hqpm : q ≤ p + m := by omega
      by_cases hsame : (0 < w
            ∧ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P) < 0)
            ∨ (w < 0
              ∧ 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (p + m - P))
      · exact middle_same_sign_range hP htup hpq hqpm hHpos hHneg hsame
      · exact hopp_mid hpq hqpm hsame

end Collatz.Community.Ledger.SiblingExactRangeAssembly
