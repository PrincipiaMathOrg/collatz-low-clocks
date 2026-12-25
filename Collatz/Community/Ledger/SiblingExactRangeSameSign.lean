import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric

/- Sibling exact range, same-sign near chunk (lean-f, lean-114571aa54ae).
   Near case q <= p (so p = P): a = h+2+d, t = P+m-q,
   D = 3^a - 2^t, u = 2^(P-q), w*D + B + u = 0.
   Same-sign cases (w>0,D<0) and (w<0,D>0) are proved conditional on
   the sharpened gap hypotheses Hpos/Hneg of n-8ffd431b28, with the
   small-a exceptions a in {3,5} / {2,3,4} handled exactly.
   Far and opposite-sign cases are NOT in this file (lean-cdc303bbd64b,
   held externally); assembly with those remains owed. No Step/S claim,
   no logs/Rhin in Lean; absorption NOT asserted. -/

namespace Collatz.Community.Ledger.SiblingExactRangeSameSign

open SiblingClockParametric

/-- Abstract generic same-sign bound: c*3^a < 2*E*2^a with w*E <= R and
    2^a * R <= 32 * 3^d * 3^h * X gives 9*c*w < 64*X. -/
theorem generic_bound {c w E A C R s th X : ℤ}
    (hw : 0 < w) (hs : 0 < s) (hth : 0 < th) (hC : 0 ≤ C)
    (hH : c * A < 2 * E * C) (hwE : w * E ≤ R)
    (hCR : C * R ≤ 32 * s * th * X) (hA : A = 9 * s * th) :
    9 * c * w < 64 * X := by
  have h1 : (c * A) * w < (2 * E * C) * w :=
    mul_lt_mul_of_pos_right hH hw
  have h2 : C * (w * E) ≤ C * R :=
    mul_le_mul_of_nonneg_left hwE hC
  have h3 : (s * th) * (9 * c * w) < (s * th) * (64 * X) := by
    have step1 : (s * th) * (9 * c * w) = c * A * w := by rw [hA]; ring
    have step2 : c * A * w < 2 * C * (w * E) := by
      have h1' := h1
      ring_nf at h1' ⊢
      linarith [h1']
    have step3 : 2 * C * (w * E) ≤ 2 * C * R :=
      mul_le_mul_of_nonneg_left hwE (by linarith [hC])
    have step4 : 2 * C * R ≤ (s * th) * (64 * X) := by
      ring_nf at hCR ⊢
      linarith [hCR]
    linarith [step1, step2, step3, step4]
  exact lt_of_mul_lt_mul_left h3 (mul_pos hs hth).le

/-- Floor bound for wplus: 13*w <= 19*2^(P-3)+229 implies w <= wplus. -/
theorem le_wplus_of_13le {P : ℕ} {w : ℤ}
    (h : 13 * w ≤ 19 * (2 : ℤ) ^ (P - 3) + 229) :
    w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  by_contra hcon
  push_neg at hcon
  have hmod : (19 * 2 ^ (P - 3) + 229) % 13 < 13 := Nat.mod_lt _ (by norm_num)
  have hdm := Nat.div_add_mod (19 * 2 ^ (P - 3) + 229) 13
  have hNcast : ((19 * 2 ^ (P - 3) + 229 : ℕ) : ℤ)
      = 19 * (2 : ℤ) ^ (P - 3) + 229 := by push_cast; ring
  omega

/-- Floor bound for wminus: 17*y <= 10*2^(P-3)+55 implies y <= wminus. -/
theorem le_wminus_of_17le {P : ℕ} (hP : 8 ≤ P) {y : ℤ}
    (h : 17 * y ≤ 10 * (2 : ℤ) ^ (P - 3) + 55) :
    y ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
  have hX : (2 : ℤ) ^ (P - 2) = 2 * (2 : ℤ) ^ (P - 3) := by
    rw [show P - 2 = (P - 3) + 1 by omega, pow_add]
    ring
  by_contra hcon
  push_neg at hcon
  have hmod : (5 * 2 ^ (P - 2) + 55) % 17 < 17 := Nat.mod_lt _ (by norm_num)
  have hdm := Nat.div_add_mod (5 * 2 ^ (P - 2) + 55) 17
  have hNcast : ((5 * 2 ^ (P - 2) + 55 : ℕ) : ℤ)
      = 5 * (2 : ℤ) ^ (P - 2) + 55 := by push_cast; ring
  omega

/-- Powers of two relative to X = 2^(P-3), P >= 8. -/
theorem pow_two_bounds {P : ℕ} (hP : 8 ≤ P) :
    32 ≤ (2 : ℤ) ^ (P - 3) ∧ (2 : ℤ) ^ P = 8 * (2 : ℤ) ^ (P - 3)
      ∧ (2 : ℤ) ^ (P - 1) = 4 * (2 : ℤ) ^ (P - 3)
      ∧ (2 : ℤ) ^ (P - 2) = 2 * (2 : ℤ) ^ (P - 3) := by
  have e1 : (2 : ℤ) ^ P = 8 * (2 : ℤ) ^ (P - 3) := by
    have h : (2 : ℤ) ^ P = (2 : ℤ) ^ (P - 3) * (2 : ℤ) ^ 3 := by
      rw [← pow_add]
      congr 1
      omega
    rw [h]; ring
  have e2 : (2 : ℤ) ^ (P - 1) = 4 * (2 : ℤ) ^ (P - 3) := by
    rw [show P - 1 = (P - 3) + 2 by omega, pow_add]; ring
  have e3 : (2 : ℤ) ^ (P - 2) = 2 * (2 : ℤ) ^ (P - 3) := by
    rw [show P - 2 = (P - 3) + 1 by omega, pow_add]; ring
  have h32 : (32 : ℤ) ≤ (2 : ℤ) ^ (P - 3) := by
    have h : (2 : ℤ) ^ 5 ≤ (2 : ℤ) ^ (P - 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h
    exact h
  exact ⟨h32, e1, e2, e3⟩

/-- Near-case data extracted from a sibling clock tuple with q <= p. -/
theorem near_data {P h m d p q : ℕ} {B w : ℤ}
    (htup : SiblingClockTuple P h m d p q B w) (hqp : q ≤ p) :
    p = P ∧ d ≤ P
      ∧ w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q))
          + B + (2 : ℤ) ^ (P - q) = 0
      ∧ B + (2 : ℤ) ^ (P - q)
          ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) - (3 : ℤ) ^ d
            - (2 : ℤ) ^ P + (2 : ℤ) ^ (P - q)
      ∧ (2 : ℤ) ^ (P - q) ≤ (2 : ℤ) ^ (P + m - q)
      ∧ (2 : ℤ) ^ (P - q) ≤ (2 : ℤ) ^ P
      ∧ 0 < (2 : ℤ) ^ (P - q) := by
  obtain ⟨hdp, hmax, _hB1, hB2, heq⟩ := htup
  have hp : p = P := by
    have : max p q = p := Nat.max_eq_left hqp
    omega
  rw [hp] at heq hB2
  have hqP : q ≤ P := by omega
  have eu : (2 : ℤ) ^ P = (2 : ℤ) ^ q * (2 : ℤ) ^ (P - q) := by
    rw [← pow_add]
    congr 1
    omega
  have et : (2 : ℤ) ^ m * (2 : ℤ) ^ (P - q) = (2 : ℤ) ^ (P + m - q) := by
    rw [← pow_add]
    congr 1
    omega
  have hqpos : (0 : ℤ) < (2 : ℤ) ^ q := by positivity
  have key : (3 : ℤ) ^ (h + 2 + d) * w + B
      = (2 : ℤ) ^ (P + m - q) * w - (2 : ℤ) ^ (P - q) := by
    apply mul_right_cancel₀ hqpos.ne'
    calc ((3 : ℤ) ^ (h + 2 + d) * w + B) * (2 : ℤ) ^ q
        = ((2 : ℤ) ^ m * w - 1) * (2 : ℤ) ^ P := heq
      _ = ((2 : ℤ) ^ (P + m - q) * w - (2 : ℤ) ^ (P - q)) * (2 : ℤ) ^ q := by
          rw [← et, eu]; ring
  have heq' : w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q))
      + B + (2 : ℤ) ^ (P - q) = 0 := by
    linear_combination key
  have hbound : B + (2 : ℤ) ^ (P - q)
      ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) - (3 : ℤ) ^ d
        - (2 : ℤ) ^ P + (2 : ℤ) ^ (P - q) := by
    have hexp : (3 : ℤ) ^ d * ((2 : ℤ) ^ (P - d) - 1)
        = (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) - (3 : ℤ) ^ d := by ring
    rw [hexp] at hB2
    linarith [hB2]
  refine ⟨hp, by omega, heq', hbound, ?_, ?_, by positivity⟩
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  · exact pow_le_pow_right₀ (by norm_num) (by omega)


/-- Same-sign positive near case: w > 0, D < 0, conditional on Hpos
    (sharpened gap hypothesis, n-8ffd431b28) off the exceptions
    a in {3,5}, which are handled exactly. Conclusion w <= wplus. -/
theorem near_same_sign_pos_le {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hqp : q ≤ p) (hw : 0 < w)
    (hD : (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) < 0)
    (hHpos : h + 2 + d ∉ ({3, 5} : Finset ℕ) →
      5 * (3 : ℤ) ^ (h + 2 + d)
        < 2 * ((2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + d))
          * (2 : ℤ) ^ (h + 2 + d)) :
    w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  obtain ⟨_hp, hdP, heq, hbound, hu_t, hu_P, hu_pos⟩ := near_data htup hqp
  obtain ⟨hX32, h2P, h2Pm1, h2Pm2⟩ := pow_two_bounds hP
  apply le_wplus_of_13le
  -- E = 2^t - 3^a > 0, w * E = B + u
  have hEpos : 0 < (2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + d) := by
    linarith [hD]
  have hwE : w * ((2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + d))
      = B + (2 : ℤ) ^ (P - q) := by
    linear_combination -heq
  have h3d : (0 : ℤ) < (3 : ℤ) ^ d := by positivity
  have hbound_loose : B + (2 : ℤ) ^ (P - q)
      ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) := by
    linarith [hbound, hu_P, h3d]
  by_cases ha35 : h + 2 + d = 3 ∨ h + 2 + d = 5
  · -- Exceptions a = 3, 5 exact.
    rcases ha35 with ha | ha
    · -- a = 3: d <= 1, t >= 5
      have hd1 : d ≤ 1 := by omega
      have h3a : (3 : ℤ) ^ (h + 2 + d) = 27 := by rw [ha]; norm_num
      have ht5 : 5 ≤ P + m - q := by
        by_contra hcon
        push_neg at hcon
        have hle : (2 : ℤ) ^ (P + m - q) ≤ 16 := by
          have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
            (show P + m - q ≤ 4 by omega)
          norm_num at this
          exact this
        rw [h3a] at hEpos
        linarith
      interval_cases d
      · -- d = 0
        by_cases ht : P + m - q = 5
        · have hE : (2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + 0) = 5 := by
            rw [ht]; norm_num [ha]
          have hu : (2 : ℤ) ^ (P - q) ≤ 32 := by
            have := hu_t; rw [ht] at this; norm_num at this; exact this
          rw [hE] at hwE
          norm_num at hbound
          omega
        · have hE37 : 37 ≤ (2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + 0) := by
            have hge : (64 : ℤ) ≤ (2 : ℤ) ^ (P + m - q) := by
              have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
                (show 6 ≤ P + m - q by omega)
              norm_num at this
              exact this
            rw [show (3 : ℤ) ^ (h + 2 + 0) = 27 by rw [ha]; norm_num]
            linarith
          have h37w : 37 * w ≤ B + (2 : ℤ) ^ (P - q) := by
            rw [← hwE]
            have hmul := mul_le_mul_of_nonneg_left hE37 hw.le
            linarith [hmul]
          norm_num at hbound_loose
          omega
      · -- d = 1
        by_cases ht : P + m - q = 5
        · have hE : (2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + 1) = 5 := by
            rw [ht]; norm_num [ha]
          have hu : (2 : ℤ) ^ (P - q) ≤ 32 := by
            have := hu_t; rw [ht] at this; norm_num at this; exact this
          rw [hE] at hwE
          have hPd : (2 : ℤ) ^ (P - 1) = 4 * (2 : ℤ) ^ (P - 3) := h2Pm1
          norm_num at hbound
          omega
        · have hE37 : 37 ≤ (2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + 1) := by
            have hge : (64 : ℤ) ≤ (2 : ℤ) ^ (P + m - q) := by
              have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
                (show 6 ≤ P + m - q by omega)
              norm_num at this
              exact this
            rw [show (3 : ℤ) ^ (h + 2 + 1) = 27 by rw [ha]; norm_num]
            linarith
          have h37w : 37 * w ≤ B + (2 : ℤ) ^ (P - q) := by
            rw [← hwE]
            have hmul := mul_le_mul_of_nonneg_left hE37 hw.le
            linarith [hmul]
          have hPd : (2 : ℤ) ^ (P - 1) = 4 * (2 : ℤ) ^ (P - 3) := h2Pm1
          norm_num at hbound_loose
          omega
    · -- a = 5: d <= 3, t >= 8
      have hd3 : d ≤ 3 := by omega
      have h3a : (3 : ℤ) ^ (h + 2 + d) = 243 := by rw [ha]; norm_num
      have ht8 : 8 ≤ P + m - q := by
        by_contra hcon
        push_neg at hcon
        have hle : (2 : ℤ) ^ (P + m - q) ≤ 128 := by
          have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
            (show P + m - q ≤ 7 by omega)
          norm_num at this
          exact this
        rw [h3a] at hEpos
        linarith
      by_cases ht : P + m - q = 8
      · have hE : (2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + d) = 13 := by
          rw [ht, h3a]; norm_num
        have hu : (2 : ℤ) ^ (P - q) ≤ 256 := by
          have := hu_t; rw [ht] at this; norm_num at this; exact this
        rw [hE] at hwE
        interval_cases d <;> norm_num at hbound ⊢ <;> omega
      · have hE269 : 269 ≤ (2 : ℤ) ^ (P + m - q) - (3 : ℤ) ^ (h + 2 + d) := by
          have hge : (512 : ℤ) ≤ (2 : ℤ) ^ (P + m - q) := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
              (show 9 ≤ P + m - q by omega)
            norm_num at this
            exact this
          rw [h3a]; linarith
        have h269w : 269 * w ≤ B + (2 : ℤ) ^ (P - q) := by
          rw [← hwE]
          have hmul := mul_le_mul_of_nonneg_left hE269 hw.le
          linarith [hmul]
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
      generic_bound hw h3d (by positivity) (by positivity) hH
        (by rw [hwE]; exact hbound_loose) hCR hA
    omega


/-- Same-sign negative near case: w < 0, D > 0, conditional on Hneg
    (sharpened gap hypothesis, n-8ffd431b28) off the exceptions
    a in {2,3,4}, which are handled exactly. Conclusion -wminus <= w. -/
theorem near_same_sign_neg_le {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hqp : q ≤ p) (hw : w < 0)
    (hD : 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q))
    (hHneg : h + 2 + d ∉ ({2, 3, 4} : Finset ℕ) →
      13 * (3 : ℤ) ^ (h + 2 + d)
        < 2 * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q))
          * (2 : ℤ) ^ (h + 2 + d)) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w := by
  obtain ⟨_hp, hdP, heq, hbound, hu_t, hu_P, hu_pos⟩ := near_data htup hqp
  obtain ⟨hX32, h2P, h2Pm1, h2Pm2⟩ := pow_two_bounds hP
  have hY : (0 : ℤ) < -w := by linarith
  have hYD : (-w) * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q))
      = B + (2 : ℤ) ^ (P - q) := by
    linear_combination -heq
  have h3d : (0 : ℤ) < (3 : ℤ) ^ d := by positivity
  have hbound_loose : B + (2 : ℤ) ^ (P - q)
      ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) := by
    linarith [hbound, hu_P, h3d]
  have htarget : 17 * (-w) ≤ 10 * (2 : ℤ) ^ (P - 3) + 55 := by
    by_cases ha234 : h + 2 + d = 2 ∨ h + 2 + d = 3 ∨ h + 2 + d = 4
    · rcases ha234 with ha | ha | ha
      · -- a = 2: d = 0, t <= 3, D >= 1, u <= 8
        have hd0 : d = 0 := by omega
        subst hd0
        have h3a : (3 : ℤ) ^ (h + 2 + 0) = 9 := by rw [ha]; norm_num
        have ht3 : P + m - q ≤ 3 := by
          by_contra hcon
          push_neg at hcon
          have hge : (16 : ℤ) ≤ (2 : ℤ) ^ (P + m - q) := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
              (show 4 ≤ P + m - q by omega)
            norm_num at this
            exact this
          rw [h3a] at hD
          linarith
        have hD1 : 1 ≤ (3 : ℤ) ^ (h + 2 + 0) - (2 : ℤ) ^ (P + m - q) := by
          have hle : (2 : ℤ) ^ (P + m - q) ≤ 8 := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht3
            norm_num at this
            exact this
          rw [h3a]; linarith
        have hu : (2 : ℤ) ^ (P - q) ≤ 8 := by
          have hle : (2 : ℤ) ^ (P + m - q) ≤ 8 := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht3
            norm_num at this
            exact this
          linarith [hu_t, hle]
        have h1Y : 1 * (-w) ≤ B + (2 : ℤ) ^ (P - q) := by
          rw [← hYD]
          have hmul := mul_le_mul_of_nonneg_left hD1 hY.le
          linarith [hmul]
        norm_num at hbound
        omega
      · -- a = 3: d <= 1, t <= 4, D >= 11, u <= 16
        have hd1 : d ≤ 1 := by omega
        have h3a : (3 : ℤ) ^ (h + 2 + d) = 27 := by rw [ha]; norm_num
        have ht4 : P + m - q ≤ 4 := by
          by_contra hcon
          push_neg at hcon
          have hge : (32 : ℤ) ≤ (2 : ℤ) ^ (P + m - q) := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
              (show 5 ≤ P + m - q by omega)
            norm_num at this
            exact this
          rw [h3a] at hD
          linarith
        have hD11 : 11 ≤ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) := by
          have hle : (2 : ℤ) ^ (P + m - q) ≤ 16 := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht4
            norm_num at this
            exact this
          rw [h3a]; linarith
        have hu : (2 : ℤ) ^ (P - q) ≤ 16 := by
          have hle : (2 : ℤ) ^ (P + m - q) ≤ 16 := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht4
            norm_num at this
            exact this
          linarith [hu_t, hle]
        have h11Y : 11 * (-w) ≤ B + (2 : ℤ) ^ (P - q) := by
          rw [← hYD]
          have := mul_le_mul_of_nonneg_left hD11 hY.le
          linarith [this]
        interval_cases d <;> norm_num at hbound ⊢ <;> omega
      · -- a = 4: d <= 2, t <= 6
        have hd2 : d ≤ 2 := by omega
        have h3a : (3 : ℤ) ^ (h + 2 + d) = 81 := by rw [ha]; norm_num
        have ht6 : P + m - q ≤ 6 := by
          by_contra hcon
          push_neg at hcon
          have hge : (128 : ℤ) ≤ (2 : ℤ) ^ (P + m - q) := by
            have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
              (show 7 ≤ P + m - q by omega)
            norm_num at this
            exact this
          rw [h3a] at hD
          linarith
        by_cases ht : P + m - q = 6
        · have hD17 : (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) = 17 := by
            rw [ht, h3a]; norm_num
          have hu : (2 : ℤ) ^ (P - q) ≤ 64 := by
            have := hu_t; rw [ht] at this; norm_num at this; exact this
          rw [hD17] at hYD
          interval_cases d <;> norm_num at hbound ⊢ <;> omega
        · have hD49 : 49 ≤ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) := by
            have hle : (2 : ℤ) ^ (P + m - q) ≤ 32 := by
              have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
                (show P + m - q ≤ 5 by omega)
              norm_num at this
              exact this
            rw [h3a]; linarith
          have h49Y : 49 * (-w) ≤ B + (2 : ℤ) ^ (P - q) := by
            rw [← hYD]
            have := mul_le_mul_of_nonneg_left hD49 hY.le
            linarith [this]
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
        generic_bound hY h3d (by positivity) (by positivity) hH
          (by rw [hYD]; exact hbound_loose) hCR hA
      omega
  have hle := le_wminus_of_17le hP htarget
  linarith [hle]

/-- Same-sign near assembly: conditional on Hpos/Hneg (n-8ffd431b28),
    a near tuple in a same-sign case lies in [-wminus, wplus].
    Far/opposite cases and their assembly remain owed
    (lean-cdc303bbd64b held externally). -/
theorem near_same_sign_range {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hqp : q ≤ p)
    (hHpos : ∀ a t : ℕ, a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg : ∀ a t : ℕ, a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a)
    (hsame : (0 < w ∧ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q) < 0)
      ∨ (w < 0 ∧ 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ (P + m - q))) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  rcases hsame with ⟨hw, hD⟩ | ⟨hw, hD⟩
  · have hupper := near_same_sign_pos_le hP htup hqp hw hD
      (fun hmem => hHpos _ _ hmem (by linarith [hD]))
    have hnonneg : (0 : ℤ) ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
      positivity
    exact ⟨by linarith, hupper⟩
  · have hlower := near_same_sign_neg_le hP htup hqp hw hD
      (fun hmem => hHneg _ _ hmem (by linarith [hD]))
    have hnonneg : (0 : ℤ) ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
      positivity
    exact ⟨hlower, by linarith⟩

end Collatz.Community.Ledger.SiblingExactRangeSameSign
