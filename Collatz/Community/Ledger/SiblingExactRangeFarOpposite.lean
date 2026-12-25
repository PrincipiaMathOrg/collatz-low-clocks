import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingExactRangeSameSign
import Collatz.Community.Ledger.SiblingExactRangeAssembly

/- Sibling exact range: far/opposite discharge (lean-f, lean-a61dbf628a74).
   lean-cdc303bbd64b SiblingFarOppositeUniform was done-not-landed
   (scratch d750decad ok=false) when this was written, so the far and
   opposite-sign hypotheses of SiblingExactRangeAssembly.
   full_range_conditional are discharged here directly, not duplicated
   from a landed file.
   Opposite sign (near and middle): w * |D| <= 2^d from B >= -2^d, then
   Hneg (coeff 13) / Hpos (coeff 5) of n-8ffd431b28 plus the sharpened
   four_pow_le (4^d <= 3*3^d*2^(P-3) for d <= P, P >= 8) give
   117*w < 24*X resp. 45*(-w) < 24*X, X = 2^(P-3); small-a exceptions
   exact. No stronger Hopp is assumed (the 13-coefficient analogue for
   E = 2^t - 3^a would be false at a = 5, t = 8, E = 13).
   Far (p+m < q): direct coefficient bound, 17*(-w) <= 8*X+38, hence
   -w < wminus. D = 0 is impossible (3^a <> 2^t for a >= 2); w = 0 is
   trivial. Full range is conditional only on Hpos/Hneg.
   No Step/S claim, no logs/Rhin in Lean; absorption NOT asserted;
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.SiblingExactRangeFarOpposite

open SiblingClockParametric

/-- Power comparisons used for the far case d = P-1, P. -/
theorem two_pow_le_three_pow {P : ℕ} (hP : 8 ≤ P) :
    (2 : ℤ) ^ (P + 1) ≤ (3 : ℤ) ^ P
      ∧ (2 : ℤ) ^ (P + 3) ≤ (3 : ℤ) ^ (P + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, P = r + 8 := ⟨P - 8, by omega⟩
  have h23 : (2 : ℤ) ^ r ≤ (3 : ℤ) ^ r :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) r
  have h3r : (0 : ℤ) < (3 : ℤ) ^ r := by positivity
  constructor
  · rw [show r + 8 + 1 = r + 9 by omega, pow_add, pow_add]
    norm_num
    nlinarith [h23, h3r]
  · rw [show r + 8 + 3 = r + 11 by omega, show r + 8 + 1 = r + 9 by omega,
      pow_add, pow_add]
    norm_num
    nlinarith [h23, h3r]

/-- Sharpened bound 4^d <= 3*3^d*2^(P-3) for d <= P, P >= 8. -/
theorem four_pow_le {d P : ℕ} (hP : 8 ≤ P) (hd : d ≤ P) :
    (4 : ℤ) ^ d ≤ 3 * (3 : ℤ) ^ d * (2 : ℤ) ^ (P - 3) := by
  have e4 : (4 : ℤ) ^ d = (2 : ℤ) ^ d * (2 : ℤ) ^ d := by
    rw [← pow_add, show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]
    congr 1
    omega
  by_cases hd2 : d ≤ P - 2
  · have h1 : (2 : ℤ) ^ d ≤ (3 : ℤ) ^ d :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) d
    have h2 : (2 : ℤ) ^ d ≤ 3 * (2 : ℤ) ^ (P - 3) := by
      calc (2 : ℤ) ^ d ≤ (2 : ℤ) ^ (P - 2) :=
            pow_le_pow_right₀ (by norm_num) hd2
        _ = 2 * (2 : ℤ) ^ (P - 3) := by
            rw [show P - 2 = (P - 3) + 1 by omega, pow_add]; ring
        _ ≤ 3 * (2 : ℤ) ^ (P - 3) := by
            have : (0 : ℤ) < (2 : ℤ) ^ (P - 3) := by positivity
            linarith
    calc (4 : ℤ) ^ d = (2 : ℤ) ^ d * (2 : ℤ) ^ d := e4
      _ ≤ (3 : ℤ) ^ d * (3 * (2 : ℤ) ^ (P - 3)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 3 * (3 : ℤ) ^ d * (2 : ℤ) ^ (P - 3) := by ring
  · obtain ⟨hA, hB⟩ := two_pow_le_three_pow hP
    by_cases hdP : d = P
    · rw [hdP]
      have e : (4 : ℤ) ^ P = (2 : ℤ) ^ (P + 3) * (2 : ℤ) ^ (P - 3) := by
        rw [← pow_add, show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]
        congr 1
        omega
      have eR : 3 * (3 : ℤ) ^ P * (2 : ℤ) ^ (P - 3)
          = (3 : ℤ) ^ (P + 1) * (2 : ℤ) ^ (P - 3) := by
        rw [pow_succ']
      rw [e, eR]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    · have hd1 : d = P - 1 := by omega
      rw [hd1]
      have e : (4 : ℤ) ^ (P - 1) = (2 : ℤ) ^ (P + 1) * (2 : ℤ) ^ (P - 3) := by
        rw [← pow_add, show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]
        congr 1
        omega
      have eR : 3 * (3 : ℤ) ^ (P - 1) * (2 : ℤ) ^ (P - 3)
          = (3 : ℤ) ^ P * (2 : ℤ) ^ (P - 3) := by
        have h3P : (3 : ℤ) ^ P = 3 * (3 : ℤ) ^ (P - 1) := by
          conv_lhs => rw [show P = (P - 1) + 1 by omega]
          exact pow_succ' _ _
        rw [h3P]
      rw [e, eR]
      exact mul_le_mul_of_nonneg_right hA (by positivity)

/-- 3^a <> 2^t for a >= 2, so D = 3^a - 2^t is never zero. -/
theorem three_pow_ne_two_pow {a t : ℕ} (ha : 2 ≤ a) :
    (3 : ℤ) ^ a ≠ (2 : ℤ) ^ t := by
  intro h
  have hNat : (3 : ℕ) ^ a = (2 : ℕ) ^ t := by exact_mod_cast h
  have hdvd : 3 ∣ (2 : ℕ) ^ t := by
    rw [← hNat]
    exact dvd_pow_self 3 (by omega)
  have h32 : 3 ∣ (2 : ℕ) :=
    Nat.Prime.dvd_of_dvd_pow (by norm_num) hdvd
  norm_num at h32

/-- Abstract opposite-positive bound: w > 0, D = 3^a - 2^t > 0,
    w*D <= 2^d, conditional on Hneg off a in {2,3,4}. -/
theorem opp_pos_le {P h d t : ℕ} {w : ℤ}
    (hP : 8 ≤ P) (hdP : d ≤ P) (hw : 0 < w)
    (hD : 0 < (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ t)
    (hmul : w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ t) ≤ (2 : ℤ) ^ d)
    (hHneg : h + 2 + d ∉ ({2, 3, 4} : Finset ℕ) →
      13 * (3 : ℤ) ^ (h + 2 + d)
        < 2 * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ t)
          * (2 : ℤ) ^ (h + 2 + d)) :
    w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  obtain ⟨hX32, _h2P, _h2Pm1, _h2Pm2⟩ :=
    SiblingExactRangeSameSign.pow_two_bounds hP
  apply SiblingExactRangeSameSign.le_wplus_of_13le
  by_cases ha : h + 2 + d = 2 ∨ h + 2 + d = 3 ∨ h + 2 + d = 4
  · have hd2 : d ≤ 2 := by omega
    have h2d : (2 : ℤ) ^ d ≤ 4 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) hd2
      norm_num at this
      exact this
    have hD1 : (1 : ℤ) ≤ (3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ t := by omega
    have hw4 : w ≤ 4 := by
      have hle := le_mul_of_one_le_right hw.le hD1
      linarith [hle, hmul, h2d]
    linarith [hw4, hX32]
  · have hmem : h + 2 + d ∉ ({2, 3, 4} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hH := hHneg hmem
    have hA : (3 : ℤ) ^ (h + 2 + d) = 9 * (3 : ℤ) ^ d * (3 : ℤ) ^ h := by
      rw [show h + 2 + d = d + h + 2 by omega, pow_add, pow_add]
      ring
    have hC : (2 : ℤ) ^ (h + 2 + d) = 4 * (2 : ℤ) ^ h * (2 : ℤ) ^ d := by
      rw [show h + 2 + d = h + d + 2 by omega, pow_add, pow_add]
      ring
    have e4 : (4 : ℤ) ^ d = (2 : ℤ) ^ d * (2 : ℤ) ^ d := by
      rw [← pow_add, show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]
      congr 1
      omega
    have step1 : (13 * (3 : ℤ) ^ (h + 2 + d)) * w
        < (2 * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ t)
          * (2 : ℤ) ^ (h + 2 + d)) * w :=
      mul_lt_mul_of_pos_right hH hw
    have step2 : (2 * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ t)
          * (2 : ℤ) ^ (h + 2 + d)) * w
        ≤ 8 * (2 : ℤ) ^ h * (4 : ℤ) ^ d := by
      calc (2 * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ t)
              * (2 : ℤ) ^ (h + 2 + d)) * w
          = (2 * (2 : ℤ) ^ (h + 2 + d))
            * (w * ((3 : ℤ) ^ (h + 2 + d) - (2 : ℤ) ^ t)) := by ring
        _ ≤ (2 * (2 : ℤ) ^ (h + 2 + d)) * (2 : ℤ) ^ d :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = 8 * (2 : ℤ) ^ h * (4 : ℤ) ^ d := by rw [hC, e4]; ring
    have step3 : 8 * (2 : ℤ) ^ h * (4 : ℤ) ^ d
        ≤ 24 * (3 : ℤ) ^ d * (3 : ℤ) ^ h * (2 : ℤ) ^ (P - 3) := by
      have h2h : (2 : ℤ) ^ h ≤ (3 : ℤ) ^ h :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) h
      have hprod := mul_le_mul h2h (four_pow_le hP hdP)
        (by positivity) (by positivity)
      ring_nf at hprod ⊢
      linarith [hprod]
    rw [hA] at step1
    have hpos : (0 : ℤ) < (3 : ℤ) ^ d * (3 : ℤ) ^ h := by positivity
    have hkey : 117 * w < 24 * (2 : ℤ) ^ (P - 3) := by
      apply lt_of_mul_lt_mul_left _ hpos.le
      ring_nf at step1 step2 step3 ⊢
      linarith [step1, step2, step3]
    omega

/-- Abstract opposite-negative bound: w < 0, E = 2^t - 3^a > 0,
    (-w)*E <= 2^d, conditional on Hpos off a in {3,5}. -/
theorem opp_neg_le {P h d t : ℕ} {w : ℤ}
    (hP : 8 ≤ P) (hdP : d ≤ P) (hw : w < 0)
    (hE : 0 < (2 : ℤ) ^ t - (3 : ℤ) ^ (h + 2 + d))
    (hmul : (-w) * ((2 : ℤ) ^ t - (3 : ℤ) ^ (h + 2 + d)) ≤ (2 : ℤ) ^ d)
    (hHpos : h + 2 + d ∉ ({3, 5} : Finset ℕ) →
      5 * (3 : ℤ) ^ (h + 2 + d)
        < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ (h + 2 + d))
          * (2 : ℤ) ^ (h + 2 + d)) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w := by
  obtain ⟨hX32, _h2P, _h2Pm1, _h2Pm2⟩ :=
    SiblingExactRangeSameSign.pow_two_bounds hP
  have hY : (0 : ℤ) < -w := by linarith
  have htarget : 17 * (-w) ≤ 10 * (2 : ℤ) ^ (P - 3) + 55 := by
    by_cases ha : h + 2 + d = 3 ∨ h + 2 + d = 5
    · have hd3 : d ≤ 3 := by omega
      have h2d : (2 : ℤ) ^ d ≤ 8 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) hd3
        norm_num at this
        exact this
      have hE1 : (1 : ℤ) ≤ (2 : ℤ) ^ t - (3 : ℤ) ^ (h + 2 + d) := by omega
      have hY8 : -w ≤ 8 := by
        have hle := le_mul_of_one_le_right hY.le hE1
        linarith [hle, hmul, h2d]
      linarith [hY8, hX32]
    · have hmem : h + 2 + d ∉ ({3, 5} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hH := hHpos hmem
      have hA : (3 : ℤ) ^ (h + 2 + d) = 9 * (3 : ℤ) ^ d * (3 : ℤ) ^ h := by
        rw [show h + 2 + d = d + h + 2 by omega, pow_add, pow_add]
        ring
      have hC : (2 : ℤ) ^ (h + 2 + d) = 4 * (2 : ℤ) ^ h * (2 : ℤ) ^ d := by
        rw [show h + 2 + d = h + d + 2 by omega, pow_add, pow_add]
        ring
      have e4 : (4 : ℤ) ^ d = (2 : ℤ) ^ d * (2 : ℤ) ^ d := by
        rw [← pow_add, show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]
        congr 1
        omega
      have step1 : (5 * (3 : ℤ) ^ (h + 2 + d)) * (-w)
          < (2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ (h + 2 + d))
            * (2 : ℤ) ^ (h + 2 + d)) * (-w) :=
        mul_lt_mul_of_pos_right hH hY
      have step2 : (2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ (h + 2 + d))
            * (2 : ℤ) ^ (h + 2 + d)) * (-w)
          ≤ 8 * (2 : ℤ) ^ h * (4 : ℤ) ^ d := by
        calc (2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ (h + 2 + d))
                * (2 : ℤ) ^ (h + 2 + d)) * (-w)
            = (2 * (2 : ℤ) ^ (h + 2 + d))
              * ((-w) * ((2 : ℤ) ^ t - (3 : ℤ) ^ (h + 2 + d))) := by ring
          _ ≤ (2 * (2 : ℤ) ^ (h + 2 + d)) * (2 : ℤ) ^ d :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = 8 * (2 : ℤ) ^ h * (4 : ℤ) ^ d := by rw [hC, e4]; ring
      have step3 : 8 * (2 : ℤ) ^ h * (4 : ℤ) ^ d
          ≤ 24 * (3 : ℤ) ^ d * (3 : ℤ) ^ h * (2 : ℤ) ^ (P - 3) := by
        have h2h : (2 : ℤ) ^ h ≤ (3 : ℤ) ^ h :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) h
        have hprod := mul_le_mul h2h (four_pow_le hP hdP)
          (by positivity) (by positivity)
        ring_nf at hprod ⊢
        linarith [hprod]
      rw [hA] at step1
      have hpos : (0 : ℤ) < (3 : ℤ) ^ d * (3 : ℤ) ^ h := by positivity
      have hkey : 45 * (-w) < 24 * (2 : ℤ) ^ (P - 3) := by
        apply lt_of_mul_lt_mul_left _ hpos.le
        ring_nf at step1 step2 step3 ⊢
        linarith [step1, step2, step3]
      omega
  have hle := SiblingExactRangeSameSign.le_wminus_of_17le hP htarget
  linarith [hle]

set_option maxHeartbeats 800000 in
/-- Far case p+m < q: w <= 0 and -w < wminus, no gap hypothesis. -/
theorem far_range {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hfar : p + m < q) :
    w ≤ 0 ∧ -w < (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
  obtain ⟨hdp, hmax, hB1, hB2, heq⟩ := htup
  obtain ⟨hX32, h2P, _h2Pm1, h2Pm2⟩ :=
    SiblingExactRangeSameSign.pow_two_bounds hP
  have hpq : p < q := by omega
  have hq : q = P := by
    have : max p q = q := Nat.max_eq_right hpq.le
    omega
  have hdP : d ≤ P := by omega
  have hms : m < q - p := by omega
  have eP : (2 : ℤ) ^ q = (2 : ℤ) ^ p * (2 : ℤ) ^ (q - p) := by
    rw [← pow_add]
    congr 1
    omega
  have hppos : (0 : ℤ) < (2 : ℤ) ^ p := by positivity
  have key : ((3 : ℤ) ^ (h + 2 + d) * w + B) * (2 : ℤ) ^ (q - p)
      = (2 : ℤ) ^ m * w - 1 := by
    apply mul_right_cancel₀ hppos.ne'
    calc (((3 : ℤ) ^ (h + 2 + d) * w + B) * (2 : ℤ) ^ (q - p))
          * (2 : ℤ) ^ p
        = ((3 : ℤ) ^ (h + 2 + d) * w + B) * (2 : ℤ) ^ q := by
          rw [eP]; ring
      _ = ((2 : ℤ) ^ m * w - 1) * (2 : ℤ) ^ p := heq
  -- Scaled equation: w * C + B * 2^(q-p) + 1 = 0, C = 3^a*2^(q-p) - 2^m.
  have heq' : w * ((3 : ℤ) ^ (h + 2 + d) * (2 : ℤ) ^ (q - p)
        - (2 : ℤ) ^ m) + B * (2 : ℤ) ^ (q - p) + 1 = 0 := by
    linear_combination key
  have hA : (3 : ℤ) ^ (h + 2 + d) = 9 * (3 : ℤ) ^ d * (3 : ℤ) ^ h := by
    rw [show h + 2 + d = d + h + 2 by omega, pow_add, pow_add]
    ring
  have h3h : (1 : ℤ) ≤ (3 : ℤ) ^ h := by
    have : (0 : ℤ) < (3 : ℤ) ^ h := by positivity
    omega
  have h3d : (1 : ℤ) ≤ (3 : ℤ) ^ d := by
    have : (0 : ℤ) < (3 : ℤ) ^ d := by positivity
    omega
  have hspos : (0 : ℤ) < (2 : ℤ) ^ (q - p) := by positivity
  have h2ms : (2 : ℤ) ^ m < (2 : ℤ) ^ (q - p) :=
    pow_lt_pow_right₀ (by norm_num) hms
  have hCpos : (0 : ℤ) < (3 : ℤ) ^ (h + 2 + d) * (2 : ℤ) ^ (q - p)
      - (2 : ℤ) ^ m := by
    have h1 : (2 : ℤ) ^ (q - p)
        ≤ (3 : ℤ) ^ (h + 2 + d) * (2 : ℤ) ^ (q - p) := by
      have h3a : (1 : ℤ) ≤ (3 : ℤ) ^ (h + 2 + d) := by
        have : (0 : ℤ) < (3 : ℤ) ^ (h + 2 + d) := by positivity
        omega
      nlinarith [h3a, hspos]
    linarith [h1, h2ms]
  -- w <= 0
  have hw0 : w ≤ 0 := by
    by_contra hcon
    push_neg at hcon
    have hwC : w * ((3 : ℤ) ^ (h + 2 + d) * (2 : ℤ) ^ (q - p)
        - (2 : ℤ) ^ m) ≤ (2 : ℤ) ^ d * (2 : ℤ) ^ (q - p) := by
      have hB : B * (2 : ℤ) ^ (q - p)
          ≥ -((2 : ℤ) ^ d * (2 : ℤ) ^ (q - p)) := by
        have := mul_le_mul_of_nonneg_right hB1 hspos.le
        linarith [this]
      linarith [heq', hB]
    have hCbig : (2 : ℤ) ^ d * (2 : ℤ) ^ (q - p)
        < (3 : ℤ) ^ (h + 2 + d) * (2 : ℤ) ^ (q - p) - (2 : ℤ) ^ m := by
      have h23 : (2 : ℤ) ^ d ≤ (3 : ℤ) ^ d :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) d
      have hstep : (2 : ℤ) ^ d * (2 : ℤ) ^ (q - p)
          < (9 * (3 : ℤ) ^ d * (3 : ℤ) ^ h - 1) * (2 : ℤ) ^ (q - p) := by
        apply mul_lt_mul_of_pos_right _ hspos
        nlinarith [h23, h3d, h3h]
      rw [hA]
      have h2m : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ (q - p) := h2ms.le
      nlinarith [hstep, h2m, hspos]
    have hwC2 : (3 : ℤ) ^ (h + 2 + d) * (2 : ℤ) ^ (q - p) - (2 : ℤ) ^ m
        ≤ w * ((3 : ℤ) ^ (h + 2 + d) * (2 : ℤ) ^ (q - p)
          - (2 : ℤ) ^ m) :=
      le_mul_of_one_le_left hCpos.le (by omega)
    linarith [hwC, hCbig, hwC2]
  -- Y = -w bound: 17*Y <= 8*X + 38, X = 2^(P-3)
  have hB2' : B ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (p - d) - (3 : ℤ) ^ d
      - (2 : ℤ) ^ p := by
    have hexp : (3 : ℤ) ^ d * ((2 : ℤ) ^ (p - d) - 1)
        = (3 : ℤ) ^ d * (2 : ℤ) ^ (p - d) - (3 : ℤ) ^ d := by ring
    rw [hexp] at hB2
    linarith [hB2]
  have hYbound : (-w) * ((3 : ℤ) ^ (h + 2 + d) * (2 : ℤ) ^ (q - p)
        - (2 : ℤ) ^ m) ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) := by
    have hmul := mul_le_mul_of_nonneg_right hB2' hspos.le
    have e1 : (2 : ℤ) ^ (p - d) * (2 : ℤ) ^ (q - p) = (2 : ℤ) ^ (P - d) := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : (2 : ℤ) ^ p * (2 : ℤ) ^ (q - p) = (2 : ℤ) ^ P := by
      rw [← pow_add]
      congr 1
      omega
    have hstep : ((3 : ℤ) ^ d * (2 : ℤ) ^ (p - d) - (3 : ℤ) ^ d
          - (2 : ℤ) ^ p) * (2 : ℤ) ^ (q - p)
        = (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) - (3 : ℤ) ^ d * (2 : ℤ) ^ (q - p)
          - (2 : ℤ) ^ P := by
      linear_combination (3 : ℤ) ^ d * e1 - e2
    rw [hstep] at hmul
    have hnn : (1 : ℤ) ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (q - p) := by
      nlinarith [h3d, hspos]
    have h2P1 : (1 : ℤ) ≤ (2 : ℤ) ^ P := by
      have : (0 : ℤ) < (2 : ℤ) ^ P := by positivity
      omega
    linarith [heq', hmul, hnn, h2P1]
  -- Coefficient lower bound K = 2^(q-p-1) * (18*3^h*3^d - 1) <= C
  have hs1 : 1 ≤ q - p := by omega
  have h2s : (2 : ℤ) ^ (q - p) = 2 * (2 : ℤ) ^ (q - p - 1) := by
    calc (2 : ℤ) ^ (q - p) = (2 : ℤ) ^ ((q - p - 1) + 1) := by
          congr 1
          omega
      _ = 2 * (2 : ℤ) ^ (q - p - 1) := by rw [pow_add]; ring
  have hKle : (2 : ℤ) ^ (q - p - 1) * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1)
      ≤ (3 : ℤ) ^ (h + 2 + d) * (2 : ℤ) ^ (q - p) - (2 : ℤ) ^ m := by
    have h2m : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ (q - p - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 : ℤ) ^ (q - p - 1) * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1)
        = 18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d * (2 : ℤ) ^ (q - p - 1)
          - (2 : ℤ) ^ (q - p - 1) := by ring
      _ ≤ 18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d * (2 : ℤ) ^ (q - p - 1)
          - (2 : ℤ) ^ m := by linarith [h2m]
      _ = (3 : ℤ) ^ (h + 2 + d) * (2 : ℤ) ^ (q - p) - (2 : ℤ) ^ m := by
          linear_combination (-(2 : ℤ) ^ (q - p)) * hA
            - (9 * (3 : ℤ) ^ d * (3 : ℤ) ^ h) * h2s
  have hKpos : (0 : ℤ)
      < (2 : ℤ) ^ (q - p - 1) * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1) := by
    have h1 : (0 : ℤ) < (2 : ℤ) ^ (q - p - 1) := by positivity
    have hprod : (1 : ℤ) ≤ (3 : ℤ) ^ h * (3 : ℤ) ^ d :=
      mul_le_mul h3h h3d (by norm_num) (by linarith [h3h])
    apply mul_pos h1
    linarith [hprod]
  have hKge : 18 * (3 : ℤ) ^ d - 1
      ≤ (2 : ℤ) ^ (q - p - 1) * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1) := by
    have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ (q - p - 1) := by
      have : (0 : ℤ) < (2 : ℤ) ^ (q - p - 1) := by positivity
      omega
    have hfac : 18 * (3 : ℤ) ^ d - 1
        ≤ 18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1 := by
      have hmul := mul_le_mul_of_nonneg_right h3h
        (show (0 : ℤ) ≤ 18 * (3 : ℤ) ^ d by positivity)
      ring_nf at hmul ⊢
      linarith [hmul]
    calc 18 * (3 : ℤ) ^ d - 1
        = 1 * (18 * (3 : ℤ) ^ d - 1) := by ring
      _ ≤ (2 : ℤ) ^ (q - p - 1)
          * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1) :=
          mul_le_mul h1 hfac (by linarith [h3d]) (by linarith [h1])
  have h17 : 17 * (-w) ≤ 8 * (2 : ℤ) ^ (P - 3) + 38 := by
    have hYK : (-w) * ((2 : ℤ) ^ (q - p - 1)
          * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1))
        ≤ (3 : ℤ) ^ d * (2 : ℤ) ^ (P - d) := by
      have hle : (-w) * ((2 : ℤ) ^ (q - p - 1)
            * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1))
          ≤ (-w) * ((3 : ℤ) ^ (h + 2 + d) * (2 : ℤ) ^ (q - p)
            - (2 : ℤ) ^ m) :=
        mul_le_mul_of_nonneg_left hKle (by linarith [hw0])
      linarith [hle, hYbound]
    have hbound2 : 17 * ((3 : ℤ) ^ d * (2 : ℤ) ^ (P - d))
        ≤ (8 * (2 : ℤ) ^ (P - 3) + 38)
          * ((2 : ℤ) ^ (q - p - 1)
            * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1)) := by
      have h2Pd : (2 : ℤ) ^ (P - d) ≤ 8 * (2 : ℤ) ^ (P - 3) := by
        calc (2 : ℤ) ^ (P - d) ≤ (2 : ℤ) ^ P :=
              pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 8 * (2 : ℤ) ^ (P - 3) := h2P
      have hXpos : (0 : ℤ) < (2 : ℤ) ^ (P - 3) := by positivity
      have hstep1 : 17 * ((3 : ℤ) ^ d * (2 : ℤ) ^ (P - d))
          ≤ 136 * (3 : ℤ) ^ d * (2 : ℤ) ^ (P - 3) := by
        have := mul_le_mul_of_nonneg_left h2Pd
          (show (0 : ℤ) ≤ 17 * (3 : ℤ) ^ d by positivity)
        ring_nf at this ⊢
        linarith [this]
      have hstep2 : 8 * (2 : ℤ) ^ (P - 3) * (18 * (3 : ℤ) ^ d - 1)
          ≤ (8 * (2 : ℤ) ^ (P - 3) + 38)
            * ((2 : ℤ) ^ (q - p - 1)
              * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1)) := by
        have ha : 8 * (2 : ℤ) ^ (P - 3) * (18 * (3 : ℤ) ^ d - 1)
            ≤ 8 * (2 : ℤ) ^ (P - 3)
              * ((2 : ℤ) ^ (q - p - 1)
                * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1)) :=
          mul_le_mul_of_nonneg_left hKge (by positivity)
        have hb : 8 * (2 : ℤ) ^ (P - 3)
              * ((2 : ℤ) ^ (q - p - 1)
                * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1))
            ≤ (8 * (2 : ℤ) ^ (P - 3) + 38)
              * ((2 : ℤ) ^ (q - p - 1)
                * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith [hXpos]) hKpos.le
        linarith [ha, hb]
      ring_nf at hstep1 hstep2 ⊢
      nlinarith [hstep1, hstep2, h3d, hXpos]
    have hmul17 : (17 * (-w)) * ((2 : ℤ) ^ (q - p - 1)
          * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1))
        ≤ (8 * (2 : ℤ) ^ (P - 3) + 38)
          * ((2 : ℤ) ^ (q - p - 1)
            * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1)) := by
      have h1 : 17 * ((-w) * ((2 : ℤ) ^ (q - p - 1)
            * (18 * (3 : ℤ) ^ h * (3 : ℤ) ^ d - 1)))
          ≤ 17 * ((3 : ℤ) ^ d * (2 : ℤ) ^ (P - d)) := by
        linarith [hYK]
      ring_nf at h1 hbound2 ⊢
      linarith [h1, hbound2]
    exact le_of_mul_le_mul_right hmul17 hKpos
  refine ⟨hw0, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hmod : (5 * 2 ^ (P - 2) + 55) % 17 < 17 :=
    Nat.mod_lt _ (by norm_num)
  have hdm := Nat.div_add_mod (5 * 2 ^ (P - 2) + 55) 17
  have hNcast : ((5 * 2 ^ (P - 2) + 55 : ℕ) : ℤ)
      = 10 * (2 : ℤ) ^ (P - 3) + 55 := by
    push_cast
    rw [h2Pm2]
    ring
  omega

/-- Near opposite-sign range: discharges hopp_near of
    SiblingExactRangeAssembly.full_range_conditional. -/
theorem near_opp_range {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hqp : q ≤ p)
    (hHpos : ∀ a t : ℕ, a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg : ∀ a t : ℕ, a ∉ ({2, 3, 4} : Finset ℕ) →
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
    exact three_pow_ne_two_pow (by omega) this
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
    have hlower := opp_neg_le hP hdP hw hE hmul
      (fun hmem => hHpos _ _ hmem (by linarith [hE]))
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
    have hupper := opp_pos_le hP hdP hw hD hmul
      (fun hmem => hHneg _ _ hmem (by linarith [hD]))
    exact ⟨by linarith [SiblingExactRangeAssembly.wminus_nonneg (P := P),
      hw.le], hupper⟩

/-- Middle opposite-sign range: discharges hopp_mid of
    SiblingExactRangeAssembly.full_range_conditional. -/
theorem middle_opp_range {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hpq : p < q) (hqpm : q ≤ p + m)
    (hHpos : ∀ a t : ℕ, a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg : ∀ a t : ℕ, a ∉ ({2, 3, 4} : Finset ℕ) →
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
    exact three_pow_ne_two_pow (by omega) this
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
    have hlower := opp_neg_le hP hdP hw hE hmul
      (fun hmem => hHpos _ _ hmem (by linarith [hE]))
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
    have hupper := opp_pos_le hP hdP hw hD hmul
      (fun hmem => hHneg _ _ hmem (by linarith [hD]))
    exact ⟨by linarith [SiblingExactRangeAssembly.wminus_nonneg (P := P),
      hw.le], hupper⟩

/-- Full sibling exact range, conditional only on Hpos/Hneg
    (n-8ffd431b28): far/opposite hypotheses discharged above. -/
theorem full_range {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hHpos : ∀ a t : ℕ, a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg : ∀ a t : ℕ, a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) :=
  SiblingExactRangeAssembly.full_range_conditional hP htup hHpos hHneg
    (fun hfar => far_range hP htup hfar)
    (fun hqp hopp => near_opp_range hP htup hqp hHpos hHneg hopp)
    (fun hpq hqpm hopp => middle_opp_range hP htup hpq hqpm hHpos hHneg hopp)

end Collatz.Community.Ledger.SiblingExactRangeFarOpposite
