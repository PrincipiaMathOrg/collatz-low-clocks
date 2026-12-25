import Mathlib

/- [lean-e] E_peak dc scaled asymptotic, abstract stage
(lean-26c59ecada5a, from n-1c52e9fe13 with the sharpened constants of
n-dd495559c2, re-pinned per auditor-e n-dbbd173243): exact identity
main * B0 = -scale * C0, the sandwich -C0 - E_B <= dc / scale <=
-C0 + E from the explicit hypotheses |B - B0| <= 1/(3*Uc) + 63/(20*V),
0 <= P and P <= scale * (E - E_B), and the sign thresholds
E(s1, m) < (1 + (8/3)*(2/3)^m)/16 for (m, s1) = (4,22), (5,24),
(6,26), (7,28), (8,30).  The B - B0 bound, the P bound (which packages
the T bound) and the identification of B, P, dc with the actual
E_peak objects are hypotheses here, NOT established.  Collatz not
proved. -/

namespace CollatzConjecture.EPeakDcScaledAsymptotic

/-- Error coefficient `E_B` of n-dd495559c2, written with `2^m / 2`
in place of `2^(m-1)` (equal for `m >= 1`, see `epeakEB_eq`). -/
noncomputable def epeakEB (s m : ℕ) : ℝ :=
  2 ^ m * 3 ^ (m + 1) / 2 ^ (s + 3) + 189 / 40 * 2 ^ m * (2 / 3) ^ s

/-- Sharpened error coefficient `E` of n-dd495559c2. -/
noncomputable def epeakE (s m : ℕ) : ℝ :=
  695 / 416 * (108 / 125) ^ s
    + ((189 / 20) * 2 ^ (m - 1) + (5 / 6) * 3 ^ m) * (2 / 3) ^ s
    + 2 ^ (m - 1) * 3 ^ (m + 1) / 2 ^ (s + 2)

theorem epeakEB_eq {s m : ℕ} (hm : 1 ≤ m) :
    epeakEB s m
      = 2 ^ (m - 1) * 3 ^ (m + 1) / 2 ^ (s + 2)
        + (189 / 20) * 2 ^ (m - 1) * (2 / 3) ^ s := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [epeakEB]
  have e1 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have e2 : (2 : ℝ) ^ (s + 3) = 2 * 2 ^ (s + 2) := by
    rw [show s + 3 = (s + 2) + 1 from rfl, pow_succ]; ring
  rw [e1, e2]
  have h2s2 : (2 : ℝ) ^ (s + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

/-- (1) The exact coefficient identity: with
`x = (1+G)*(2/3)^m`, `K = G/3^m`, `r = G/((1+G)*2^m)`,
`scale = (3/4)^s/2^delta`, `main = scale*(1+G)*2^m/(4*G)` and
`B0 = -(3*K/4 + r*(1-x)/4 + r*K/16)`,
`main * B0 = -scale * ((1 + 2*x)/16 + G/(64*3^m))`. -/
theorem main_mul_B0 {s m delta : ℕ} {G : ℝ}
    (hG : G ≠ 0) (h1G : 1 + G ≠ 0) :
    ((3 / 4) ^ s / 2 ^ delta) * ((1 + G) * 2 ^ m / (4 * G))
        * (-(3 * (G / 3 ^ m) / 4
            + (G / ((1 + G) * 2 ^ m)) * (1 - (1 + G) * (2 / 3) ^ m) / 4
            + (G / ((1 + G) * 2 ^ m)) * (G / 3 ^ m) / 16))
      = -((3 / 4) ^ s / 2 ^ delta)
          * ((1 + 2 * ((1 + G) * (2 / 3) ^ m)) / 16 + G / (64 * 3 ^ m)) := by
  have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (3 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show (2 / 3 : ℝ) ^ m = 2 ^ m / 3 ^ m from div_pow 2 3 m]
  field_simp
  ring

/-- The `main`-scaled `B - B0` error is at most `scale * E_B`:
`main * (1/(3*Uc) + 63/(20*V)) <= scale * E_B` for
`Uc = G*2^(s+delta)/3^m`, `V = (3/2)^s`, `G ∈ [1/3, 1]`,
`delta >= 2`. -/
theorem main_error_le {s m delta : ℕ} {G : ℝ}
    (hG1 : 1 / 3 ≤ G) (hG2 : G ≤ 1) (hdelta : 2 ≤ delta) :
    ((3 / 4) ^ s / 2 ^ delta) * ((1 + G) * 2 ^ m / (4 * G))
        * (1 / (3 * (G * 2 ^ (s + delta) / 3 ^ m)) + 63 / (20 * (3 / 2) ^ s))
      ≤ ((3 / 4) ^ s / 2 ^ delta) * epeakEB s m := by
  have hGpos : (0 : ℝ) < G := by linarith
  have hscale : (0 : ℝ) < (3 / 4) ^ s / 2 ^ delta := by positivity
  have hcoef1 : (1 + G) / (4 * G) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < 4 * G)]
    linarith
  have hcoef2 : 1 + G ≤ 12 * G ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 3 * G - 1 by linarith)
      (show (0 : ℝ) ≤ 4 * G + 1 by linarith)]
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have h3m : (0 : ℝ) < 3 ^ m := by positivity
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hd : (4 : ℝ) ≤ 2 ^ delta := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ delta := by
          apply pow_le_pow_right₀ (by norm_num) hdelta
  -- First error term.
  have term1 : ((1 + G) * 2 ^ m / (4 * G))
        * (1 / (3 * (G * 2 ^ (s + delta) / 3 ^ m)))
      ≤ 2 ^ m * 3 ^ (m + 1) / 2 ^ (s + 3) := by
    have hGne : G ≠ 0 := ne_of_gt hGpos
    have h2sd : (2 : ℝ) ^ (s + delta) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3mne : (3 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have eq1 : ((1 + G) * 2 ^ m / (4 * G))
          * (1 / (3 * (G * 2 ^ (s + delta) / 3 ^ m)))
        = (1 + G) * 2 ^ m * 3 ^ m / (12 * G ^ 2 * 2 ^ (s + delta)) := by
      field_simp
      ring
    rw [eq1]
    have hden1 : (0 : ℝ) < 12 * G ^ 2 * 2 ^ (s + delta) := by positivity
    have hden2 : (0 : ℝ) < 2 ^ (s + 3) := by positivity
    rw [div_le_iff₀ hden1, div_mul_eq_mul_div, le_div_iff₀ hden2]
    have key : 8 * (1 + G) ≤ 36 * G ^ 2 * 2 ^ delta := by
      nlinarith [hcoef2, hd, sq_nonneg G,
        mul_le_mul_of_nonneg_left hd
          (show (0 : ℝ) ≤ 36 * G ^ 2 by positivity),
        mul_nonneg (show (0 : ℝ) ≤ G ^ 2 - 1 / 9 by nlinarith)
          (show (0 : ℝ) ≤ 2 ^ delta - 4 by linarith)]
    have hprod : (0 : ℝ) ≤ 2 ^ m * 3 ^ m * 2 ^ s := by positivity
    have hmul := mul_le_mul_of_nonneg_right key hprod
    have e1 : (1 + G) * 2 ^ m * 3 ^ m * 2 ^ (s + 3)
        = (8 * (1 + G)) * (2 ^ m * 3 ^ m * 2 ^ s) := by
      rw [pow_add]; ring
    have e2 : 2 ^ m * 3 ^ (m + 1) * (12 * G ^ 2 * 2 ^ (s + delta))
        = (36 * G ^ 2 * 2 ^ delta) * (2 ^ m * 3 ^ m * 2 ^ s) := by
      rw [pow_add, pow_succ]; ring
    rw [e1, e2]
    exact hmul
  -- Second error term.
  have term2 : ((1 + G) * 2 ^ m / (4 * G)) * (63 / (20 * (3 / 2) ^ s))
      ≤ 189 / 40 * 2 ^ m * (2 / 3) ^ s := by
    have hV : (1 : ℝ) / (3 / 2) ^ s = (2 / 3) ^ s := by
      rw [div_pow, div_pow, one_div, inv_div]
    have eq2 : ((1 + G) * 2 ^ m / (4 * G)) * (63 / (20 * (3 / 2) ^ s))
        = ((1 + G) / (4 * G)) * (63 / 20 * 2 ^ m * (2 / 3) ^ s) := by
      have h63 : (63 : ℝ) / (20 * (3 / 2) ^ s) = 63 / 20 * (2 / 3) ^ s := by
        rw [← hV]; ring
      rw [h63]; ring
    rw [eq2]
    have hfac : (0 : ℝ) ≤ 63 / 20 * 2 ^ m * (2 / 3) ^ s := by positivity
    calc ((1 + G) / (4 * G)) * (63 / 20 * 2 ^ m * (2 / 3) ^ s)
        ≤ 1 * (63 / 20 * 2 ^ m * (2 / 3) ^ s) :=
          mul_le_mul_of_nonneg_right hcoef1 hfac
      _ ≤ 189 / 40 * 2 ^ m * (2 / 3) ^ s := by
          have h23 : (0 : ℝ) ≤ (2 / 3) ^ s := by positivity
          nlinarith [mul_nonneg h2m.le h23]
  calc ((3 / 4) ^ s / 2 ^ delta) * ((1 + G) * 2 ^ m / (4 * G))
        * (1 / (3 * (G * 2 ^ (s + delta) / 3 ^ m)) + 63 / (20 * (3 / 2) ^ s))
      = ((3 / 4) ^ s / 2 ^ delta)
          * (((1 + G) * 2 ^ m / (4 * G))
              * (1 / (3 * (G * 2 ^ (s + delta) / 3 ^ m)))
            + ((1 + G) * 2 ^ m / (4 * G)) * (63 / (20 * (3 / 2) ^ s))) := by
        ring
    _ ≤ ((3 / 4) ^ s / 2 ^ delta)
          * (2 ^ m * 3 ^ (m + 1) / 2 ^ (s + 3)
            + 189 / 40 * 2 ^ m * (2 / 3) ^ s) :=
        mul_le_mul_of_nonneg_left (add_le_add term1 term2) hscale.le
    _ = ((3 / 4) ^ s / 2 ^ delta) * epeakEB s m := by
        rw [epeakEB]

/-- (2) The sandwich `-C0 - E_B <= dc / scale <= -C0 + E`, from the
explicit hypotheses on `B - B0` and `P` (the `P` bound packages the
`T` bound of n-dd495559c2) and `dc = P + main * B`. -/
theorem dc_sandwich {s m delta : ℕ} {G B P dc : ℝ}
    (hG1 : 1 / 3 ≤ G) (hG2 : G ≤ 1) (hdelta : 2 ≤ delta)
    (hdc : dc = P + ((3 / 4) ^ s / 2 ^ delta) * ((1 + G) * 2 ^ m / (4 * G)) * B)
    (hB : |B - (-(3 * (G / 3 ^ m) / 4
            + (G / ((1 + G) * 2 ^ m)) * (1 - (1 + G) * (2 / 3) ^ m) / 4
            + (G / ((1 + G) * 2 ^ m)) * (G / 3 ^ m) / 16))|
        ≤ 1 / (3 * (G * 2 ^ (s + delta) / 3 ^ m)) + 63 / (20 * (3 / 2) ^ s))
    (hP0 : 0 ≤ P)
    (hPle : P ≤ ((3 / 4) ^ s / 2 ^ delta) * (epeakE s m - epeakEB s m)) :
    -((1 + 2 * ((1 + G) * (2 / 3) ^ m)) / 16 + G / (64 * 3 ^ m)) - epeakEB s m
        ≤ dc / ((3 / 4) ^ s / 2 ^ delta)
      ∧ dc / ((3 / 4) ^ s / 2 ^ delta)
        ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ m)) / 16 + G / (64 * 3 ^ m))
          + epeakE s m := by
  have hGpos : (0 : ℝ) < G := by linarith
  have hscale : (0 : ℝ) < (3 / 4) ^ s / 2 ^ delta := by positivity
  have hmain_nonneg :
      (0 : ℝ) ≤ ((3 / 4) ^ s / 2 ^ delta) * ((1 + G) * 2 ^ m / (4 * G)) := by
    positivity
  have hid := main_mul_B0 (s := s) (m := m) (delta := delta) (G := G)
    (ne_of_gt hGpos) (by positivity)
  have herr : |(((3 / 4) ^ s / 2 ^ delta) * ((1 + G) * 2 ^ m / (4 * G)))
        * (B - (-(3 * (G / 3 ^ m) / 4
            + (G / ((1 + G) * 2 ^ m)) * (1 - (1 + G) * (2 / 3) ^ m) / 4
            + (G / ((1 + G) * 2 ^ m)) * (G / 3 ^ m) / 16)))|
      ≤ ((3 / 4) ^ s / 2 ^ delta) * epeakEB s m := by
    calc |(((3 / 4) ^ s / 2 ^ delta) * ((1 + G) * 2 ^ m / (4 * G)))
          * (B - (-(3 * (G / 3 ^ m) / 4
              + (G / ((1 + G) * 2 ^ m)) * (1 - (1 + G) * (2 / 3) ^ m) / 4
              + (G / ((1 + G) * 2 ^ m)) * (G / 3 ^ m) / 16)))|
        = (((3 / 4) ^ s / 2 ^ delta) * ((1 + G) * 2 ^ m / (4 * G)))
            * |B - (-(3 * (G / 3 ^ m) / 4
              + (G / ((1 + G) * 2 ^ m)) * (1 - (1 + G) * (2 / 3) ^ m) / 4
              + (G / ((1 + G) * 2 ^ m)) * (G / 3 ^ m) / 16))| := by
          rw [abs_mul, abs_of_nonneg hmain_nonneg]
      _ ≤ (((3 / 4) ^ s / 2 ^ delta) * ((1 + G) * 2 ^ m / (4 * G)))
            * (1 / (3 * (G * 2 ^ (s + delta) / 3 ^ m))
              + 63 / (20 * (3 / 2) ^ s)) :=
          mul_le_mul_of_nonneg_left hB hmain_nonneg
      _ ≤ ((3 / 4) ^ s / 2 ^ delta) * epeakEB s m :=
          main_error_le hG1 hG2 hdelta
  obtain ⟨herr_lo, herr_hi⟩ := abs_le.mp herr
  rw [mul_sub] at hPle
  have hdc_eq : dc = P
      + (((3 / 4) ^ s / 2 ^ delta) * ((1 + G) * 2 ^ m / (4 * G)))
          * (-(3 * (G / 3 ^ m) / 4
            + (G / ((1 + G) * 2 ^ m)) * (1 - (1 + G) * (2 / 3) ^ m) / 4
            + (G / ((1 + G) * 2 ^ m)) * (G / 3 ^ m) / 16))
      + (((3 / 4) ^ s / 2 ^ delta) * ((1 + G) * 2 ^ m / (4 * G)))
          * (B - (-(3 * (G / 3 ^ m) / 4
            + (G / ((1 + G) * 2 ^ m)) * (1 - (1 + G) * (2 / 3) ^ m) / 4
            + (G / ((1 + G) * 2 ^ m)) * (G / 3 ^ m) / 16))) := by
    rw [hdc]; ring
  constructor
  · rw [le_div_iff₀ hscale]
    nlinarith [hdc_eq, hid, herr_lo, hP0]
  · rw [div_le_iff₀ hscale]
    nlinarith [hdc_eq, hid, herr_hi, hPle]

/-- `C0` is at least its `G = 1/3` floor `(1 + (8/3)*(2/3)^m)/16`. -/
theorem c0_ge {m : ℕ} {G : ℝ} (hG1 : 1 / 3 ≤ G) :
    (1 + (8 / 3) * (2 / 3) ^ m) / 16
      ≤ (1 + 2 * ((1 + G) * (2 / 3) ^ m)) / 16 + G / (64 * 3 ^ m) := by
  have h23 : (0 : ℝ) ≤ (2 / 3) ^ m := by positivity
  have hGterm : (0 : ℝ) ≤ G / (64 * 3 ^ m) := by
    apply div_nonneg (by linarith) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hG1 h23]

/-- Sign conclusion: if `E(s, m)` is below the `C0` floor and the
sandwich upper bound holds, then `dc < 0`. -/
theorem dc_neg_of_threshold {s m delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ m)) / 16 + G / (64 * 3 ^ m))
        + epeakE s m)
    (hthr : epeakE s m < (1 + (8 / 3) * (2 / 3) ^ m) / 16) :
    dc < 0 := by
  have hscale : (0 : ℝ) < (3 / 4) ^ s / 2 ^ delta := by positivity
  have hneg : dc / ((3 / 4) ^ s / 2 ^ delta) < 0 := by
    have hc0 := c0_ge (m := m) hG1
    linarith
  exact (((div_neg_iff).mp hneg).resolve_left
    (fun h => absurd h.2 (not_lt.mpr hscale.le))).1

/-- (3) Sign thresholds, sharpened `s1` table of n-dd495559c2. -/
theorem threshold_m4 : epeakE 22 4 < (1 + (8 / 3) * (2 / 3) ^ 4) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m5 : epeakE 24 5 < (1 + (8 / 3) * (2 / 3) ^ 5) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m6 : epeakE 26 6 < (1 + (8 / 3) * (2 / 3) ^ 6) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m7 : epeakE 28 7 < (1 + (8 / 3) * (2 / 3) ^ 7) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m8 : epeakE 30 8 < (1 + (8 / 3) * (2 / 3) ^ 8) / 16 := by
  rw [epeakE]; norm_num

end CollatzConjecture.EPeakDcScaledAsymptotic
