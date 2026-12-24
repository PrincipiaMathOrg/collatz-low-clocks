import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage71

/-! Stage 72 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): weaken the c hypothesis from (80/247)/2^D <= c to
thr <= c in the general (s,a) sandwich, where
thr = min ((2zstar+1/2)/(2Wstar-zstar-9/4)) ((5/2)/(Wstar-9/4)).
Key steps, following the paper proof: with
R(z) = min (1/4 + 1/(16z)) (5/(8z)), exact thr satisfies
R(zstar) <= 2^D * thr (each branch exceeds its asymptotic), and
under the stage 60 case analysis the normalized root
AN = 2^D * c_A satisfies AN <= R(zstar): cases (i)/(ii) give
AN < 5/24 <= R(zstar); case (iii) uses z3 >= 3z/4, z >= zstar
(splitting at zstar = 8/3); case (iv) uses z3 >= 9z/8 and
zstar <= 8/3, with equality 15/64 at the boundary zstar = 8/3.
Hence min(c_A,c_M) <= c_A <= thr, and dispatch2 gives the beta
sandwich at any c >= thr.  Remaining: discharging the stage 60
hcase in part-goal parameters for all (s,a) (plain branch via
stages 61-64, (3,1) via stage 71, (2,1) via stage 71), the
delta > D, a = 0 and L >= c_M cases, and extremality, which is
NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage72

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityMax
open CollatzConjecture.ThrDExtremalityStage60
open CollatzConjecture.ThrDExtremalityStage65

theorem r_le_thr_mul (D : ℕ) (z W : ℝ)
    (hD : 3 ≤ D) (hW : W = z * 2 ^ (D + 2))
    (hz1 : 2 < z) (hz2 : z ≤ 3) :
    min (1 / 4 + 1 / (16 * z)) (5 / (8 * z))
      ≤ 2 ^ D * min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) := by
  set q : ℝ := 2 ^ D with hqdef
  have hq : 8 ≤ q := by
    rw [hqdef]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
  have hqpos : 0 < q := by linarith
  have hzpos : 0 < z := by linarith
  have hW' : W = 4 * z * q := by
    rw [hW, hqdef, pow_add]
    ring
  have hdenA : 0 < 2 * W - z - 9 / 4 := by
    rw [hW']
    nlinarith [hz1, hq, mul_nonneg (by linarith : (0:ℝ) ≤ z - 2)
      (by linarith : (0:ℝ) ≤ q - 8)]
  have hdenB : 0 < W - 9 / 4 := by
    rw [hW']
    nlinarith [hz1, hq, mul_nonneg (by linarith : (0:ℝ) ≤ z - 2)
      (by linarith : (0:ℝ) ≤ q - 8)]
  have h1 : 1 / 4 + 1 / (16 * z)
      ≤ q * ((2 * z + 1 / 2) / (2 * W - z - 9 / 4)) := by
    have heq1 : (1 / 4 : ℝ) + 1 / (16 * z) = (4 * z + 1) / (16 * z) := by
      field_simp
      ring
    rw [heq1, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity : (0:ℝ) < 16 * z) hdenA, hW']
    nlinarith [mul_pos (show (0:ℝ) < 4 * z + 1 by linarith)
      (show (0:ℝ) < z + 9 / 4 by linarith)]
  have h2 : 5 / (8 * z) ≤ q * ((5 / 2) / (W - 9 / 4)) := by
    rw [← mul_div_assoc,
      div_le_div_iff₀ (by positivity : (0:ℝ) < 8 * z) hdenB, hW']
    nlinarith [mul_pos hzpos hqpos]
  calc min (1 / 4 + 1 / (16 * z)) (5 / (8 * z))
      ≤ q * min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) := by
        rw [mul_min_of_nonneg _ _ hqpos.le]
        exact le_min (le_trans (min_le_left _ _) h1)
          (le_trans (min_le_right _ _) h2)
    _ = 2 ^ D * min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4)) := rfl

theorem an_le_r {AN A0 eps corr z z3 zstar : ℝ}
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hzle : zstar ≤ z) (hz2 : z ≤ 3)
    (hcase :
      (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ (1 / 2) * (9 / 32)
        ∧ eps ≤ 17 / 1024 ∧ 2 < z ∧ z ≤ 3)
      ∨ (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < z ∧ z ≤ 3)
      ∨ (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
    AN ≤ min (1 / 4 + 1 / (16 * zstar)) (5 / (8 * zstar)) := by
  have hzpos : 0 < zstar := by linarith
  have hRge : 5 / 24 ≤ min (1 / 4 + 1 / (16 * zstar)) (5 / (8 * zstar)) := by
    apply le_min
    · have hpos : (0:ℝ) < 1 / (16 * zstar) := by positivity
      linarith
    · rw [le_div_iff₀ (by positivity : (0:ℝ) < 8 * zstar)]
      linarith
  rcases hcase with h | h | h | h
  · apply le_trans _ hRge
    apply le_trans h.1
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - eps)]
    linarith [h.2.1, h.2.2.1, h.2.2.2.1]
  · apply le_trans _ hRge
    apply le_trans h.1
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - eps)]
    linarith [h.2.1, h.2.2.1, h.2.2.2.1]
  · -- case (iii)
    have hz3pos : 0 < z3 := by linarith [h.1, h.2.2.1]
    apply le_min
    · -- AN <= 1/4 + 1/(16 zstar)
      by_cases hzs : zstar ≤ 8 / 3
      · have h11 : 11 / (64 * z3) ≤ 11 / 128 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (by linarith [h.1, h.2.2.1])
        have hpos : (0:ℝ) < 1 / (16 * zstar) := by positivity
        linarith [h.2.2.2.1, h.2.2.2.2, h11, hpos]
      · have h11 : 11 / (64 * z3) ≤ 11 / (48 * zstar) :=
          div_le_div_of_nonneg_left (by norm_num)
            (by positivity : (0:ℝ) < 48 * zstar)
            (by linarith [h.2.2.1, hzle])
        have h16 : 1 / (6 * zstar) ≤ 1 / 12 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (by linarith)
        have hid : (11:ℝ) / (48 * zstar)
            = 1 / (16 * zstar) + 1 / (6 * zstar) := by
          field_simp
          ring
        linarith [h.2.2.2.1, h.2.2.2.2, h11, h16, hid]
    · -- AN <= 5/(8 zstar)
      by_cases hzs : zstar ≤ 8 / 3
      · have h11 : 11 / (64 * z3) ≤ 11 / 128 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (by linarith [h.1, h.2.2.1])
        have hbound : (251:ℝ) / 1152 ≤ 5 / (8 * zstar) := by
          rw [le_div_iff₀ (by positivity : (0:ℝ) < 8 * zstar)]
          linarith
        linarith [h.2.2.2.1, h.2.2.2.2, h11, hbound]
      · have h11 : 11 / (64 * z3) ≤ 11 / (48 * zstar) :=
          div_le_div_of_nonneg_left (by norm_num)
            (by positivity : (0:ℝ) < 48 * zstar)
            (by linarith [h.2.2.1, hzle])
        have h19 : (19:ℝ) / 144 ≤ 19 / (48 * zstar) := by
          rw [le_div_iff₀ (by positivity : (0:ℝ) < 48 * zstar)]
          linarith
        have hid : (5:ℝ) / (8 * zstar)
            = 11 / (48 * zstar) + 19 / (48 * zstar) := by
          field_simp
          ring
        linarith [h.2.2.2.1, h.2.2.2.2, h11, h19, hid]
  · -- case (iv)
    have hz3pos : 0 < z3 := by linarith [h.1, h.2.2.1]
    have h11 : 11 / (64 * z3) ≤ 11 / (72 * zstar) :=
      div_le_div_of_nonneg_left (by norm_num)
        (by positivity : (0:ℝ) < 72 * zstar)
        (by linarith [h.2.2.1, hzle])
    apply le_min
    · have h13 : 13 / (144 * zstar) ≤ 13 / 288 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by linarith)
      have hid : (11:ℝ) / (72 * zstar)
          = 1 / (16 * zstar) + 13 / (144 * zstar) := by
        field_simp
        ring
      linarith [h.2.2.2.1, h.2.2.2.2, h11, h13, hid]
    · have h17 : (17:ℝ) / 96 ≤ 17 / (36 * zstar) := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < 36 * zstar)]
        linarith [h.2.1, hzle]
      have hid : (5:ℝ) / (8 * zstar)
          = 11 / (72 * zstar) + 17 / (36 * zstar) := by
        field_simp
        ring
      linarith [h.2.2.2.1, h.2.2.2.2, h11, h17, hid]

theorem cdea_le_max_sandwich_counts_stage72 (s delta d a : ℕ) (c : ℝ)
    {z z3 zstar W Wstar corr : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hs : 2 ≤ s) (hsd : 3 ≤ s + delta)
    (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta))
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ z)
    (hc : min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c)
    (hcase :
      (0 ≤ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a) ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a) ≤ (1 / 2) * (9 / 32)
        ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s) / 2 ^ (s + a + 1 + delta) ≤ 17 / 1024 ∧ 2 < z ∧ z ≤ 3)
      ∨ (0 ≤ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a) ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a) ≤ 43 / 256
        ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s) / 2 ^ (s + a + 1 + delta) ≤ 17 / 512 ∧ 2 < z ∧ z ≤ 3)
      ∨ (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ z3
        ∧ (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ z3
        ∧ (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
    betaA a (betaE s (betaD d c (betaC (s + delta) c 0)))
      ≤ max (betaE s (betaD d c (betaC (s + delta) c (betaA a 0))))
          (max (betaC (s + delta) c (betaA a (betaE s (betaD d c 0))))
            (betaE (s + a) (betaD (d - a) c
              (betaC (s + delta + a) c (betaA 0 0)))))
      ∧ min ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ((2 * (3 / 2 : ℝ) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
            - 4 * (1 - (1 / 2) ^ a))
          / (2 * ((3 / 2) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
            - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)))
        ≤ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c := by
  have hzstar3 : zstar ≤ 3 := le_trans hzle hz2
  -- denominators (stages 58/59)
  have hX : (1 / 2 : ℝ) ^ a < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hY : (1 / 2 : ℝ) ^ (s + delta) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hV : (0 : ℝ) < (3 / 2) ^ s := by positivity
  have hU1 : (1 : ℝ) ≤ (3 / 2) ^ d := one_le_pow₀ (by norm_num)
  have hWpos : (0 : ℝ) < (3 / 2) ^ s * (3 / 2) ^ d := by positivity
  have hVW : (3 / 2 : ℝ) ^ s ≤ (3 / 2) ^ s * (3 / 2) ^ d :=
    le_mul_of_one_le_right hV.le hU1
  have hhalf : (1 / 2 : ℝ) ^ (s + delta) ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ (s + delta) ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hsd
      _ = 1 / 8 := by norm_num
  have hzle2 : (3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta)
      ≤ ((3 / 2) ^ s * (3 / 2) ^ d) / 8 := by
    have h := mul_le_mul_of_nonneg_left hhalf hWpos.le
    linarith
  have hdenA : 0 < 2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d)
      - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s := by
    linarith
  have hP : (3 / 2 : ℝ) ≤ (3 / 2) ^ a := by
    calc (3 / 2 : ℝ) = (3 / 2) ^ 1 := by norm_num
      _ ≤ (3 / 2) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hPX : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a ≤ 3 / 4 := by
    have heq : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a = (3 / 4) ^ a := by
      rw [← mul_pow]; norm_num
    rw [heq]
    calc (3 / 4 : ℝ) ^ a ≤ (3 / 4) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = 3 / 4 := by norm_num
  have hUP : (3 / 2 : ℝ) ^ a ≤ (3 / 2) ^ d :=
    pow_le_pow_right₀ (by norm_num) had
  have hXpos : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have hcore : (3 / 2 : ℝ) ^ a - (1 / 2) ^ a
      < 2 * (3 / 2) ^ d * (1 - (1 / 2) ^ a) := by
    have h1 : (3 / 2 : ℝ) ^ a - (1 / 2) ^ a
        < 2 * (3 / 2) ^ a * (1 - (1 / 2) ^ a) := by
      have hexp : 2 * (3 / 2 : ℝ) ^ a * (1 - (1 / 2) ^ a)
          = 2 * (3 / 2) ^ a - 2 * ((3 / 2) ^ a * (1 / 2) ^ a) := by ring
      linarith [hP, hPX, hXpos]
    have h2 : 2 * (3 / 2 : ℝ) ^ a * (1 - (1 / 2) ^ a)
        ≤ 2 * (3 / 2) ^ d * (1 - (1 / 2) ^ a) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith : (0:ℝ) ≤ 1 - (1/2)^a)
      linarith
    linarith
  have hdenM : 0 < 2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
      - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a) := by
    have hmul := mul_lt_mul_of_pos_left hcore hV
    have heq : (3 / 2 : ℝ) ^ s * (2 * (3 / 2) ^ d * (1 - (1 / 2) ^ a))
        = 2 * ((3 / 2) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a) := by ring
    linarith
  have hzp8 : (2 : ℝ) ^ a < ((3 / 2) ^ s * (3 / 2) ^ d) / 8 := by
    have h := mul_le_mul_of_nonneg_left hhalf hWpos.le
    linarith
  have h8 : 8 * (2 : ℝ) ^ a < (3 / 2) ^ s * (3 / 2) ^ d := by linarith
  have hXpos : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have hXW : 8 < (1 / 2 : ℝ) ^ a * ((3 / 2) ^ s * (3 / 2) ^ d) := by
    have h := mul_lt_mul_of_pos_left h8 hXpos
    have hpow : (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ a = 1 := by
      rw [← mul_pow]; norm_num
    have heq : (1 / 2 : ℝ) ^ a * (8 * (2 : ℝ) ^ a) = 8 := by
      calc (1 / 2 : ℝ) ^ a * (8 * (2 : ℝ) ^ a)
          = 8 * ((1 / 2) ^ a * (2 : ℝ) ^ a) := by ring
        _ = 8 := by rw [hpow]; norm_num
    linarith
  have hU : (9 / 4 : ℝ) ≤ (3 / 2) ^ d := by
    calc (9 / 4 : ℝ) = (3 / 2) ^ 2 := by norm_num
      _ ≤ (3 / 2) ^ d := pow_le_pow_right₀ (by norm_num) hd2
  have hVle : (3 / 2 : ℝ) ^ s ≤ 4 / 9 * ((3 / 2) ^ s * (3 / 2) ^ d) := by
    have h := mul_le_mul_of_nonneg_left hU hV.le
    linarith
  have hVX : (1 / 2 : ℝ) ^ a * (3 / 2) ^ s
      ≤ 4 / 9 * ((1 / 2) ^ a * ((3 / 2) ^ s * (3 / 2) ^ d)) := by
    have h := mul_le_mul_of_nonneg_left hVle hXpos.le
    linarith
  have hdenL : 0 < 2 * (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * (3 / 2) ^ d
      - (3 / 2) ^ s * (1 / 2) ^ a - 1 := by
    have heq1 : 2 * (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * (3 / 2) ^ d
        = 2 * ((1 / 2) ^ a * ((3 / 2) ^ s * (3 / 2) ^ d)) := by ring
    have heq2 : (3 / 2 : ℝ) ^ s * (1 / 2) ^ a
        = (1 / 2) ^ a * (3 / 2) ^ s := by ring
    linarith
  -- AN <= R(zstar) <= 2^D * thr, hence c_A <= thr
  have hnorm := normalized_le s delta d a D hs ha hd2 hD hdelta hzp
  have hAN : (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))
      ≤ min (1 / 4 + 1 / (16 * zstar)) (5 / (8 * zstar)) := by
    apply an_le_r hzstar hzstar3 hzle hz2
    rcases hcase with h | h | h | h
    · exact Or.inl ⟨hnorm, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    · exact Or.inr (Or.inl ⟨hnorm, h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hR := r_le_thr_mul D zstar Wstar hD hWs hzstar hzstar3
  have hcA : ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))
      ≤ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
          ((5 / 2) / (Wstar - 9 / 4)) := by
    have hqpos : (0:ℝ) < 2 ^ D := by positivity
    have h := le_trans hAN hR
    exact le_of_mul_le_mul_left (by
      calc (2:ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
              + 2 * (3 / 2) ^ s - 4)
            / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
              - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))
          ≤ 2 ^ D * min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
              ((5 / 2) / (Wstar - 9 / 4)) := h) hqpos
  have hmin : min ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ((2 * (3 / 2 : ℝ) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
            - 4 * (1 - (1 / 2) ^ a))
          / (2 * ((3 / 2) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
            - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)))
      ≤ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
          ((5 / 2) / (Wstar - 9 / 4)) :=
    le_trans (min_le_left _ _) hcA
  have hbeta := cdea_le_max_of_dispatch2 (s + delta) d s a c
    (min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
      ((5 / 2) / (Wstar - 9 / 4)))
    had hX hY hdenA hdenM hdenL hc (Or.inl hmin)
  have hthr := thr_bounds D zstar Wstar hD hWs hzstar hzstar3
  exact ⟨hbeta, hmin, hthr.1, hthr.2, hc⟩

#print axioms r_le_thr_mul
#print axioms an_le_r
#print axioms cdea_le_max_sandwich_counts_stage72
end CollatzConjecture.ThrDExtremalityStage72
