import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage60

/-! Stage 61 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): for s >= 6, a >= 1, delta >= 3, the A0/eps numeric
bounds in stage 60 case (i) hold unconditionally:
A0 = (2^a + (3/2)^s - 2) / 2^(s+a) <= 857/8192 <= 9/64 and
eps = (2^a + (3/2)^s) / 2^(s+a+1+delta) <= 857/131072 <= 17/1024,
since (2^a + (3/2)^s) / 2^(s+a) = 1/2^s + (3/4)^s/2^a
<= 1/64 + (3/4)^6/2 = 857/8192.
The wrapper therefore reduces stage 60's hcase, under s >= 6, to
the z-range alone or cases (iii)/(iv).
Remaining: s <= 5 A0/eps bounds, the (3,1)/(2,1) z-correlation
cases, z/zstar relations, c lower bound.
Extremality in part-goal parameters is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage61

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalitySandwich
open CollatzConjecture.ThrDExtremalityCounts
open CollatzConjecture.ThrDExtremalityStage59
open CollatzConjecture.ThrDExtremalityStage60

theorem a0_eps_bounds_s_ge_six (s a delta : ℕ)
    (hs : 6 ≤ s) (ha : 1 ≤ a) (hdelta : 3 ≤ delta) :
    0 ≤ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a)
      ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a)
          ≤ (1 / 2) * (9 / 32)
      ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s) / 2 ^ (s + a + 1 + delta)
          ≤ 17 / 1024 := by
  set V : ℝ := (3 / 2) ^ s with hVdef
  set u : ℝ := (2 : ℝ) ^ a with hudef
  set Q : ℝ := (2 : ℝ) ^ s with hQdef
  set P : ℝ := (2 : ℝ) ^ (s + a) with hPdef
  have hVpos : (0 : ℝ) < V := by rw [hVdef]; positivity
  have hQpos : (0 : ℝ) < Q := by rw [hQdef]; positivity
  have hPpos : (0 : ℝ) < P := by rw [hPdef]; positivity
  have hu : (2 : ℝ) ≤ u := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hQ64 : (64 : ℝ) ≤ Q := by
    calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hPeq : P = Q * u := by
    rw [hPdef, hQdef, hudef, pow_add]
  have h1 : u ≤ P / 64 := by
    have hprod : (0 : ℝ) ≤ (Q - 64) * u :=
      mul_nonneg (by linarith) (by linarith)
    rw [hPeq]
    linarith
  have hVeq : V = (3 / 4 : ℝ) ^ s * Q := by
    have h32 : (3 / 2 : ℝ) = (3 / 4) * 2 := by norm_num
    rw [hVdef, h32, mul_pow, ← hQdef]
  have h34 : (3 / 4 : ℝ) ^ s ≤ 729 / 4096 := by
    calc (3 / 4 : ℝ) ^ s ≤ (3 / 4) ^ 6 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 729 / 4096 := by norm_num
  have hVle : V ≤ 729 / 4096 * Q := by
    rw [hVeq]
    exact mul_le_mul_of_nonneg_right h34 hQpos.le
  have hPge : 2 * Q ≤ P := by
    rw [hPeq]
    nlinarith [hQpos, hu]
  have h2 : V ≤ 729 * P / 8192 := by nlinarith [hVle, hPge, hQpos]
  have hsum : u + V ≤ 857 * P / 8192 := by linarith [h1, h2, hPpos]
  refine ⟨?_, ?_, ?_⟩
  · apply div_nonneg _ hPpos.le
    linarith
  · rw [div_le_iff₀ hPpos]
    nlinarith [hsum, hPpos]
  · have hR : (2 : ℝ) ^ (s + a + 1 + delta)
        = P * (2 : ℝ) ^ (1 + delta) := by
      rw [hPdef, show s + a + 1 + delta = (s + a) + (1 + delta) by omega,
        pow_add]
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (1 + delta) := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (1 + delta) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (s + a + 1 + delta)),
      hR]
    nlinarith [hsum, hPpos, h16,
      mul_le_mul_of_nonneg_left h16 hPpos.le]

theorem cdea_le_max_sandwich_counts_stage61 (s delta d a : ℕ) (c : ℝ)
    {z z3 zstar W Wstar corr : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hs : 6 ≤ s) (hsd : 3 ≤ s + delta)
    (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta))
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ z)
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hcase :
      (2 < z ∧ z ≤ 3)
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
            - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a))) < c ∧ ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) < c
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c  := by
  have hb := a0_eps_bounds_s_ge_six s a delta hs ha (by omega)
  apply cdea_le_max_sandwich_counts_stage60 s delta d a c had ha
    (by omega) hsd hd2 hD hdelta hzp hW hWs hz1 hz2 hzstar hzle hc
  rcases hcase with h | h | h
  · exact Or.inl ⟨hb.1, hb.2.1, hb.2.2, h.1, h.2⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

#print axioms a0_eps_bounds_s_ge_six
#print axioms cdea_le_max_sandwich_counts_stage61
end CollatzConjecture.ThrDExtremalityStage61
