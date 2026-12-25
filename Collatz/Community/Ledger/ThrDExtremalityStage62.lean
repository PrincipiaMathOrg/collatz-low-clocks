import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage61

/-! Stage 62 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): stage 61's A0/eps bounds extended below s >= 6 to
(s = 5, a >= 1), (s = 4, a >= 2), (s = 3, a >= 4), delta >= 3.
Boundary maxima A0 = 243/2048, 113/1024, 139/1024 respectively,
all <= 9/64 = (1/2)(9/32), and eps <= 17/1024.
The A0 bound genuinely fails for s = 2 (any a), s = 3, a <= 3 and
s = 4, a = 1; those, the (3,1)/(2,1) z-correlation cases,
z/zstar relations and the c lower bound remain.
Extremality in part-goal parameters is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage62

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalitySandwich
open CollatzConjecture.ThrDExtremalityCounts
open CollatzConjecture.ThrDExtremalityStage59
open CollatzConjecture.ThrDExtremalityStage60
open CollatzConjecture.ThrDExtremalityStage61

private theorem bounds_aux {V Q u : ℝ} {delta : ℕ}
    (hu : 0 < u) (hQ : 0 < Q) (hdelta : 3 ≤ delta)
    (h0 : 0 ≤ u + V - 2)
    (hA : u + V - 2 ≤ (9 / 64) * (Q * u))
    (hE : u + V ≤ (17 / 1024) * (Q * u * 16)) :
    0 ≤ (u + V - 2) / (Q * u)
      ∧ (u + V - 2) / (Q * u) ≤ (1 / 2) * (9 / 32)
      ∧ (u + V) / ((Q * u) * (2 : ℝ) ^ (1 + delta)) ≤ 17 / 1024 := by
  have hQu : (0 : ℝ) < Q * u := mul_pos hQ hu
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (1 + delta) := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ (1 + delta) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨div_nonneg h0 hQu.le, ?_, ?_⟩
  · rw [div_le_iff₀ hQu]
    nlinarith [hA]
  · rw [div_le_iff₀ (mul_pos hQu (by positivity))]
    nlinarith [hE, hQu, h16, mul_le_mul_of_nonneg_left h16 hQu.le]

theorem a0_eps_bounds_small_s (s a delta : ℕ)
    (hcase : (s = 5 ∧ 1 ≤ a) ∨ (s = 4 ∧ 2 ≤ a) ∨ (s = 3 ∧ 4 ≤ a))
    (hdelta : 3 ≤ delta) :
    0 ≤ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a)
      ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a)
          ≤ (1 / 2) * (9 / 32)
      ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s) / 2 ^ (s + a + 1 + delta)
          ≤ 17 / 1024 := by
  set u : ℝ := (2 : ℝ) ^ a with hudef
  have hupos : (0 : ℝ) < u := by rw [hudef]; positivity
  rcases hcase with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
  · have hu : (2 : ℝ) ≤ u := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
    have hV : (3 / 2 : ℝ) ^ 5 = 243 / 32 := by norm_num
    have hP : (2 : ℝ) ^ (5 + a) = 32 * u := by
      rw [pow_add, hudef]; norm_num
    have hR : (2 : ℝ) ^ (5 + a + 1 + delta)
        = (32 * u) * (2 : ℝ) ^ (1 + delta) := by
      rw [show 5 + a + 1 + delta = (5 + a) + (1 + delta) by omega,
        pow_add, hP]
    rw [hV, hP, hR]
    exact bounds_aux hupos (by norm_num) hdelta (by linarith)
      (by nlinarith [hu]) (by nlinarith [hu])
  · have hu : (4 : ℝ) ≤ u := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
    have hV : (3 / 2 : ℝ) ^ 4 = 81 / 16 := by norm_num
    have hP : (2 : ℝ) ^ (4 + a) = 16 * u := by
      rw [pow_add, hudef]; norm_num
    have hR : (2 : ℝ) ^ (4 + a + 1 + delta)
        = (16 * u) * (2 : ℝ) ^ (1 + delta) := by
      rw [show 4 + a + 1 + delta = (4 + a) + (1 + delta) by omega,
        pow_add, hP]
    rw [hV, hP, hR]
    exact bounds_aux hupos (by norm_num) hdelta (by linarith)
      (by nlinarith [hu]) (by nlinarith [hu])
  · have hu : (16 : ℝ) ≤ u := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
    have hV : (3 / 2 : ℝ) ^ 3 = 27 / 8 := by norm_num
    have hP : (2 : ℝ) ^ (3 + a) = 8 * u := by
      rw [pow_add, hudef]; norm_num
    have hR : (2 : ℝ) ^ (3 + a + 1 + delta)
        = (8 * u) * (2 : ℝ) ^ (1 + delta) := by
      rw [show 3 + a + 1 + delta = (3 + a) + (1 + delta) by omega,
        pow_add, hP]
    rw [hV, hP, hR]
    exact bounds_aux hupos (by norm_num) hdelta (by linarith)
      (by nlinarith [hu]) (by nlinarith [hu])

theorem cdea_le_max_sandwich_counts_stage62 (s delta d a : ℕ) (c : ℝ)
    {z z3 zstar W Wstar corr : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hs : 3 ≤ s)
    (hsmall : 6 ≤ s ∨ s = 5 ∨ (s = 4 ∧ 2 ≤ a) ∨ (s = 3 ∧ 4 ≤ a)) (hsd : 3 ≤ s + delta)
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
  have hb : 0 ≤ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a)
      ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a)
          ≤ (1 / 2) * (9 / 32)
      ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s) / 2 ^ (s + a + 1 + delta)
          ≤ 17 / 1024 := by
    rcases hsmall with h6 | rfl | ⟨rfl, ha2⟩ | ⟨rfl, ha4⟩
    · exact a0_eps_bounds_s_ge_six s a delta h6 ha (by omega)
    · exact a0_eps_bounds_small_s 5 a delta (Or.inl ⟨rfl, ha⟩) (by omega)
    · exact a0_eps_bounds_small_s 4 a delta (Or.inr (Or.inl ⟨rfl, ha2⟩)) (by omega)
    · exact a0_eps_bounds_small_s 3 a delta (Or.inr (Or.inr ⟨rfl, ha4⟩)) (by omega)
  apply cdea_le_max_sandwich_counts_stage60 s delta d a c had ha
    (by omega) hsd hd2 hD hdelta hzp hW hWs hz1 hz2 hzstar hzle hc
  rcases hcase with h | h | h
  · exact Or.inl ⟨hb.1, hb.2.1, hb.2.2, h.1, h.2⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

#print axioms a0_eps_bounds_small_s
#print axioms cdea_le_max_sandwich_counts_stage62
end CollatzConjecture.ThrDExtremalityStage62
