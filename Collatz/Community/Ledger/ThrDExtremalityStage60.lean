import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage59

/-! Stage 60 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): under delta = D and s >= 2, concretize
AN = 2^D * c_A, A0 = (2^a + V - 2) / 2^(s+a),
eps = (2^a + V) / 2^(s+a+1+delta), V = (3/2)^s.
Then hcA of stage 59 is definitional, and AN <= A0 / (1 - eps):
with z_paper = W / 2^(s+delta) > 2^a and
f(z) = (2z + 2V - 4) / (2^(s+1) z - (z + V) / 2^delta),
AN = f(z_paper), A0 / (1 - eps) = f(2^a), and f is decreasing
(cross difference 2 (z - u) (2^(s+1) (V - 2) + 2 / 2^delta) > 0).
Remaining: A0/eps numeric bounds in cases (i)/(ii), the (3,1)/(2,1)
z-correlation cases, z/zstar relations, c lower bound.
Extremality in part-goal parameters is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage60

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalitySandwich
open CollatzConjecture.ThrDExtremalityCounts
open CollatzConjecture.ThrDExtremalityStage59

theorem normalized_le (s delta d a D : ℕ)
    (hs : 2 ≤ s) (ha : 1 ≤ a) (hd2 : 2 ≤ d) (hD : 3 ≤ D)
    (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta)) :
    (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ≤ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a) / (1 - ((2 : ℝ) ^ a + (3 / 2) ^ s) / 2 ^ (s + a + 1 + delta)) := by
  subst hdelta
  set V : ℝ := (3 / 2) ^ s with hVdef
  set W : ℝ := (3 / 2) ^ s * (3 / 2) ^ d with hWdef
  set zp : ℝ := W * (1 / 2) ^ (s + delta) with hzpdef
  set u : ℝ := (2 : ℝ) ^ a with hudef
  set K : ℝ := (2 : ℝ) ^ (s + 1) with hKdef
  set e : ℝ := (1 / 2 : ℝ) ^ delta with hedef
  have hV : (9 / 4 : ℝ) ≤ V := by
    calc (9 / 4 : ℝ) = (3 / 2) ^ 2 := by norm_num
      _ ≤ (3 / 2) ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hVpos : (0 : ℝ) < V := by linarith
  have hu : (2 : ℝ) ≤ u := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hK : (8 : ℝ) ≤ K := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hKpos : (0 : ℝ) < K := by linarith
  have he : e ≤ 1 / 8 := by
    calc e = (1 / 2 : ℝ) ^ delta := rfl
      _ ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
      _ = 1 / 8 := by norm_num
  have hepos : (0 : ℝ) < e := by positivity
  have hzpu : u < zp := hzp
  have hzppos : (0 : ℝ) < zp := by linarith
  -- denominator positivity for f(zp) and f(u)
  have hVK : V ≤ K / 2 := by
    have h1 : V ≤ (2 : ℝ) ^ s := by
      apply pow_le_pow_left₀ (by norm_num) (by norm_num)
    have h2 : K = 2 * (2 : ℝ) ^ s := by
      rw [hKdef, pow_succ]; ring
    linarith
  have hdenz : (0 : ℝ) < K * zp - (zp + V) * e := by
    have h1 : (zp + V) * e ≤ (zp + V) * (1 / 8) :=
      mul_le_mul_of_nonneg_left he (by linarith)
    nlinarith [mul_pos hKpos hzppos, hK, hzpu, hu, hVK, hV]
  have hdenu : (0 : ℝ) < K * u - (u + V) * e := by
    have h1 : (u + V) * e ≤ (u + V) * (1 / 8) :=
      mul_le_mul_of_nonneg_left he (by linarith)
    nlinarith [mul_pos hKpos (by linarith : (0:ℝ) < u), hK, hu, hVK, hV]
  -- f decreasing
  have hf : (2 * zp + 2 * V - 4) / (K * zp - (zp + V) * e)
      ≤ (2 * u + 2 * V - 4) / (K * u - (u + V) * e) := by
    rw [div_le_iff₀ hdenz, div_mul_eq_mul_div, le_div_iff₀ hdenu]
    have hdiff : (2 * u + 2 * V - 4) * (K * zp - (zp + V) * e)
        - (2 * zp + 2 * V - 4) * (K * u - (u + V) * e)
        = 2 * (zp - u) * (K * (V - 2) + 2 * e) := by ring
    have hpos : (0 : ℝ) ≤ 2 * (zp - u) * (K * (V - 2) + 2 * e) := by
      apply mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      nlinarith [hKpos, hV, hepos]
    linarith
  -- AN = f(zp)
  have hWzp : W = zp * (2 : ℝ) ^ (s + delta) := by
    have h : (1 / 2 : ℝ) ^ (s + delta) * (2 : ℝ) ^ (s + delta) = 1 := by
      rw [← mul_pow]; norm_num
    have h2 : zp * (2 : ℝ) ^ (s + delta) = W := by
      rw [hzpdef]
      calc W * (1 / 2) ^ (s + delta) * (2 : ℝ) ^ (s + delta)
          = W * ((1 / 2) ^ (s + delta) * (2 : ℝ) ^ (s + delta)) := by ring
        _ = W := by rw [h]; ring
    exact h2.symm
  have hAN : (2 : ℝ) ^ delta * ((2 * zp + 2 * V - 4) / (2 * W - zp - V))
      = (2 * zp + 2 * V - 4) / (K * zp - (zp + V) * e) := by
    have hdenW : (0 : ℝ) < 2 * W - zp - V := by
      have h1 : zp ≤ W / 8 := by
        have hh : (1 / 2 : ℝ) ^ (s + delta) ≤ 1 / 8 := by
          calc (1 / 2 : ℝ) ^ (s + delta) ≤ (1 / 2) ^ 3 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 8 := by norm_num
        have hWpos : (0 : ℝ) < W := by positivity
        have := mul_le_mul_of_nonneg_left hh hWpos.le
        rw [hzpdef]; linarith
      have h2 : V ≤ 4 / 9 * W := by
        have hU : (9 / 4 : ℝ) ≤ (3 / 2) ^ d := by
          calc (9 / 4 : ℝ) = (3 / 2) ^ 2 := by norm_num
            _ ≤ (3 / 2) ^ d := pow_le_pow_right₀ (by norm_num) hd2
        have := mul_le_mul_of_nonneg_left hU hVpos.le
        rw [hWdef]; nlinarith [this]
      have hWpos : (0 : ℝ) < W := by positivity
      linarith
    rw [eq_div_iff (ne_of_gt hdenz)]
    field_simp [ne_of_gt hdenW]
    have hpow1 : (2 : ℝ) ^ (s + delta) = (2 : ℝ) ^ s * (2 : ℝ) ^ delta := pow_add _ _ _
    have hK2 : K = 2 * (2 : ℝ) ^ s := by rw [hKdef, pow_succ]; ring
    have he2 : e = 1 / (2 : ℝ) ^ delta := by
      rw [hedef, div_pow, one_pow]
    rw [hWzp, hpow1, hK2, he2]
    field_simp
    ring
  -- A0 / (1 - eps) = f(u)
  have hA0 : ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a) / (1 - ((2 : ℝ) ^ a + (3 / 2) ^ s) / 2 ^ (s + a + 1 + delta))
      = (2 * u + 2 * V - 4) / (K * u - (u + V) * e) := by
    have hP : (0 : ℝ) < (2 : ℝ) ^ (s + a) := by positivity
    have hKu : K * u = 2 * (2 : ℝ) ^ (s + a) := by
      rw [hKdef, hudef, ← pow_add, show s + 1 + a = (s + a) + 1 by omega,
        pow_succ]
      ring
    have he2 : e = 1 / (2 : ℝ) ^ delta := by rw [hedef, div_pow, one_pow]
    have hpow2 : (2 : ℝ) ^ (s + a + 1 + delta)
        = 2 * (2 : ℝ) ^ (s + a) * (2 : ℝ) ^ delta := by
      rw [show s + a + 1 + delta = (s + a) + (delta + 1) by omega, pow_add, pow_succ]
      ring
    have hu2 : u ≤ (2 : ℝ) ^ (s + a) := by
      rw [hudef]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hV2 : V ≤ (2 : ℝ) ^ (s + a) := by
      have h1 : V ≤ (2 : ℝ) ^ s := by
        rw [hVdef]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) s
      have h2 : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (s + a) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hbig : 2 * (2 : ℝ) ^ (s + a) < (2 : ℝ) ^ (s + a + 1 + delta) := by
      rw [hpow2]
      have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ delta := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ delta := pow_le_pow_right₀ (by norm_num) hD
      nlinarith [hP, h8]
    have hlt : (u + V) / (2 : ℝ) ^ (s + a + 1 + delta) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hQne : (1 - (u + V) / (2 : ℝ) ^ (s + a + 1 + delta)) ≠ 0 :=
      ne_of_gt (by linarith)
    have hdenne : (2 : ℝ) ^ (s + a + 1 + delta) - (u + V) ≠ 0 :=
      ne_of_gt (by linarith)
    have huK : u * K = 2 * (2 : ℝ) ^ (s + a) := by
      rw [mul_comm]; exact hKu
    rw [← hudef, ← hVdef, eq_div_iff (ne_of_gt hdenu)]
    field_simp [hpow2, ne_of_gt hP, hQne]
    have hdenne2 : 2 * (2 : ℝ) ^ (s + a) * (2 : ℝ) ^ delta - (u + V) ≠ 0 := by
      rw [← hpow2]; exact hdenne
    rw [huK, he2, hpow2]
    field_simp [hdenne2, show (2 : ℝ) ^ delta ≠ 0 by positivity]
    ring
  rw [hA0]
  have hgoal : (2 : ℝ) ^ delta * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))
      = (2 : ℝ) ^ delta * ((2 * zp + 2 * V - 4) / (2 * W - zp - V)) := rfl
  rw [hgoal, hAN]
  exact hf

theorem cdea_le_max_sandwich_counts_stage60 (s delta d a : ℕ) (c : ℝ)
    {z z3 zstar W Wstar corr : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hs : 2 ≤ s) (hsd : 3 ≤ s + delta)
    (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta))
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ z)
    (hc : (80 / 247) / 2 ^ D ≤ c)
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
            - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a))) < c ∧ ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) < c
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c := by
  have hnorm := normalized_le s delta d a D hs ha hd2 hD hdelta hzp
  have hcA : ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) = (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) / 2 ^ D := by
    field_simp
  apply cdea_le_max_sandwich_counts_stage59 s delta d a c had ha hsd hd2 hzp
    hW hWs hcA hD hz1 hz2 hzstar hzle hc
  rcases hcase with h | h | h | h
  · exact Or.inl ⟨hnorm, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · exact Or.inr (Or.inl ⟨hnorm, h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

#print axioms normalized_le
#print axioms cdea_le_max_sandwich_counts_stage60
end CollatzConjecture.ThrDExtremalityStage60
