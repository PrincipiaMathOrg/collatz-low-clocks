import Mathlib

/-!
E_peak near-miss window emptiness, conditional on the explicit Rhin
height-form hypothesis `Q ^ (-13.3) ≤ |u log 2 + v log 3|`
(n-fb32ad7328, n-31b3fa58f8).  The hypothesis is a theorem argument,
never an axiom.  Finite range `s < 256` is an exact integer check;
`s ≥ 256` weakens `-13.3` to `-14` and uses induction.
-/

namespace EpeakNearMissRhin

set_option maxRecDepth 100000 in
/-- Exact finite check: no window hits for `16 ≤ s < 256`, `2 ≤ d < 45`.
Window would give `B > A` and `75 * 3^s * (B - A) < 2^(s+1) * B`
with `A = 3^(2s+1)`, `B = 2^(3s+d+2)`. -/
theorem finite_check :
    ∀ s : Fin 256, ∀ d : Fin 45, 16 ≤ s.val → 2 ≤ d.val →
      ¬ (3 ^ (2 * s.val + 1) < 2 ^ (3 * s.val + d.val + 2) ∧
        75 * 3 ^ s.val * (2 ^ (3 * s.val + d.val + 2) - 3 ^ (2 * s.val + 1)) <
          2 ^ (s.val + 1) * 2 ^ (3 * s.val + d.val + 2)) := by
  decide

set_option maxRecDepth 100000 in
/-- Analytic tail bound at exponent 14 (weaker than Rhin's 13.3). -/
theorem pow_bound (s : ℕ) (hs : 256 ≤ s) :
    27 / 1000 * (5 * s : ℝ) ^ 14 ≤ (3 / 2 : ℝ) ^ s := by
  induction s, hs using Nat.le_induction with
  | base =>
      norm_num
  | succ n hn ih =>
      have hnR : (256 : ℝ) ≤ n := by exact_mod_cast hn
      have hstep : ((5 * (n + 1 : ℕ) : ℝ)) ^ 14 ≤ (3 / 2) * (5 * n : ℝ) ^ 14 := by
        have h1 : (5 * (n + 1 : ℕ) : ℝ) = 5 * n * (1 + 1 / n) := by
          push_cast
          field_simp
        rw [h1, mul_pow]
        have hbern : (1 : ℝ) - 14 / (n + 1) ≤ (1 - 1 / (n + 1 : ℝ)) ^ 14 := by
          have h := one_add_mul_le_pow (a := (-(1 / (n + 1 : ℝ)))) (n := 14)
            (by
              have hle : (1 : ℝ) / (n + 1) ≤ 1 := by
                rw [div_le_one (by positivity : (0 : ℝ) < n + 1)]
                linarith
              linarith)
          simp only [Nat.cast_ofNat] at h
          convert h using 1 <;> field_simp <;> ring
        have hpos : (0 : ℝ) < 1 - 14 / (n + 1) := by
          rw [sub_pos, div_lt_one (by positivity : (0 : ℝ) < n + 1)]
          linarith
        have hrec : (1 + 1 / (n : ℝ)) ^ 14 ≤ 3 / 2 := by
          have heq : (1 + 1 / (n : ℝ)) = (1 - 1 / (n + 1 : ℝ))⁻¹ := by
            field_simp
            simp [div_self (show (n : ℝ) ≠ 0 by positivity)]
          rw [heq, inv_pow]
          rw [inv_le_iff_one_le_mul₀ (pow_pos (by
            rw [sub_pos, div_lt_one (by positivity : (0 : ℝ) < n + 1)]
            linarith) 14)]
          calc (1 : ℝ) ≤ (3 / 2) * (1 - 14 / (n + 1)) := by
                have h42 : 21 / (n + 1 : ℝ) ≤ 1 / 2 := by
                  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
                  linarith
                have hexp : (3 / 2) * (1 - 14 / (n + 1 : ℝ)) =
                    3 / 2 - 21 / (n + 1) := by field_simp; ring
                linarith
            _ ≤ (3 / 2) * (1 - 1 / (n + 1 : ℝ)) ^ 14 :=
                mul_le_mul_of_nonneg_left hbern (by norm_num)
        calc (5 * n : ℝ) ^ 14 * (1 + 1 / n) ^ 14
            ≤ (5 * n : ℝ) ^ 14 * (3 / 2) :=
              mul_le_mul_of_nonneg_left hrec (by positivity)
          _ = 3 / 2 * (5 * n : ℝ) ^ 14 := by ring
      calc 27 / 1000 * (5 * (n + 1 : ℕ) : ℝ) ^ 14
          ≤ 27 / 1000 * ((3 / 2) * (5 * n : ℝ) ^ 14) :=
            mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = (3 / 2) * (27 / 1000 * (5 * n : ℝ) ^ 14) := by ring
        _ ≤ (3 / 2) * (3 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

set_option maxRecDepth 100000 in
/-- Main conditional theorem, exactly as delegated. -/
theorem window_empty
    (H : ∀ u v : ℤ, 2 ≤ max |u| |v| →
      ((max |u| |v| : ℝ)) ^ (-13.3 : ℝ) ≤
        |u * Real.log 2 + v * Real.log 3|)
    (s δ : ℕ) (hs : 16 ≤ s) (hδ : 2 ≤ δ) :
    ¬ (0 < 3 - (9 / 4) * (2 : ℝ) ^ (-(δ : ℝ)) * (9 / 8) ^ s ∧
      3 - (9 / 4) * (2 : ℝ) ^ (-(δ : ℝ)) * (9 / 8) ^ s <
        0.08 / (3 / 2 : ℝ) ^ s) := by
  rintro ⟨h1, h2⟩
  set K : ℝ := (9 / 4) * (2 : ℝ) ^ (-(δ : ℝ)) * (9 / 8) ^ s with hKdef
  set A : ℝ := (3 : ℝ) ^ (2 * s + 1) with hAdef
  set B : ℝ := (2 : ℝ) ^ (3 * s + δ + 2) with hBdef
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have hKpos : 0 < K := by positivity
  have hKeq : K = 3 * A / B := by
    rw [hKdef, hAdef, hBdef]
    have h2δ : (2 : ℝ) ^ (-(δ : ℝ)) = 1 / (2 : ℝ) ^ δ := by
      rw [show (-(δ : ℝ)) = ((-(δ : ℤ) : ℤ) : ℝ) by simp,
        Real.rpow_intCast, zpow_neg, zpow_natCast, one_div]
    rw [h2δ, div_pow]
    have e1 : (9 : ℝ) ^ s = 3 ^ (2 * s) := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
    have e2 : (8 : ℝ) ^ s = 2 ^ (3 * s) := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
    rw [e1, e2]
    field_simp
    rw [pow_add, pow_add, pow_add]
    ring
  have hV : (1 : ℝ) ≤ (3 / 2) ^ s := one_le_pow₀ (by norm_num)
  have hKlt : K < 3 := by linarith
  have hKgt : 2 < K := by
    have : 0.08 / (3 / 2 : ℝ) ^ s ≤ 0.08 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hAB : A < B := by
    rw [hKeq] at hKlt
    rw [div_lt_iff₀ hBpos] at hKlt
    linarith
  by_cases hs256 : s < 256
  · -- Finite range: first δ ≤ 44, then exact integer check.
    have hδ44 : δ < 45 := by
      by_contra hcon
      push Not at hcon
      have hnum : (9 : ℝ) ^ 255 < 2 ^ 809 := by
        have h : (9 : ℕ) ^ 255 < 2 ^ 809 := by
          set_option maxRecDepth 100000 in decide
        exact_mod_cast h
      have hKle : K ≤ (9 / 4) * (1 / (2 : ℝ) ^ 45) * (9 / 8) ^ 255 := by
        rw [hKdef]
        have h2δ : (2 : ℝ) ^ (-(δ : ℝ)) = 1 / (2 : ℝ) ^ δ := by
          rw [show (-(δ : ℝ)) = ((-(δ : ℤ) : ℤ) : ℝ) by simp,
            Real.rpow_intCast, zpow_neg, zpow_natCast, one_div]
        rw [h2δ]
        apply mul_le_mul _ (pow_le_pow_right₀ (by norm_num) (by omega : s ≤ 255))
          (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) hcon)
      have hlt2 : (9 / 4) * (1 / (2 : ℝ) ^ 45) * (9 / 8) ^ 255 < 2 := by
        rw [div_pow, ← mul_div_assoc]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 ^ 255)]
        have e8 : (8 : ℝ) ^ 255 = 2 ^ 765 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
        rw [e8]
        have : (9 / 4) * (1 / (2 : ℝ) ^ 45) * 9 ^ 255 < 2 * 2 ^ 765 := by
          have heq45 : (9 / 4) * (1 / (2 : ℝ) ^ 45) * 9 ^ 255 =
              (9 / 4 * 9 ^ 255) / 2 ^ 45 := by field_simp
          rw [heq45, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ 45)]
          calc (9 / 4 : ℝ) * 9 ^ 255 < (2 : ℝ) ^ 810 := by
                have h9nat : (9 : ℕ) ^ 256 < 2 ^ 812 := by
                  set_option maxRecDepth 100000 in decide
                have h9 : (9 : ℝ) ^ 256 < 2 ^ 812 := by exact_mod_cast h9nat
                have heq9 : (9 / 4 : ℝ) * 9 ^ 255 = 9 ^ 256 / 4 := by ring
                have h810 : (2 : ℝ) ^ 812 = 4 * 2 ^ 810 := by
                  rw [show (812 : ℕ) = 810 + 2 by norm_num, pow_add]
                  ring
                rw [heq9]
                linarith
            _ ≤ (2 : ℝ) ^ 811 :=
                pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ = (2 : ℝ) * 2 ^ 765 * 2 ^ 45 := by
                rw [show (811 : ℕ) = 1 + 765 + 45 by norm_num, pow_add, pow_add]
                ring
        convert this using 1 <;> ring
      linarith
    have hwidth : 75 * (3 : ℝ) ^ s * (B - A) < 2 ^ (s + 1) * B := by
      have hw : 3 * (B - A) / B < 2 ^ (s + 1) / (25 * (3 : ℝ) ^ s) := by
        have heq1 : 3 - K = 3 * (B - A) / B := by
          rw [hKeq]; field_simp
        have heq2 : (0.08 : ℝ) / (3 / 2) ^ s = 2 ^ (s + 1) / (25 * (3 : ℝ) ^ s) := by
          rw [div_pow]
          field_simp
          rw [pow_succ]
          ring
        rw [heq1] at h2
        rwa [heq2] at h2
      rw [div_lt_iff₀ hBpos] at hw
      have hw2 := mul_lt_mul_of_pos_left hw
        (show (0 : ℝ) < 25 * 3 ^ s by positivity)
      field_simp at hw2
      nlinarith [hw2]
    have hnat : 75 * 3 ^ s * (2 ^ (3 * s + δ + 2) - 3 ^ (2 * s + 1)) <
        2 ^ (s + 1) * 2 ^ (3 * s + δ + 2) := by
      have hABnat : 3 ^ (2 * s + 1) < 2 ^ (3 * s + δ + 2) := by
        have : (3 : ℝ) ^ (2 * s + 1) < (2 : ℝ) ^ (3 * s + δ + 2) := hAB
        exact_mod_cast this
      have hcast : ((75 * 3 ^ s * (2 ^ (3 * s + δ + 2) - 3 ^ (2 * s + 1)) : ℕ) : ℝ) <
          ((2 ^ (s + 1) * 2 ^ (3 * s + δ + 2) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hABnat.le]
        convert hwidth using 1 <;> simp [hAdef, hBdef] <;> ring
      exact_mod_cast hcast
    have hABnat : 3 ^ (2 * s + 1) < 2 ^ (3 * s + δ + 2) := by
      have : (3 : ℝ) ^ (2 * s + 1) < (2 : ℝ) ^ (3 * s + δ + 2) := hAB
      exact_mod_cast this
    exact finite_check ⟨s, hs256⟩ ⟨δ, hδ44⟩ hs hδ ⟨hABnat, hnat⟩
  · -- Analytic range s ≥ 256.
    push Not at hs256
    have hδs : δ ≤ s := by
      by_contra hcon
      push Not at hcon
      have hKle : K ≤ 9 / 8 := by
        rw [hKdef]
        have h2δ : (2 : ℝ) ^ (-(δ : ℝ)) = 1 / (2 : ℝ) ^ δ := by
          rw [show (-(δ : ℝ)) = ((-(δ : ℤ) : ℤ) : ℝ) by simp,
            Real.rpow_intCast, zpow_neg, zpow_natCast, one_div]
        rw [h2δ]
        have hle : (1 / (2 : ℝ) ^ δ) * (9 / 8) ^ s ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ δ)]
          calc (9 / 8 : ℝ) ^ s ≤ 2 ^ s := by
                apply pow_le_pow_left₀ (by norm_num) (by norm_num)
            _ ≤ 1 / 2 * 2 ^ δ := by
                rw [show (1 / 2 : ℝ) * 2 ^ δ = 2 ^ (δ - 1) by
                  cases δ with
                  | zero => omega
                  | succ t => simp [pow_succ]; ring]
                exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc 9 / 4 * (1 / (2 : ℝ) ^ δ) * (9 / 8) ^ s
            = 9 / 4 * ((1 / (2 : ℝ) ^ δ) * (9 / 8) ^ s) := by ring
          _ ≤ 9 / 4 * (1 / 2) :=
              mul_le_mul_of_nonneg_left hle (by norm_num)
          _ = 9 / 8 := by norm_num
      linarith
    -- Λ and its two bounds.
    set Λ : ℝ := (3 * s + δ + 2 : ℝ) * Real.log 2 - (2 * s + 1 : ℝ) * Real.log 3 with hΛdef
    have hΛeq : Λ = -Real.log (K / 3) := by
      rw [hKeq]
      have : 3 * A / B / 3 = A / B := by field_simp
      rw [this, hΛdef, hAdef, hBdef, Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hΛpos : 0 < Λ := by
      rw [hΛeq]
      have : K / 3 < 1 := by linarith
      have := Real.log_neg (by positivity : (0 : ℝ) < K / 3) this
      linarith
    have hΛupper : Λ < 27 / 1000 * (2 / 3 : ℝ) ^ s := by
      set x : ℝ := (3 - K) / 3 with hxdef
      have hxpos : 0 < x := by rw [hxdef]; linarith
      have hxlt : x < 2 / 75 * (2 / 3 : ℝ) ^ s := by
        rw [hxdef]
        have heq : (0.08 : ℝ) / (3 / 2) ^ s = 2 / 25 * (2 / 3) ^ s := by
          rw [div_pow, div_pow]
          field_simp
          ring
        rw [heq] at h2
        linarith
      have hxsmall : x < 1 / 1000 := by
        have h23 : (2 / 3 : ℝ) ^ s ≤ (2 / 3) ^ 16 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
        nlinarith [hxlt, h23, show (0 : ℝ) < (2 / 3) ^ s by positivity]
      have hlog : Λ ≤ x / (1 - x) := by
        have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - x by linarith)
        have hK3 : K / 3 = 1 - x := by rw [hxdef]; ring
        rw [hΛeq, hK3]
        have hx1 : x / (1 - x) + 1 = (1 - x)⁻¹ := by
          have hx1ne : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr (by linarith : (1 : ℝ) ≠ x)
          field_simp
          ring
        linarith
      calc Λ ≤ x / (1 - x) := hlog
        _ ≤ 1000 / 999 * x := by
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - x)]
            nlinarith [hxpos, hxsmall]
        _ < 1000 / 999 * (2 / 75 * (2 / 3 : ℝ) ^ s) :=
            mul_lt_mul_of_pos_left hxlt (by norm_num)
        _ ≤ 27 / 1000 * (2 / 3 : ℝ) ^ s := by
            have : (0 : ℝ) < (2 / 3) ^ s := by positivity
            nlinarith
    -- Rhin lower bound.
    have hQ : max |(((3 * s + δ + 2 : ℕ) : ℤ) : ℝ)| |((-(2 * s + 1 : ℕ) : ℤ) : ℝ)| =
        3 * s + δ + 2 := by
      push_cast
      rw [abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by positivity)]
      apply max_eq_left
      push_cast
      have hsR : (16 : ℝ) ≤ s := by exact_mod_cast hs
      have hδR : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
      linarith
    have hH := H ((3 * s + δ + 2 : ℕ) : ℤ) (-(2 * s + 1 : ℕ) : ℤ) (by
      apply le_max_of_le_left
      rw [abs_of_nonneg (by positivity)]
      omega)
    rw [hQ] at hH
    have hΛabs : |((3 * s + δ + 2 : ℕ) : ℤ) * Real.log 2 +
        (-(2 * s + 1 : ℕ) : ℤ) * Real.log 3| = Λ := by
      have heqΛ : (((3 * s + δ + 2 : ℕ) : ℤ) : ℝ) * Real.log 2 +
          ((-(2 * s + 1 : ℕ) : ℤ) : ℝ) * Real.log 3 = Λ := by
        rw [hΛdef]
        push_cast
        ring
      rw [heqΛ, abs_of_pos hΛpos]
    rw [hΛabs] at hH
    have hQpos : (1 : ℝ) ≤ 3 * s + δ + 2 := by
      have hsR : (16 : ℝ) ≤ s := by exact_mod_cast hs
      have hδR : (0 : ℝ) ≤ δ := by positivity
      linarith
    have hlower : 1 / (5 * s : ℝ) ^ 14 ≤ Λ := by
      calc 1 / (5 * s : ℝ) ^ 14 ≤ 1 / (3 * s + δ + 2 : ℝ) ^ 14 := by
            apply one_div_le_one_div_of_le (by positivity)
            apply pow_le_pow_left₀ (by positivity)
            have hsR : (256 : ℝ) ≤ s := by exact_mod_cast hs256
            have hδR : (δ : ℝ) ≤ s := by exact_mod_cast hδs
            linarith
        _ = (3 * s + δ + 2 : ℝ) ^ (-14 : ℝ) := by
            rw [show (-14 : ℝ) = ((-14 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
              zpow_neg, zpow_ofNat, one_div]
        _ ≤ (3 * s + δ + 2 : ℝ) ^ (-13.3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hQpos (by norm_num)
        _ ≤ Λ := hH
    have htail := pow_bound s hs256
    have hcontra : 27 / 1000 * (2 / 3 : ℝ) ^ s ≤ 1 / (5 * s : ℝ) ^ 14 := by
      have heq2 : 27 / 1000 * (2 / 3 : ℝ) ^ s = (27 / 1000 * 2 ^ s) / 3 ^ s := by
        rw [div_pow]
        field_simp
      have hdiv : (1 / (5 * s : ℝ) ^ 14) * 3 ^ s = 3 ^ s / (5 * s) ^ 14 := by ring
      rw [heq2, div_le_iff₀ (by positivity : (0 : ℝ) < 3 ^ s), hdiv,
        le_div_iff₀ (by positivity : (0 : ℝ) < (5 * s) ^ 14)]
      have heq : (3 / 2 : ℝ) ^ s = 3 ^ s / 2 ^ s := div_pow 3 2 s
      rw [heq] at htail
      have h2 := mul_le_mul_of_nonneg_left htail
        (show (0 : ℝ) ≤ 2 ^ s by positivity)
      rw [mul_div_cancel₀ _ (show (2 : ℝ) ^ s ≠ 0 by positivity)] at h2
      convert h2 using 1 <;> ring
    linarith

#print axioms finite_check
#print axioms pow_bound
#print axioms window_empty

end EpeakNearMissRhin
