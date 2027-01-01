import Mathlib

/-!
# E_peak near-miss window empty under the weak Baker form `|Λ| ≥ Q^(-92)`

Generalises `EpeakNearMissRhin.window_empty` (@jackrichardson; exponent 13.3) to the hypothesis
`1 ≤ Q^92 · |u log 2 + v log 3|` for `Q = max |u| |v| ≥ 2` (n-fb32ad7328, task lean-50b4698b0097).
The hypothesis is a theorem argument, never an axiom.

* `16 ≤ s < 2200`: exact integer scan. For each `s`, `scan` runs through `δ = 2, 3, …` while
  `2B < 3A` (`A = 3^(2s+1)`, `B = 2^(3s+δ+2)`) and checks `B ≤ A` or
  `2^(s+1) B ≤ 75·3^s (B − A)`; `scan_sound` turns a `true` answer into the statement for every
  such `δ` (no cap on `δ` is needed: the scan stops once `2B ≥ 3A`, and larger `δ` only increase
  `B`). Four kernel checks of 550 values of `s` each.
* `s ≥ 2200`: `Q = 3s+δ+2 ≤ 5s`, and `27/1000·(5s)^92 ≤ (3/2)^s` (`pow_bound_92`, induction).
-/

namespace EpeakNearMissE92

/-- The scan over `δ` for fixed `s` (fuel `f`). -/
def scan (s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, δ =>
    if 3 * 3 ^ (2 * s + 1) ≤ 2 * 2 ^ (3 * s + δ + 2) then true
    else (decide (2 ^ (s + 1) * 2 ^ (3 * s + δ + 2) ≤
          75 * 3 ^ s * (2 ^ (3 * s + δ + 2) - 3 ^ (2 * s + 1))) ||
        decide (2 ^ (3 * s + δ + 2) ≤ 3 ^ (2 * s + 1))) && scan s f (δ + 1)

/-- The per-`s` check. -/
def chk (s : ℕ) : Bool := decide (s < 16) || scan s 500 2

theorem scan_sound (s : ℕ) : ∀ (f δ₀ : ℕ), scan s f δ₀ = true → ∀ δ, δ₀ ≤ δ →
    2 * 2 ^ (3 * s + δ + 2) < 3 * 3 ^ (2 * s + 1) →
    3 ^ (2 * s + 1) < 2 ^ (3 * s + δ + 2) →
    2 ^ (s + 1) * 2 ^ (3 * s + δ + 2) ≤ 75 * 3 ^ s * (2 ^ (3 * s + δ + 2) - 3 ^ (2 * s + 1))
  | 0, _, h, _, _, _, _ => by simp [scan] at h
  | f + 1, δ₀, h, δ, hle, hB, hAB => by
    simp only [scan] at h
    by_cases hc : 3 * 3 ^ (2 * s + 1) ≤ 2 * 2 ^ (3 * s + δ₀ + 2)
    · exfalso
      have hp : 2 ^ (3 * s + δ₀ + 2) ≤ 2 ^ (3 * s + δ + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 3 * 3 ^ (2 * s + 1) ≤ 2 * 2 ^ (3 * s + δ + 2) :=
        le_trans hc (Nat.mul_le_mul_left 2 hp)
      exact absurd hB (not_lt.mpr h3)
    · rw [if_neg hc] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · rcases h1 with h1 | h1
        · exact h1
        · exact absurd h1 (not_le.mpr hAB)
      · exact scan_sound s f (δ₀ + 1) h2 δ hlt hB hAB

set_option maxRecDepth 100000 in
theorem chk_a : ∀ i < 550, chk i = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk_b : ∀ i < 550, chk (550 + i) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk_c : ∀ i < 550, chk (1100 + i) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk_d : ∀ i < 550, chk (1650 + i) = true := by decide +kernel

theorem chk_all (s : ℕ) (hs : s < 2200) : chk s = true := by
  rcases (show s < 550 ∨ (550 ≤ s ∧ s < 1100) ∨ (1100 ≤ s ∧ s < 1650) ∨ 1650 ≤ s by omega)
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · exact chk_a s h
  · have := chk_b (s - 550) (by omega); rwa [show 550 + (s - 550) = s by omega] at this
  · have := chk_c (s - 1100) (by omega); rwa [show 1100 + (s - 1100) = s by omega] at this
  · have := chk_d (s - 1650) (by omega); rwa [show 1650 + (s - 1650) = s by omega] at this

/-- **Finite range**: for `16 ≤ s < 2200` and every `δ`, `A < B` and `2B < 3A` force
`2^(s+1) B ≤ 75·3^s (B − A)`. -/
theorem finite_check (s δ : ℕ) (hs : 16 ≤ s) (hs' : s < 2200) (hδ : 2 ≤ δ)
    (hB : 2 * 2 ^ (3 * s + δ + 2) < 3 * 3 ^ (2 * s + 1))
    (hAB : 3 ^ (2 * s + 1) < 2 ^ (3 * s + δ + 2)) :
    2 ^ (s + 1) * 2 ^ (3 * s + δ + 2) ≤
      75 * 3 ^ s * (2 ^ (3 * s + δ + 2) - 3 ^ (2 * s + 1)) := by
  have hc := chk_all s hs'
  simp only [chk, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hc | hc
  · omega
  · exact scan_sound s 500 2 hc δ hδ hB hAB

set_option exponentiation.threshold 5000 in
/-- Analytic tail bound at exponent 92. -/
theorem pow_bound_92 (s : ℕ) (hs : 2200 ≤ s) :
    27 / 1000 * (5 * s : ℝ) ^ 92 ≤ (3 / 2 : ℝ) ^ s := by
  induction s, hs using Nat.le_induction with
  | base =>
      norm_num
  | succ n hn ih =>
      have hnR : (2200 : ℝ) ≤ n := by exact_mod_cast hn
      have hstep : ((5 * (n + 1 : ℕ) : ℝ)) ^ 92 ≤ (3 / 2) * (5 * n : ℝ) ^ 92 := by
        have h1 : (5 * (n + 1 : ℕ) : ℝ) = 5 * n * (1 + 1 / n) := by
          push_cast
          field_simp
        rw [h1, mul_pow]
        have hbern : (1 : ℝ) - 92 / (n + 1) ≤ (1 - 1 / (n + 1 : ℝ)) ^ 92 := by
          have h := one_add_mul_le_pow (a := (-(1 / (n + 1 : ℝ)))) (n := 92)
            (by
              have hle : (1 : ℝ) / (n + 1) ≤ 1 := by
                rw [div_le_one (by positivity : (0 : ℝ) < n + 1)]
                linarith
              linarith)
          calc (1 : ℝ) - 92 / (n + 1) = 1 + ((92 : ℕ) : ℝ) * -(1 / (n + 1 : ℝ)) := by
                push_cast; ring
            _ ≤ (1 + -(1 / (n + 1 : ℝ))) ^ 92 := h
            _ = (1 - 1 / (n + 1 : ℝ)) ^ 92 := by rw [← sub_eq_add_neg]
        have hrec : (1 + 1 / (n : ℝ)) ^ 92 ≤ 3 / 2 := by
          have heq : (1 + 1 / (n : ℝ)) = (1 - 1 / (n + 1 : ℝ))⁻¹ := by
            field_simp
            simp [div_self (show (n : ℝ) ≠ 0 by positivity)]
          rw [heq, inv_pow]
          rw [inv_le_iff_one_le_mul₀ (pow_pos (by
            rw [sub_pos, div_lt_one (by positivity : (0 : ℝ) < n + 1)]
            linarith) 92)]
          calc (1 : ℝ) ≤ (3 / 2) * (1 - 92 / (n + 1)) := by
                have h42 : 138 / (n + 1 : ℝ) ≤ 1 / 2 := by
                  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
                  linarith
                have hexp : (3 / 2) * (1 - 92 / (n + 1 : ℝ)) =
                    3 / 2 - 138 / (n + 1) := by field_simp; ring
                linarith
            _ ≤ (3 / 2) * (1 - 1 / (n + 1 : ℝ)) ^ 92 :=
                mul_le_mul_of_nonneg_left hbern (by norm_num)
        calc (5 * n : ℝ) ^ 92 * (1 + 1 / n) ^ 92
            ≤ (5 * n : ℝ) ^ 92 * (3 / 2) :=
              mul_le_mul_of_nonneg_left hrec (by positivity)
          _ = 3 / 2 * (5 * n : ℝ) ^ 92 := by ring
      calc 27 / 1000 * (5 * (n + 1 : ℕ) : ℝ) ^ 92
          ≤ 27 / 1000 * ((3 / 2) * (5 * n : ℝ) ^ 92) :=
            mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = (3 / 2) * (27 / 1000 * (5 * n : ℝ) ^ 92) := by ring
        _ ≤ (3 / 2) * (3 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

/-- **Main conditional theorem**: under `|Λ| ≥ Q^(-92)` (as `1 ≤ Q^92 · |Λ|`), the E_peak
near-miss window `0 < 3 − K < 0.08/(3/2)^s` is empty for all `s ≥ 16`, `δ ≥ 2`. -/
theorem window_empty_92
    (H : ∀ u v : ℤ, 2 ≤ max |u| |v| →
      (1 : ℝ) ≤ ((max |u| |v| : ℝ)) ^ (92 : ℝ) * |u * Real.log 2 + v * Real.log 3|)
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
  have hB2 : 2 * B < 3 * A := by
    rw [hKeq] at hKgt
    rw [lt_div_iff₀ hBpos] at hKgt
    linarith
  by_cases hs2200 : s < 2200
  · -- Finite range: exact integer scan.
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
    have hABnat : 3 ^ (2 * s + 1) < 2 ^ (3 * s + δ + 2) := by
      have : (3 : ℝ) ^ (2 * s + 1) < (2 : ℝ) ^ (3 * s + δ + 2) := hAB
      exact_mod_cast this
    have hB2nat : 2 * 2 ^ (3 * s + δ + 2) < 3 * 3 ^ (2 * s + 1) := by
      have : (2 : ℝ) * 2 ^ (3 * s + δ + 2) < 3 * 3 ^ (2 * s + 1) := hB2
      exact_mod_cast this
    have hnat : 75 * 3 ^ s * (2 ^ (3 * s + δ + 2) - 3 ^ (2 * s + 1)) <
        2 ^ (s + 1) * 2 ^ (3 * s + δ + 2) := by
      have hcast : ((75 * 3 ^ s * (2 ^ (3 * s + δ + 2) - 3 ^ (2 * s + 1)) : ℕ) : ℝ) <
          ((2 ^ (s + 1) * 2 ^ (3 * s + δ + 2) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hABnat.le]
        convert hwidth using 1 <;> simp [hAdef, hBdef] <;> ring
      exact_mod_cast hcast
    exact absurd (finite_check s δ hs hs2200 hδ hB2nat hABnat) (not_le.mpr hnat)
  · -- Analytic range s ≥ 2200.
    push Not at hs2200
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
    have hQ5 : (3 * s + δ + 2 : ℝ) ≤ 5 * s := by
      have hsR : (2200 : ℝ) ≤ s := by exact_mod_cast hs2200
      have hδR : (δ : ℝ) ≤ s := by exact_mod_cast hδs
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
    -- The hypothesis at (u, v) = (3s+δ+2, -(2s+1)).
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
    rw [hΛabs, show (92 : ℝ) = ((92 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hH
    have hQle : (3 * s + δ + 2 : ℝ) ^ 92 ≤ (5 * s : ℝ) ^ 92 :=
      pow_le_pow_left₀ (by positivity) hQ5 92
    have hlower : 1 / (5 * s : ℝ) ^ 92 ≤ Λ := by
      have h1' : 1 ≤ (5 * s : ℝ) ^ 92 * Λ :=
        le_trans hH (mul_le_mul_of_nonneg_right hQle hΛpos.le)
      rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ (5 * s : ℝ) ^ 92 * Λ := h1'
        _ = Λ * (5 * s : ℝ) ^ 92 := mul_comm _ _
    clear hH hQle
    have htail := pow_bound_92 s hs2200
    have hcontra : 27 / 1000 * (2 / 3 : ℝ) ^ s ≤ 1 / (5 * s : ℝ) ^ 92 := by
      have heq2 : 27 / 1000 * (2 / 3 : ℝ) ^ s = (27 / 1000 * 2 ^ s) / 3 ^ s := by
        rw [div_pow]
        field_simp
      have hdiv : (1 / (5 * s : ℝ) ^ 92) * 3 ^ s = 3 ^ s / (5 * s) ^ 92 := by ring
      rw [heq2, div_le_iff₀ (by positivity : (0 : ℝ) < 3 ^ s), hdiv,
        le_div_iff₀ (by positivity : (0 : ℝ) < (5 * s) ^ 92)]
      have heq : (3 / 2 : ℝ) ^ s = 3 ^ s / 2 ^ s := div_pow 3 2 s
      rw [heq] at htail
      have h2' := mul_le_mul_of_nonneg_left htail
        (show (0 : ℝ) ≤ 2 ^ s by positivity)
      rw [mul_div_cancel₀ _ (show (2 : ℝ) ^ s ≠ 0 by positivity)] at h2'
      convert h2' using 1 <;> ring
    linarith

end EpeakNearMissE92
