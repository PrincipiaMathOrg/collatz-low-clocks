import Mathlib
import Collatz.Community.Ledger.DBPrimeEvertse

/-!
# A run-growth bound for every orbit, with no hypothesis, from Evertse's S-unit bound

**Statement** (draft 2 of findings n-be3218d283, `work/abc-map/delegate_drafts.txt`).
For every `ε > 0` there is `C > 0` such that whenever `k ≥ 1`, `l ≥ 1`, `a > 0` and
`3^k a + 2^l = 2^(l+k') a' + 1` (the four-term `{2,3}`-unit equation of a run), we have
`C · 2^(l+k') ≤ a · (3^k a)^ε`.

**Derivation.** Evertse's Corollary 1 over `ℚ`, `Rat.finite_setOf_sum_eq_zero_of_gcd_eq_one`
(`HV18EvertseDischarge.lean`), with `ι = Fin 4`, `S₀ = {2, 3}`, `c = 1`, `d = 1 - δ` where
`δ = min ε 1`, applied to `y = (3^k a, 2^l, -1, -Z)` with `Z = 2^(l+k') a'`. It sums to `0`, no
nonempty proper subsum vanishes (`3^k a ≥ 3`, `2^l ≥ 2`) and `gcd y = 1` (a coordinate is `-1`).
With `N z = |z|·|z|₂·|z|₃` (`EvertseDB.sixNorm`): `N(3^k a) ≤ a`, `N(2^l) ≤ 1`, `N(-1) ≤ 1`,
`N(-Z) ≤ a'`, and `max |y_i| ≥ Z`.
* Generic `y`: `Z^(1-δ) < a a'`, i.e. `2^(l+k') < a Z^δ`. Since `2^l ∣ 3^k a - 1 > 0`,
  `2^l < 3^k a`, so `Z ≤ 2 · 3^k a` and `2^(l+k') ≤ 2 a (3^k a)^ε`.
* Exceptional `y` (a finite set): `2^(l+k') ≤ Z ≤ B`, the largest `|y 3|` over the set.
So `C = 1 / (2 (B + 1))` works. `C` is ineffective (Evertse's finiteness is ineffective).
-/

set_option autoImplicit false

namespace Collatz.AbcChain
namespace EvertseRun

open EvertseDB

/-- No nonempty proper subsum of `(X, P, -1, -(X + P - 1))` vanishes when `X ≥ 3`, `P ≥ 2`. -/
theorem sub4 (X P : ℤ) (hX : 3 ≤ X) (hP : 2 ≤ P) (y : Fin 4 → ℤ)
    (h0 : y 0 = X) (h1 : y 1 = P) (h2 : y 2 = -1) (h3 : y 3 = -(X + P - 1)) :
    ∀ I : Finset (Fin 4), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, y i ≠ 0 := by
  intro I hI hIu
  have hall : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∑ i ∈ I, y i = ∑ i, if i ∈ I then y i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [key, Fin.sum_univ_four, h0, h1, h2, h3]
  split_ifs <;>
    first
      | omega
      | (obtain ⟨i, hi⟩ := hI
         rcases hall i with rfl | rfl | rfl | rfl <;> contradiction)
      | (exact absurd (Finset.eq_univ_of_forall fun i => by
            rcases hall i with rfl | rfl | rfl | rfl <;> assumption) hIu)

end EvertseRun

open EvertseDB EvertseRun in
/-- **Run growth for every orbit, with no hypothesis** (Evertse's S-unit bound over `ℚ`). -/
theorem run_growth_evertse (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ k a l k' a' : ℕ, 1 ≤ k → 1 ≤ l → 0 < a →
      3 ^ k * a + 2 ^ l = 2 ^ (l + k') * a' + 1 →
      C * (2 : ℝ) ^ (l + k') ≤ (a : ℝ) * ((3 : ℝ) ^ k * a) ^ eps := by
  classical
  obtain ⟨δ, hδ0, hδ1, hδe⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ eps :=
    ⟨min eps 1, lt_min heps one_pos, min_le_right _ _, min_le_left _ _⟩
  have hd0 : (0 : ℝ) ≤ 1 - δ := by linarith
  have hd1 : (1 : ℝ) - δ < 1 := by linarith
  have hfin := Rat.finite_setOf_sum_eq_zero_of_gcd_eq_one (Fin 4) S23 (c := 1) hd0 hd1
  set B := hfin.toFinset.sup (fun x : Fin 4 → ℤ => (x 3).natAbs) with hBdef
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  refine ⟨1 / (2 * ((B : ℝ) + 1)), by positivity, ?_⟩
  intro k a l k' a' hk hl ha heq
  -- integer facts
  have heqZ : (3 : ℤ) ^ k * a + 2 ^ l = 2 ^ (l + k') * a' + 1 := by exact_mod_cast heq
  have h3k : (3 : ℤ) ≤ 3 ^ k := by
    calc (3 : ℤ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
  have hX3 : (3 : ℤ) ≤ 3 ^ k * a := by
    calc (3 : ℤ) ≤ 3 ^ k := h3k
      _ = 3 ^ k * 1 := (mul_one _).symm
      _ ≤ 3 ^ k * a := mul_le_mul_of_nonneg_left ha1 (by positivity)
  have h2l : (2 : ℤ) ≤ 2 ^ l := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
  have hPX : (2 : ℤ) ^ l ≤ 3 ^ k * a - 1 := by
    have hfac : (3 : ℤ) ^ k * a - 1 = 2 ^ l * (2 ^ k' * a' - 1) := by
      rw [pow_add] at heqZ
      linear_combination heqZ
    have hdvd : (2 : ℤ) ^ l ∣ 3 ^ k * a - 1 := ⟨_, hfac⟩
    exact Int.le_of_dvd (by linarith) hdvd
  have hZpos : (0 : ℤ) < 2 ^ (l + k') * a' := by linarith
  have ha'1 : (1 : ℤ) ≤ (a' : ℤ) := by
    by_contra hc
    have h0 : (a' : ℤ) = 0 := by omega
    rw [h0, mul_zero] at hZpos
    exact lt_irrefl _ hZpos
  -- the Evertse tuple
  obtain ⟨y, hy0, hy1, hy2, hy3⟩ : ∃ y : Fin 4 → ℤ, y 0 = 3 ^ k * a ∧ y 1 = 2 ^ l ∧ y 2 = -1 ∧
      y 3 = -(2 ^ (l + k') * a') :=
    ⟨![3 ^ k * a, 2 ^ l, -1, -(2 ^ (l + k') * a')], rfl, rfl, rfl, rfl⟩
  have hsum : ∑ i, y i = 0 := by
    rw [Fin.sum_univ_four, hy0, hy1, hy2, hy3]
    linarith
  have hy3' : y 3 = -(3 ^ k * a + 2 ^ l - 1) := by rw [hy3]; linarith
  have hsub := sub4 (3 ^ k * a) (2 ^ l) hX3 h2l y hy0 hy1 hy2 hy3'
  have hgcd : Finset.univ.gcd y = 1 := by
    have hd : Finset.univ.gcd y ∣ 1 := by
      have h := Finset.gcd_dvd (s := Finset.univ) (f := y) (Finset.mem_univ 2)
      rw [hy2] at h
      exact dvd_neg.mp h
    rw [← Finset.normalize_gcd]
    exact normalize_eq_one.mpr (isUnit_of_dvd_one hd)
  have hYle : |y 3| ≤ ⨆ i, |y i| :=
    le_ciSup (f := fun i : Fin 4 => |y i|) (Finite.bddAbove_range _) 3
  have habs3 : |y 3| = 2 ^ (l + k') * a' := by
    rw [hy3, abs_neg, abs_of_nonneg (by positivity)]
  -- real facts
  have hRa : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hXr : (3 : ℝ) ≤ (3 : ℝ) ^ k * a := by exact_mod_cast hX3
  have hRHS1 : (1 : ℝ) ≤ (a : ℝ) * ((3 : ℝ) ^ k * a) ^ eps := by
    have h1 : (1 : ℝ) ≤ ((3 : ℝ) ^ k * a) ^ eps := Real.one_le_rpow (by linarith) heps.le
    nlinarith
  have hpm : (0 : ℝ) < (2 : ℝ) ^ (l + k') := by positivity
  have hC : 1 / (2 * ((B : ℝ) + 1)) * (2 : ℝ) ^ (l + k') = (2 : ℝ) ^ (l + k') / (2 * ((B : ℝ) + 1)) := by
    rw [div_mul_eq_mul_div, one_mul]
  rw [hC]
  by_cases hmem : y ∈ hfin.toFinset
  · -- exceptional tuple: `2^(l+k') ≤ |y 3| ≤ B`
    have hB : (y 3).natAbs ≤ B := Finset.le_sup (f := fun x : Fin 4 → ℤ => (x 3).natAbs) hmem
    have habsB : |y 3| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hB
    have h2B : (2 : ℤ) ^ (l + k') ≤ (B : ℤ) := by
      calc (2 : ℤ) ^ (l + k') = 2 ^ (l + k') * 1 := (mul_one _).symm
        _ ≤ 2 ^ (l + k') * a' := mul_le_mul_of_nonneg_left ha'1 (by positivity)
        _ = |y 3| := habs3.symm
        _ ≤ B := habsB
    have h2Br : (2 : ℝ) ^ (l + k') ≤ (B : ℝ) := by exact_mod_cast h2B
    have hle1 : (2 : ℝ) ^ (l + k') / (2 * ((B : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  · -- generic tuple: Evertse's inequality
    have hnot : ¬ (∏ i, ((|y i| : ℝ) * ∏ p ∈ S23, (padicNorm (p : ℕ) (y i) : ℝ)) ≤
        1 * ((⨆ i, |y i| : ℤ) : ℝ) ^ ((1 : ℝ) - δ)) := by
      intro hle
      apply hmem
      refine hfin.mem_toFinset.mpr ?_
      show _ ∧ _ ∧ _ ∧ _
      exact ⟨hsum, hsub, hgcd, hle⟩
    rw [Fin.prod_univ_four, term_eq, term_eq, term_eq, term_eq, hy0, hy1, hy2, hy3, one_mul] at hnot
    have hlt := not_le.mp hnot
    -- the four local bounds
    have hN0 : sixNorm ((3 : ℤ) ^ k * a) ≤ (a : ℝ) := by
      have h := sixNorm_three_pow_mul_le k (a : ℤ)
      rwa [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at h
    have hN1 : sixNorm ((2 : ℤ) ^ l) ≤ 1 := by
      refine (sixNorm_le_of_two_dvd l _ (dvd_refl _)).trans (le_of_eq ?_)
      first
        | (push_cast; rw [abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity)])
        | simp
    have hN2 : sixNorm (-1) ≤ 1 := by
      refine (sixNorm_le_abs _).trans (le_of_eq ?_)
      norm_num
    have hN3 : sixNorm (-(2 ^ (l + k') * (a' : ℤ))) ≤ (a' : ℝ) := by
      refine (sixNorm_le_of_two_dvd (l + k') _ (Dvd.dvd.neg_right (dvd_mul_right _ _))).trans
        (le_of_eq ?_)
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity), mul_comm ((2 : ℝ) ^ (l + k')) (a' : ℝ),
        mul_inv_cancel_right₀ (by positivity)]
    have hP : sixNorm ((3 : ℤ) ^ k * a) * sixNorm ((2 : ℤ) ^ l) * sixNorm (-1) *
        sixNorm (-(2 ^ (l + k') * (a' : ℤ))) ≤ (a : ℝ) * 1 * 1 * (a' : ℝ) :=
      mul_le_mul (mul_le_mul (mul_le_mul hN0 hN1 (sixNorm_nonneg _) (by positivity)) hN2
        (sixNorm_nonneg _) (by positivity)) hN3 (sixNorm_nonneg _) (by positivity)
    -- the height
    set Zr : ℝ := (2 : ℝ) ^ (l + k') * a' with hZr
    have hZ1 : (1 : ℝ) ≤ Zr := by
      have h : (1 : ℤ) ≤ 2 ^ (l + k') * a' := by linarith
      have h' : ((1 : ℤ) : ℝ) ≤ (((2 : ℤ) ^ (l + k') * a' : ℤ) : ℝ) := Int.cast_le.mpr h
      push_cast at h'
      exact h'
    have hZ0 : (0 : ℝ) < Zr := by linarith
    have hQY : Zr ≤ ((⨆ i, |y i| : ℤ) : ℝ) := by
      rw [habs3] at hYle
      have h' : (((2 : ℤ) ^ (l + k') * a' : ℤ) : ℝ) ≤ ((⨆ i, |y i| : ℤ) : ℝ) := Int.cast_le.mpr hYle
      push_cast at h'
      exact h'
    have hpow : Zr ^ ((1 : ℝ) - δ) ≤ ((⨆ i, |y i| : ℤ) : ℝ) ^ ((1 : ℝ) - δ) :=
      Real.rpow_le_rpow hZ0.le hQY hd0
    have hmain : Zr ^ ((1 : ℝ) - δ) < (a : ℝ) * (a' : ℝ) := by
      have := lt_of_le_of_lt hpow (lt_of_lt_of_le hlt hP)
      linarith
    have hsplit : Zr = Zr ^ ((1 : ℝ) - δ) * Zr ^ δ := by
      rw [← Real.rpow_add hZ0, sub_add_cancel, Real.rpow_one]
    have hq0 : (0 : ℝ) < Zr ^ ((1 : ℝ) - δ) := Real.rpow_pos_of_pos hZ0 _
    have hkey : (2 : ℝ) ^ (l + k') * Zr ^ ((1 : ℝ) - δ) <
        ((a : ℝ) * Zr ^ δ) * Zr ^ ((1 : ℝ) - δ) := by
      calc (2 : ℝ) ^ (l + k') * Zr ^ ((1 : ℝ) - δ) < (2 : ℝ) ^ (l + k') * ((a : ℝ) * (a' : ℝ)) :=
            mul_lt_mul_of_pos_left hmain hpm
        _ = (a : ℝ) * Zr := by rw [hZr]; ring
        _ = (a : ℝ) * (Zr ^ ((1 : ℝ) - δ) * Zr ^ δ) := by rw [← hsplit]
        _ = ((a : ℝ) * Zr ^ δ) * Zr ^ ((1 : ℝ) - δ) := by ring
    have h2m : (2 : ℝ) ^ (l + k') < (a : ℝ) * Zr ^ δ := lt_of_mul_lt_mul_right hkey hq0.le
    -- `Z ≤ 2 · 3^k a`
    have hPXr : (2 : ℝ) ^ l ≤ (3 : ℝ) ^ k * a - 1 := by
      have h' : (((2 : ℤ) ^ l : ℤ) : ℝ) ≤ (((3 : ℤ) ^ k * a - 1 : ℤ) : ℝ) := Int.cast_le.mpr hPX
      push_cast at h'
      exact h'
    have heqR : (3 : ℝ) ^ k * a + 2 ^ l = 2 ^ (l + k') * a' + 1 := by exact_mod_cast heq
    have hZX : Zr ≤ 2 * ((3 : ℝ) ^ k * a) := by rw [hZr]; linarith
    have hX0 : (0 : ℝ) ≤ (3 : ℝ) ^ k * a := by linarith
    have hZd : Zr ^ δ ≤ 2 * ((3 : ℝ) ^ k * a) ^ eps := by
      calc Zr ^ δ ≤ (2 * ((3 : ℝ) ^ k * a)) ^ δ := Real.rpow_le_rpow hZ0.le hZX hδ0.le
        _ = (2 : ℝ) ^ δ * ((3 : ℝ) ^ k * a) ^ δ := Real.mul_rpow (by norm_num) hX0
        _ ≤ 2 * ((3 : ℝ) ^ k * a) ^ eps := by
          refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hX0 _) (by norm_num)
          · calc (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
              _ = 2 := Real.rpow_one 2
          · exact Real.rpow_le_rpow_of_exponent_le (by linarith) hδe
    have hfin2 : (2 : ℝ) ^ (l + k') ≤ 2 * ((a : ℝ) * ((3 : ℝ) ^ k * a) ^ eps) := by
      have := mul_le_mul_of_nonneg_left hZd (by linarith : (0 : ℝ) ≤ (a : ℝ))
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hB0 (le_trans zero_le_one hRHS1)]
