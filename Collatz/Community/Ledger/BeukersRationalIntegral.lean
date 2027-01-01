import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Beukers-type rational integral for linear forms in `log 2` and `log 3`

Defines `R(x) = (x - 2)^4 (x - 3)^5 (x - 4)^3 / x^5` and its definite integrals
`I1 n = ∫_2^3 R(x)^n dx` and `I2 n = ∫_3^4 R(x)^n dx`, proving:

* `abs_R_le`: `|R x| ≤ 1 / 6000` on `[2, 4]` via exact degree-18 and degree-12 Bernstein polynomial identities (no calculus);
* `I1_pos`, `I1_le`, `I2_neg`, `neg_I2_le`: sign and `(1/6000)^n` size bounds for odd `n`;
* `rational_form`: `Nat.lcmUpto (7 * (n + 1))` clears denominators in both `I1 n` and `I2 n`
  (using `P(12y) = 12^5 Q(y)` for prime-power factors `2, 3, 4`), with `0 < C < 2^(24 * n)`.
-/

namespace CollatzConjecture.BeukersRationalIntegral

open scoped Polynomial

noncomputable def R (x : ℝ) : ℝ := (x - 2) ^ 4 * (x - 3) ^ 5 * (x - 4) ^ 3 / x ^ 5

noncomputable def I1 (n : ℕ) : ℝ := ∫ x in (2 : ℝ)..3, R x ^ n

noncomputable def I2 (n : ℕ) : ℝ := ∫ x in (3 : ℝ)..4, R x ^ n

private lemma R_nonneg_of_mem {x : ℝ} (hx2 : 2 ≤ x) (hx3 : x ≤ 3) : 0 ≤ R x := by
  have h1 : 0 ≤ x - 2 := by linarith
  have h2 : 0 ≤ 3 - x := by linarith
  have h3 : 0 ≤ 4 - x := by linarith
  have h4 : 0 < x := by linarith
  have hR : R x = (x - 2) ^ 4 * (3 - x) ^ 5 * (4 - x) ^ 3 / x ^ 5 := by
    unfold R
    ring
  rw [hR]
  positivity

private lemma R_nonpos_of_mem {x : ℝ} (hx3 : 3 ≤ x) (hx4 : x ≤ 4) : R x ≤ 0 := by
  have h1 : 0 ≤ x - 2 := by linarith
  have h2 : 0 ≤ x - 3 := by linarith
  have h3 : 0 ≤ 4 - x := by linarith
  have h4 : 0 < x := by linarith
  have hR : -R x = (x - 2) ^ 4 * (x - 3) ^ 5 * (4 - x) ^ 3 / x ^ 5 := by
    unfold R
    ring
  have hnonneg : 0 ≤ -R x := by
    rw [hR]
    positivity
  linarith

theorem abs_R_le {x : ℝ} (hx2 : 2 ≤ x) (hx4 : x ≤ 4) : |R x| ≤ 1 / 6000 := by
  have hxpos : 0 < x := by linarith
  have hx5 : 0 < x ^ 5 := by positivity
  rcases le_total x 3 with hx3 | hx3
  · rw [abs_of_nonneg (R_nonneg_of_mem hx2 hx3)]
    unfold R
    rw [div_le_div_iff₀ hx5 (by norm_num : (0 : ℝ) < 6000)]
    set t : ℝ := x - 2
    set u : ℝ := 3 - x
    have ht : 0 ≤ t := by linarith
    have hu : 0 ≤ u := by linarith
    have hpoly :
        1 * x ^ 5 - (x - 2) ^ 4 * (x - 3) ^ 5 * (x - 4) ^ 3 * 6000 =
          32 * u ^ 18 + 656 * t * u ^ 17 + 6336 * t ^ 2 * u ^ 16 +
            38312 * t ^ 3 * u ^ 15 + 114530 * t ^ 4 * u ^ 14 +
            153717 * t ^ 5 * u ^ 13 + 65811 * t ^ 6 * u ^ 12 +
            154206 * t ^ 7 * u ^ 11 + 991152 * t ^ 8 * u ^ 10 +
            2458775 * t ^ 9 * u ^ 9 + 3523373 * t ^ 10 * u ^ 8 +
            3404844 * t ^ 11 * u ^ 7 + 2384714 * t ^ 12 * u ^ 6 +
            1254083 * t ^ 13 * u ^ 5 + 499245 * t ^ 14 * u ^ 4 +
            147438 * t ^ 15 * u ^ 3 + 30564 * t ^ 16 * u ^ 2 +
            3969 * t ^ 17 * u + 243 * t ^ 18 := by
      dsimp only [t, u]
      ring
    have hnonneg : 0 ≤ 1 * x ^ 5 - (x - 2) ^ 4 * (x - 3) ^ 5 * (x - 4) ^ 3 * 6000 := by
      rw [hpoly]
      positivity
    linarith
  · rw [abs_of_nonpos (R_nonpos_of_mem hx3 hx4)]
    have hneg : -R x = (x - 2) ^ 4 * (x - 3) ^ 5 * (4 - x) ^ 3 / x ^ 5 := by
      unfold R
      ring
    rw [hneg, div_le_div_iff₀ hx5 (by norm_num : (0 : ℝ) < 6000)]
    set t : ℝ := x - 3
    set u : ℝ := 4 - x
    have ht : 0 ≤ t := by linarith
    have hu : 0 ≤ u := by linarith
    have hpoly :
        1 * x ^ 5 - (x - 2) ^ 4 * (x - 3) ^ 5 * (4 - x) ^ 3 * 6000 =
          243 * u ^ 12 + 3321 * t * u ^ 11 + 20763 * t ^ 2 * u ^ 10 +
            78525 * t ^ 3 * u ^ 9 + 200085 * t ^ 4 * u ^ 8 +
            355867 * t ^ 5 * u ^ 7 + 428329 * t ^ 6 * u ^ 6 +
            315807 * t ^ 7 * u ^ 5 + 131060 * t ^ 8 * u ^ 4 +
            65120 * t ^ 9 * u ^ 3 + 54144 * t ^ 10 * u ^ 2 +
            11008 * t ^ 11 * u + 1024 * t ^ 12 := by
      dsimp only [t, u]
      ring
    have hnonneg : 0 ≤ 1 * x ^ 5 - (x - 2) ^ 4 * (x - 3) ^ 5 * (4 - x) ^ 3 * 6000 := by
      rw [hpoly]
      positivity
    linarith

private lemma continuousOn_R {a b : ℝ} (ha : 0 < a) :
    ContinuousOn R (Set.Icc a b) := by
  unfold R
  refine ContinuousOn.div ?_ (continuousOn_id.pow 5) ?_
  · exact (((continuousOn_id.sub continuousOn_const).pow 4).mul
      ((continuousOn_id.sub continuousOn_const).pow 5)).mul
      ((continuousOn_id.sub continuousOn_const).pow 3)
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    exact pow_ne_zero 5 hxpos.ne'

theorem I1_pos {n : ℕ} (hn : Odd n) : 0 < I1 n := by
  have _ := hn
  unfold I1
  refine intervalIntegral.integral_pos (by norm_num : (2 : ℝ) < 3) ?_ ?_ ?_
  · exact (continuousOn_R (by norm_num : (0 : ℝ) < 2)).pow n
  · intro x hx
    exact pow_nonneg (R_nonneg_of_mem (le_of_lt hx.1) hx.2) n
  · refine ⟨(5 / 2 : ℝ), by constructor <;> norm_num, ?_⟩
    have hR : 0 < R (5 / 2) := by
      unfold R
      norm_num
    exact pow_pos hR n

theorem I1_le {n : ℕ} (hn : Odd n) : I1 n ≤ (1 / 6000 : ℝ) ^ n := by
  have _ := hn
  unfold I1
  have hcont : ContinuousOn (fun x : ℝ => R x ^ n) (Set.Icc 2 3) :=
    (continuousOn_R (by norm_num : (0 : ℝ) < 2)).pow n
  have hint : IntervalIntegrable (fun x : ℝ => R x ^ n) MeasureTheory.volume 2 3 :=
    hcont.intervalIntegrable_of_Icc (by norm_num)
  have hle :
      (∫ x in (2 : ℝ)..3, R x ^ n) ≤ ∫ _ in (2 : ℝ)..3, (1 / 6000 : ℝ) ^ n := by
    refine intervalIntegral.integral_mono_on (by norm_num : (2 : ℝ) ≤ 3) hint
      intervalIntegrable_const ?_
    intro x hx
    have hnn : 0 ≤ R x := R_nonneg_of_mem hx.1 hx.2
    have habs : R x ≤ 1 / 6000 := by
      have h := abs_R_le hx.1 (le_trans hx.2 (by norm_num))
      rwa [abs_of_nonneg hnn] at h
    exact pow_le_pow_left₀ hnn habs n
  have hconst : (∫ _ in (2 : ℝ)..3, (1 / 6000 : ℝ) ^ n) = (1 / 6000 : ℝ) ^ n := by
    rw [intervalIntegral.integral_const]
    norm_num
  exact hle.trans_eq hconst

theorem I2_neg {n : ℕ} (hn : Odd n) : I2 n < 0 := by
  have hneg : -I2 n = ∫ x in (3 : ℝ)..4, (-R x) ^ n := by
    unfold I2
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hn.neg_pow]
  have hpos : 0 < ∫ x in (3 : ℝ)..4, (-R x) ^ n := by
    refine intervalIntegral.integral_pos (by norm_num : (3 : ℝ) < 4) ?_ ?_ ?_
    · exact ((continuousOn_R (by norm_num : (0 : ℝ) < 3)).neg).pow n
    · intro x hx
      have hnp : R x ≤ 0 := R_nonpos_of_mem (le_of_lt hx.1) hx.2
      exact pow_nonneg (by linarith) n
    · refine ⟨(7 / 2 : ℝ), by constructor <;> norm_num, ?_⟩
      have hR : 0 < -R (7 / 2) := by
        unfold R
        norm_num
      exact pow_pos hR n
  linarith

theorem neg_I2_le {n : ℕ} (hn : Odd n) : -I2 n ≤ (1 / 6000 : ℝ) ^ n := by
  have hneg : -I2 n = ∫ x in (3 : ℝ)..4, (-R x) ^ n := by
    unfold I2
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hn.neg_pow]
  rw [hneg]
  have hcont : ContinuousOn (fun x : ℝ => (-R x) ^ n) (Set.Icc 3 4) :=
    ((continuousOn_R (by norm_num : (0 : ℝ) < 3)).neg).pow n
  have hint : IntervalIntegrable (fun x : ℝ => (-R x) ^ n) MeasureTheory.volume 3 4 :=
    hcont.intervalIntegrable_of_Icc (by norm_num)
  have hle :
      (∫ x in (3 : ℝ)..4, (-R x) ^ n) ≤ ∫ _ in (3 : ℝ)..4, (1 / 6000 : ℝ) ^ n := by
    refine intervalIntegral.integral_mono_on (by norm_num : (3 : ℝ) ≤ 4) hint
      intervalIntegrable_const ?_
    intro x hx
    have hnp : R x ≤ 0 := R_nonpos_of_mem hx.1 hx.2
    have hnn : 0 ≤ -R x := by linarith
    have habs : -R x ≤ 1 / 6000 := by
      have h := abs_R_le (le_trans (by norm_num) hx.1) hx.2
      rwa [abs_of_nonpos hnp] at h
    exact pow_le_pow_left₀ hnn habs n
  have hconst : (∫ _ in (3 : ℝ)..4, (1 / 6000 : ℝ) ^ n) = (1 / 6000 : ℝ) ^ n := by
    rw [intervalIntegral.integral_const]
    norm_num
  exact hle.trans_eq hconst

private noncomputable def P : ℤ[X] :=
  (Polynomial.X - 2) ^ 4 * (Polynomial.X - 3) ^ 5 * (Polynomial.X - 4) ^ 3

private noncomputable def P_pos : ℕ[X] :=
  (Polynomial.X + 2) ^ 4 * (Polynomial.X + 3) ^ 5 * (Polynomial.X + 4) ^ 3

private noncomputable def Q : ℤ[X] :=
  (6 * Polynomial.X - 1) ^ 4 * (4 * Polynomial.X - 1) ^ 5 * (3 * Polynomial.X - 1) ^ 3

private lemma natDegree_P_le : P.natDegree ≤ 12 := by
  have h2 : (Polynomial.X - (2 : ℤ[X])).natDegree ≤ 1 := by
    simpa [Polynomial.C_ofNat] using (Polynomial.natDegree_X_sub_C (2 : ℤ)).le
  have h3 : (Polynomial.X - (3 : ℤ[X])).natDegree ≤ 1 := by
    simpa [Polynomial.C_ofNat] using (Polynomial.natDegree_X_sub_C (3 : ℤ)).le
  have h4 : (Polynomial.X - (4 : ℤ[X])).natDegree ≤ 1 := by
    simpa [Polynomial.C_ofNat] using (Polynomial.natDegree_X_sub_C (4 : ℤ)).le
  have h24 : ((Polynomial.X - (2 : ℤ[X])) ^ 4).natDegree ≤ 4 :=
    (Polynomial.natDegree_pow_le).trans (by omega)
  have h35 : ((Polynomial.X - (3 : ℤ[X])) ^ 5).natDegree ≤ 5 :=
    (Polynomial.natDegree_pow_le).trans (by omega)
  have h43 : ((Polynomial.X - (4 : ℤ[X])) ^ 3).natDegree ≤ 3 :=
    (Polynomial.natDegree_pow_le).trans (by omega)
  unfold P
  exact (Polynomial.natDegree_mul_le).trans
    (add_le_add ((Polynomial.natDegree_mul_le).trans (add_le_add h24 h35)) h43)

private lemma natDegree_P_pow_le (n : ℕ) : (P ^ n).natDegree ≤ 12 * n := by
  calc
    (P ^ n).natDegree ≤ n * P.natDegree := Polynomial.natDegree_pow_le
    _ ≤ n * 12 := Nat.mul_le_mul_left n natDegree_P_le
    _ = 12 * n := by ring

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (p : R[X]) (a : R) (i : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff i = a ^ i * p.coeff i := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum, Polynomial.sum_def]
  have hterm :
      ∀ k ∈ p.support,
        (Polynomial.C (p.coeff k) * (Polynomial.C a * Polynomial.X) ^ k).coeff i =
          if k = i then a ^ i * p.coeff i else 0 := by
    intro k _
    rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases h : k = i
    · subst h
      simp [mul_comm]
    · have h' : i ≠ k := Ne.symm h
      simp [h, h']
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, mul_zero]

private lemma P_comp_neg_X :
    P.comp (-Polynomial.X) = P_pos.map (Nat.castRingHom ℤ) := by
  unfold P P_pos
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.ofNat_comp, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat]
  ring

private lemma coeff_P_pow_eq (n i : ℕ) :
    (-1 : ℤ) ^ i * (P ^ n).coeff i = ((P_pos ^ n).coeff i : ℤ) := by
  have h1 : (P ^ n).comp (-Polynomial.X) = (P_pos ^ n).map (Nat.castRingHom ℤ) := by
    rw [Polynomial.pow_comp, P_comp_neg_X, Polynomial.map_pow]
  have h2 : (-Polynomial.X : ℤ[X]) = Polynomial.C (-1 : ℤ) * Polynomial.X := by
    simp
  have hc := congrArg (fun p : ℤ[X] => p.coeff i) h1
  rw [h2, coeff_comp_C_mul_X, Polynomial.coeff_map] at hc
  simpa using hc

private lemma coeff_P_pow_mid {n : ℕ} (hn : Odd n) :
    (P ^ n).coeff (5 * n - 1) = ((P_pos ^ n).coeff (5 * n - 1) : ℤ) := by
  rcases hn with ⟨k, rfl⟩
  have heven : Even (5 * (2 * k + 1) - 1) := ⟨5 * k + 2, by omega⟩
  have h := coeff_P_pow_eq (2 * k + 1) (5 * (2 * k + 1) - 1)
  rw [heven.neg_one_pow, one_mul] at h
  exact h

private lemma P_comp_twelve_X :
    P.comp (12 * Polynomial.X) = (12 : ℤ[X]) ^ 5 * Q := by
  unfold P Q
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.ofNat_comp]
  ring

private lemma twelve_pow_dvd_coeff_P_pow {n i : ℕ} (hi : i ≤ 5 * n) :
    (12 : ℤ) ^ (5 * n - i) ∣ (P ^ n).coeff i := by
  have h1 : (P ^ n).comp (12 * Polynomial.X) = Polynomial.C ((12 : ℤ) ^ (5 * n)) * Q ^ n := by
    rw [Polynomial.pow_comp, P_comp_twelve_X, mul_pow, ← pow_mul, map_pow]
    simp
  have h2 : (12 * Polynomial.X : ℤ[X]) = Polynomial.C (12 : ℤ) * Polynomial.X := by
    simp
  have hc := congrArg (fun p : ℤ[X] => p.coeff i) h1
  rw [h2, coeff_comp_C_mul_X, Polynomial.coeff_C_mul] at hc
  have hsplit : (12 : ℤ) ^ (5 * n) = (12 : ℤ) ^ i * (12 : ℤ) ^ (5 * n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [hsplit, mul_assoc] at hc
  have hne : (12 : ℤ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
  have heq : (P ^ n).coeff i = (12 : ℤ) ^ (5 * n - i) * (Q ^ n).coeff i :=
    mul_left_cancel₀ hne hc
  exact ⟨(Q ^ n).coeff i, heq⟩

private lemma coeff_pos_mul {f g : ℕ[X]} {d1 d2 : ℕ}
    (hf : ∀ i ≤ d1, 0 < f.coeff i) (hg : ∀ j ≤ d2, 0 < g.coeff j) :
    ∀ k ≤ d1 + d2, 0 < (f * g).coeff k := by
  intro k hk
  rw [Polynomial.coeff_mul]
  let i : ℕ := min k d1
  let j : ℕ := k - i
  have hi_le : i ≤ d1 := min_le_right k d1
  have hj_le : j ≤ d2 := by omega
  have hmem : (i, j) ∈ Finset.antidiagonal k := by
    rw [Finset.mem_antidiagonal]
    omega
  have hpos : 0 < f.coeff i * g.coeff j := Nat.mul_pos (hf i hi_le) (hg j hj_le)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun x : ℕ × ℕ => f.coeff x.1 * g.coeff x.2)
      (fun _ _ => Nat.zero_le _) hmem)

private lemma coeff_pos_pow {f : ℕ[X]} {d : ℕ} (hf : ∀ i ≤ d, 0 < f.coeff i) :
    ∀ m k, k ≤ m * d → 0 < (f ^ m).coeff k := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ m ih =>
    intro k hk
    rw [pow_succ]
    have hk' : k ≤ m * d + d := by
      have : (m + 1) * d = m * d + d := by ring
      omega
    exact coeff_pos_mul ih hf k hk'

private lemma coeff_pos_X_add_nat {c : ℕ} (hc : 0 < c) :
    ∀ i ≤ 1, 0 < (Polynomial.X + Polynomial.C c).coeff i := by
  intro i hi
  interval_cases i
  · simp [hc]
  · simp

private lemma coeff_pos_P_pos : ∀ i ≤ 12, 0 < P_pos.coeff i := by
  have h2 : ∀ i ≤ 4, 0 < ((Polynomial.X + (2 : ℕ[X])) ^ 4).coeff i := by
    simpa [Polynomial.C_ofNat] using coeff_pos_pow (coeff_pos_X_add_nat (by norm_num : 0 < 2)) 4
  have h3 : ∀ i ≤ 5, 0 < ((Polynomial.X + (3 : ℕ[X])) ^ 5).coeff i := by
    simpa [Polynomial.C_ofNat] using coeff_pos_pow (coeff_pos_X_add_nat (by norm_num : 0 < 3)) 5
  have h4 : ∀ i ≤ 3, 0 < ((Polynomial.X + (4 : ℕ[X])) ^ 3).coeff i := by
    simpa [Polynomial.C_ofNat] using coeff_pos_pow (coeff_pos_X_add_nat (by norm_num : 0 < 4)) 3
  unfold P_pos
  exact coeff_pos_mul (coeff_pos_mul h2 h3) h4

private lemma coeff_P_pos_pow_pos {n : ℕ} : 0 < (P_pos ^ n).coeff (5 * n - 1) := by
  exact coeff_pos_pow coeff_pos_P_pos n (5 * n - 1) (by omega)

private lemma coeff_le_eval_one (f : ℕ[X]) (k : ℕ) : f.coeff k ≤ f.eval 1 := by
  by_cases hmem : k ∈ f.support
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have h1 : f.coeff k = f.coeff k * 1 ^ k := by simp
    rw [h1]
    exact Finset.single_le_sum (f := fun n : ℕ => f.coeff n * 1 ^ n)
      (fun _ _ => Nat.zero_le _) hmem
  · rw [Polynomial.notMem_support_iff.mp hmem]
    exact Nat.zero_le _

private lemma coeff_P_pos_pow_lt {n : ℕ} (hn : Odd n) :
    (P_pos ^ n).coeff (5 * n - 1) < 2 ^ (24 * n) := by
  have hn_pos : 0 < n := by
    rcases hn with ⟨k, rfl⟩
    omega
  have hle : (P_pos ^ n).coeff (5 * n - 1) ≤ (P_pos ^ n).eval 1 :=
    coeff_le_eval_one (P_pos ^ n) (5 * n - 1)
  have heval : (P_pos ^ n).eval 1 = 10368000 ^ n := by
    rw [Polynomial.eval_pow]
    unfold P_pos
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    norm_num
  have hlt : 10368000 ^ n < (2 ^ 24) ^ n :=
    Nat.pow_lt_pow_left (by norm_num : 10368000 < 2 ^ 24) hn_pos.ne'
  rw [← pow_mul] at hlt
  omega

private lemma dvd_lcmUpto {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) : k ∣ Nat.lcmUpto N := by
  unfold Nat.lcmUpto
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)

private lemma R_pow_eq_sum {n : ℕ} {x : ℝ} (hx : x ≠ 0) :
    R x ^ n =
      ∑ i ∈ Finset.range (12 * n + 1),
        ((P ^ n).coeff i : ℝ) * x ^ ((i : ℤ) - (5 * n : ℤ)) := by
  have hP : Polynomial.aeval x (P ^ n) = ((x - 2) ^ 4 * (x - 3) ^ 5 * (x - 4) ^ 3) ^ n := by
    unfold P
    simp [map_ofNat]
  have hsum :
      Polynomial.aeval x (P ^ n) =
        ∑ i ∈ Finset.range (12 * n + 1), ((P ^ n).coeff i : ℝ) * x ^ i := by
    have hdeg : (P ^ n).natDegree < 12 * n + 1 := Nat.lt_succ_of_le (natDegree_P_pow_le n)
    simpa [Int.cast_id] using Polynomial.aeval_eq_sum_range' hdeg x
  unfold R
  rw [div_pow, ← pow_mul, ← hP, hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_assoc, ← zpow_natCast x i, ← zpow_natCast x (5 * n), ← zpow_sub₀ hx]
  push_cast
  rfl

private lemma exists_int_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = (z : ℝ)) :
    ∃ Z : ℤ, ∑ i ∈ s, f i = (Z : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rcases hf a (Finset.mem_insert_self a s) with ⟨za, hza⟩
    rcases ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) with ⟨zs, hzs⟩
    refine ⟨za + zs, ?_⟩
    rw [Finset.sum_insert ha, hza, hzs]
    push_cast
    rfl

private lemma integral_R_pow_rational {n a b : ℕ} (hn : Odd n)
    (ha : 0 < a) (hb : 0 < b) (ha12 : a ∣ 12) (hb12 : b ∣ 12) :
    ∃ z : ℤ,
      (Nat.lcmUpto (7 * (n + 1)) : ℝ) * (∫ x in (a : ℝ)..(b : ℝ), R x ^ n) =
        (Nat.lcmUpto (7 * (n + 1)) : ℝ) * (((P_pos ^ n).coeff (5 * n - 1) : ℕ) : ℝ) *
          Real.log ((b : ℝ) / (a : ℝ)) + (z : ℝ) := by
  have hn_pos : 1 ≤ n := by
    rcases hn with ⟨k, rfl⟩
    omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h0_notMem : (0 : ℝ) ∉ Set.uIcc (a : ℝ) (b : ℝ) := Set.notMem_uIcc_of_lt ha_pos hb_pos
  have hint_eq :
      (∫ x in (a : ℝ)..(b : ℝ), R x ^ n) =
        ∑ i ∈ Finset.range (12 * n + 1),
          ((P ^ n).coeff i : ℝ) *
            ∫ x in (a : ℝ)..(b : ℝ), x ^ ((i : ℤ) - (5 * n : ℤ)) := by
    have hcongr :
        (∫ x in (a : ℝ)..(b : ℝ), R x ^ n) =
          ∫ x in (a : ℝ)..(b : ℝ),
            ∑ i ∈ Finset.range (12 * n + 1),
              ((P ^ n).coeff i : ℝ) * x ^ ((i : ℤ) - (5 * n : ℤ)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      have hx0 : x ≠ 0 := ne_of_mem_of_not_mem hx h0_notMem
      exact R_pow_eq_sum hx0
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact intervalIntegral.integral_const_mul _ _
    · intro i _
      have hcont :
          ContinuousOn (fun x : ℝ => ((P ^ n).coeff i : ℝ) * x ^ ((i : ℤ) - (5 * n : ℤ)))
            (Set.uIcc (a : ℝ) (b : ℝ)) := by
        refine continuousOn_const.mul (continuousOn_id.zpow₀ _ fun x hx => ?_)
        left
        exact ne_of_mem_of_not_mem hx h0_notMem
      exact hcont.intervalIntegrable
  set L : ℕ := Nat.lcmUpto (7 * (n + 1))
  have hmem : 5 * n - 1 ∈ Finset.range (12 * n + 1) := by
    rw [Finset.mem_range]
    omega
  rw [hint_eq, Finset.mul_sum, ← Finset.add_sum_erase _ _ hmem]
  have hmid :
      (L : ℝ) *
          (((P ^ n).coeff (5 * n - 1) : ℝ) *
            ∫ x in (a : ℝ)..(b : ℝ), x ^ (((5 * n - 1 : ℕ) : ℤ) - (5 * n : ℤ))) =
        (L : ℝ) * (((P_pos ^ n).coeff (5 * n - 1) : ℕ) : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) := by
    have hexp : (((5 * n - 1 : ℕ) : ℤ) - (5 * n : ℤ)) = -1 := by omega
    rw [hexp]
    have hlog : (∫ x in (a : ℝ)..(b : ℝ), x ^ (-1 : ℤ)) = Real.log ((b : ℝ) / (a : ℝ)) := by
      simpa [zpow_neg_one] using integral_inv_of_pos ha_pos hb_pos
    rw [hlog, coeff_P_pow_mid hn]
    push_cast
    ring
  rw [hmid]
  have hrest :
      ∃ z : ℤ,
        ∑ i ∈ (Finset.range (12 * n + 1)).erase (5 * n - 1),
            (L : ℝ) *
              (((P ^ n).coeff i : ℝ) *
                ∫ x in (a : ℝ)..(b : ℝ), x ^ ((i : ℤ) - (5 * n : ℤ))) =
          (z : ℝ) := by
    refine exists_int_finset_sum _ _ fun i hi => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hi
    rcases hi with ⟨hi_ne, hi_lt⟩
    have hexp_ne : ((i : ℤ) - (5 * n : ℤ)) ≠ -1 := by omega
    have hzpow :
        (∫ x in (a : ℝ)..(b : ℝ), x ^ ((i : ℤ) - (5 * n : ℤ))) =
          ((b : ℝ) ^ (((i : ℤ) - (5 * n : ℤ)) + 1) -
              (a : ℝ) ^ (((i : ℤ) - (5 * n : ℤ)) + 1)) /
            ((((i : ℤ) - (5 * n : ℤ)) + 1 : ℤ) : ℝ) := by
      have h := integral_zpow (a := (a : ℝ)) (b := (b : ℝ))
        (Or.inr ⟨hexp_ne, h0_notMem⟩)
      simpa using h
    rw [hzpow]
    by_cases hge : 5 * n ≤ i
    · set j : ℕ := i - 5 * n
      have hj_exp : ((i : ℤ) - (5 * n : ℤ)) + 1 = ((j + 1 : ℕ) : ℤ) := by omega
      have hj_dvd : j + 1 ∣ L := dvd_lcmUpto (by omega) (by omega)
      rcases hj_dvd with ⟨q, hq⟩
      refine ⟨(q : ℤ) * (P ^ n).coeff i * ((b : ℤ) ^ (j + 1) - (a : ℤ) ^ (j + 1)), ?_⟩
      rw [hj_exp, zpow_natCast, zpow_natCast, hq]
      have hj0 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hj0]
    · have hi_lt_mid : i < 5 * n - 1 := by omega
      set h : ℕ := 5 * n - i
      set m : ℕ := h - 1
      have hm_pos : 1 ≤ m := by omega
      have hm_le : m ≤ 7 * (n + 1) := by omega
      have hm_exp : ((i : ℤ) - (5 * n : ℤ)) + 1 = -(m : ℤ) := by omega
      have hm_dvd : m ∣ L := dvd_lcmUpto hm_pos hm_le
      rcases hm_dvd with ⟨q, hq⟩
      have h12_dvd : (12 : ℤ) ^ h ∣ (P ^ n).coeff i :=
        twelve_pow_dvd_coeff_P_pow (by omega)
      have ha_dvd : (a : ℤ) ^ m ∣ (P ^ n).coeff i := by
        have h1 : (a : ℤ) ^ m ∣ (12 : ℤ) ^ m := pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr ha12) m
        have h2 : (12 : ℤ) ^ m ∣ (12 : ℤ) ^ h := pow_dvd_pow (12 : ℤ) (by omega)
        exact dvd_trans (dvd_trans h1 h2) h12_dvd
      have hb_dvd : (b : ℤ) ^ m ∣ (P ^ n).coeff i := by
        have h1 : (b : ℤ) ^ m ∣ (12 : ℤ) ^ m := pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr hb12) m
        have h2 : (12 : ℤ) ^ m ∣ (12 : ℤ) ^ h := pow_dvd_pow (12 : ℤ) (by omega)
        exact dvd_trans (dvd_trans h1 h2) h12_dvd
      rcases ha_dvd with ⟨ca, hca⟩
      rcases hb_dvd with ⟨cb, hcb⟩
      refine ⟨(q : ℤ) * (ca - cb), ?_⟩
      rw [hm_exp, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, hq]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have ha0 : (a : ℝ) ^ m ≠ 0 := pow_ne_zero m ha_pos.ne'
      have hb0 : (b : ℝ) ^ m ≠ 0 := pow_ne_zero m hb_pos.ne'
      have hcaR : ((P ^ n).coeff i : ℝ) = (a : ℝ) ^ m * (ca : ℝ) := by
        exact_mod_cast hca
      have hcbR : ((P ^ n).coeff i : ℝ) = (b : ℝ) ^ m * (cb : ℝ) := by
        exact_mod_cast hcb
      calc
        (((m * q : ℕ) : ℝ)) *
            (((P ^ n).coeff i : ℝ) * ((((b : ℝ) ^ m)⁻¹ - ((a : ℝ) ^ m)⁻¹) /
              ((-(m : ℤ) : ℤ) : ℝ)))
          = (q : ℝ) * (((P ^ n).coeff i : ℝ) * ((a : ℝ) ^ m)⁻¹ -
              ((P ^ n).coeff i : ℝ) * ((b : ℝ) ^ m)⁻¹) := by
              push_cast
              field_simp [hm0]
              ring
        _ = (q : ℝ) * (((a : ℝ) ^ m * (ca : ℝ)) * ((a : ℝ) ^ m)⁻¹ -
              ((b : ℝ) ^ m * (cb : ℝ)) * ((b : ℝ) ^ m)⁻¹) := by
              congr 1
              congr 1
              · rw [hcaR]
              · rw [hcbR]
        _ = (((q : ℤ) * (ca - cb) : ℤ) : ℝ) := by
              push_cast
              field_simp [ha0, hb0]
  rcases hrest with ⟨z, hz⟩
  exact ⟨z, by rw [hz]⟩

theorem rational_form {n : ℕ} (hn : Odd n) :
    ∃ (C : ℕ) (z1 z2 : ℤ),
      0 < C ∧ C < 2 ^ (24 * n) ∧
        (Nat.lcmUpto (7 * (n + 1)) : ℝ) * I1 n =
          (Nat.lcmUpto (7 * (n + 1)) : ℝ) * (C : ℝ) * Real.log (3 / 2) + (z1 : ℝ) ∧
        (Nat.lcmUpto (7 * (n + 1)) : ℝ) * I2 n =
          (Nat.lcmUpto (7 * (n + 1)) : ℝ) * (C : ℝ) * Real.log (4 / 3) + (z2 : ℝ) := by
  rcases integral_R_pow_rational hn (by norm_num : 0 < 2) (by norm_num : 0 < 3)
      (by norm_num : 2 ∣ 12) (by norm_num : 3 ∣ 12) with ⟨z1, hz1⟩
  rcases integral_R_pow_rational hn (by norm_num : 0 < 3) (by norm_num : 0 < 4)
      (by norm_num : 3 ∣ 12) (by norm_num : 4 ∣ 12) with ⟨z2, hz2⟩
  refine ⟨(P_pos ^ n).coeff (5 * n - 1), z1, z2, coeff_P_pos_pow_pos,
    coeff_P_pos_pow_lt hn, ?_, ?_⟩
  · unfold I1
    simpa using hz1
  · unfold I2
    simpa using hz2

end CollatzConjecture.BeukersRationalIntegral
