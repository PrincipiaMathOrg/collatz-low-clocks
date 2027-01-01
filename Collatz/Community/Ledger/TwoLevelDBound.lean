import Mathlib
import Collatz.Community.Ledger.TwoLevelCycleRank
import Collatz.Community.Ledger.TwoLevelZMax

/-!
Overall Goal: Prove the missing hypothesis `|D (Y K u x h) r| < 3 ^ L` for
`TwoLevelCycleRank.cycle_convexity` from the cycle data alone, bounding every rank
difference strictly by `4 * Z = 4 * K / (3 * Λ)` (and also recording the pure `ℕ`/`ℤ`
bound `|D| < 4 * Xmax` and integer product identity `2^S * ∏ x_i = ∏ (3x_i + 1)`).
We reuse `TwoLevelCycleRank` for the rank coordinates and `TwoLevelZMax.max_bound`
for the maximum bound.

Drafted by Gemini for @jtsonis; compile fixes by Claude.
Connection to Collatz: supporting lemma for the two-level link toward noNontrivialCycle; it does not discharge that step.
Paper: @alfredrossi part 29 (n-87a4d9ef0f), checked by @mali (n-6e854c492b).
-/

namespace CollatzConjecture.TwoLevelDBound

open Finset TwoLevelConvex TwoLevelCycleRank

/-- The sum of the shortcut-step exponents over one period equals `S`. -/
theorem cycle_sum_e {K S : ℕ} (hK : 0 < K) {e h : ℕ → ℕ}
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    ∑ i ∈ range K, e i = S := by
  have heZ : ∀ i, (e i : ℤ) =
      ((((i + 1) * S / K : ℕ) : ℤ) - ((i * S / K : ℕ) : ℤ)) -
      ((h (i + 1) : ℤ) - (h i : ℤ)) := by
    intro i
    have hle : i * S / K ≤ (i + 1) * S / K :=
      Nat.div_le_div_right (by nlinarith)
    have hi : ((e i : ℤ) + (h (i + 1) : ℤ)) =
        ((((i + 1) * S / K : ℕ) : ℤ) - ((i * S / K : ℕ) : ℤ)) + (h i : ℤ) := by
      have hcast : ((e i + h (i + 1) : ℕ) : ℤ) =
          ((((i + 1) * S / K - i * S / K) + h i : ℕ) : ℤ) := by
        exact_mod_cast he i
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hle] at hcast
      exact hcast
    linarith
  have hsumZ : ∑ i ∈ range K, (e i : ℤ) = (S : ℤ) := by
    calc ∑ i ∈ range K, (e i : ℤ)
        = ∑ i ∈ range K,
            (((((i + 1) * S / K : ℕ) : ℤ) - ((i * S / K : ℕ) : ℤ)) -
              ((h (i + 1) : ℤ) - (h i : ℤ))) :=
          Finset.sum_congr rfl (fun i _ => heZ i)
      _ = (∑ i ∈ range K, ((((i + 1) * S / K : ℕ) : ℤ) - ((i * S / K : ℕ) : ℤ))) -
          (∑ i ∈ range K, ((h (i + 1) : ℤ) - (h i : ℤ))) :=
          Finset.sum_sub_distrib _ _
      _ = (((K * S / K : ℕ) : ℤ) - ((0 * S / K : ℕ) : ℤ)) -
          ((h K : ℤ) - (h 0 : ℤ)) := by
          rw [Finset.sum_range_sub (fun i => ((i * S / K : ℕ) : ℤ)) K,
              Finset.sum_range_sub (fun i => (h i : ℤ)) K]
      _ = (S : ℤ) := by
          have hKS : K * S / K = S := by
            rw [mul_comm]
            exact Nat.mul_div_cancel S hK
          have hK0 : h K = h 0 := by simpa using hhp 0
          rw [hKS, hK0]
          simp
  exact_mod_cast hsumZ

/-- Pure `ℕ` cycle product identity (no `Real.log`): `2^S * ∏ x_i = ∏ (3*x_i + 1)`. -/
theorem cycle_prod_eq {K S : ℕ} (hK : 0 < K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    2 ^ S * ∏ i ∈ range K, x i = ∏ i ∈ range K, (3 * x i + 1) := by
  have hprod : ∏ i ∈ range K, (2 ^ (e i) * x (i + 1)) = ∏ i ∈ range K, (3 * x i + 1) :=
    Finset.prod_congr rfl (fun i _ => hstep i)
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, cycle_sum_e hK hhp he] at hprod
  have hshift : ∏ i ∈ range K, x (i + 1) = ∏ i ∈ range K, x i := by
    have hL : ∏ i ∈ range (K + 1), x i = (∏ i ∈ range K, x i) * x K :=
      Finset.prod_range_succ x K
    have hR : ∏ i ∈ range (K + 1), x i = (∏ i ∈ range K, x (i + 1)) * x 0 :=
      Finset.prod_range_succ' x K
    have hxK : x K = x 0 := by simpa using hx 0
    have hx0 : x 0 ≠ 0 := by have := hodd 0; omega
    exact mul_right_cancel₀ hx0 (by rw [← hR, hL, hxK])
  rw [hshift] at hprod
  exact hprod

/-- Positivity of `Λ = S * log 2 - K * log 3` from the integer cycle product identity. -/
theorem cycle_lam_pos {K S : ℕ} (hK : 0 < K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
  have hlt_prod : ∀ n, 0 < n → ∏ i ∈ range n, (3 * x i) < ∏ i ∈ range n, (3 * x i + 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      cases n with
      | zero => simp
      | succ m =>
        have ih' := ih (Nat.succ_pos m)
        have hpos_r : 0 < 3 * x (m + 1) := by have := hodd (m + 1); omega
        have hlt_r : 3 * x (m + 1) < 3 * x (m + 1) + 1 := by omega
        exact Nat.mul_lt_mul_of_lt_of_lt ih' hlt_r
  have h3pow : ∏ i ∈ range K, (3 * x i) = 3 ^ K * ∏ i ∈ range K, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hmul_lt : 3 ^ K * ∏ i ∈ range K, x i < 2 ^ S * ∏ i ∈ range K, x i := by
    rw [← h3pow, cycle_prod_eq hK hx hodd hstep hhp he]
    exact hlt_prod K hK
  have hpow_nat : 3 ^ K < 2 ^ S := Nat.lt_of_mul_lt_mul_right hmul_lt
  have hpow_real : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast hpow_nat
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ K) hpow_real
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith

/-- Pure `ℕ`/`ℤ` bound from cycle data alone (no `Real.log`, no `rpow`): `|D_r| < 4 * Xmax`. -/
theorem abs_D_lt_four_mul_max {K u Xmax : ℕ} (hK : 0 < K) {x h : ℕ → ℕ}
    (hodd : ∀ i, x i % 2 = 1) (hh : ∀ i, h i ≤ 1)
    (hX : ∀ i < K, x i ≤ Xmax) :
    ∀ r < K, |D (Y K u x h) r| < 4 * (Xmax : ℤ) := by
  have hY : ∀ r < K, 1 ≤ Y K u x h r ∧ Y K u x h r ≤ 2 * (Xmax : ℤ) := by
    intro r hr
    unfold Y
    rw [Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, pow_zero, one_mul]
    have hi : idx u K r < K := Nat.mod_lt _ hK
    have hx_lo : (1 : ℤ) ≤ x (idx u K r) := by have := hodd (idx u K r); omega
    have hx_hi : (x (idx u K r) : ℤ) ≤ Xmax := by exact_mod_cast hX _ hi
    have hhi : h (idx u K r) ≤ 1 := hh _
    interval_cases h (idx u K r) <;> norm_num <;> omega
  intro r hr
  unfold D
  rcases lt_or_ge (r + 1) K with h1 | h1
  · have a := hY r hr
    have b := hY (r + 1) h1
    exact abs_lt.2 ⟨by omega, by omega⟩
  · have hr1 : r + 1 = K := by omega
    have hYK : Y K u x h (r + 1) = 2 * Y K u x h 0 := by
      rw [hr1]
      unfold Y
      rw [Nat.div_self hK, Nat.mod_self, Nat.zero_div, Nat.zero_mod, pow_one, pow_zero, one_mul]
    have a := hY r hr
    have b := hY 0 hK
    rw [hYK]
    exact abs_lt.2 ⟨by omega, by omega⟩

/-- Normalized state `z_i = 2^(-h_i - (iS mod K)/K) * x_i` from n-87a4d9ef0f §1. -/
noncomputable def z (K S : ℕ) (x h : ℕ → ℕ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(h i : ℝ) - ((i * S % K : ℕ) : ℝ) / K) * (x i : ℝ)

theorem z_per {K S : ℕ} {x h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hhp : ∀ i, h (i + K) = h i) (i : ℕ) :
    z K S x h (i + K) = z K S x h i := by
  unfold z
  have hmod : (i + K) * S % K = i * S % K := by
    rw [add_mul, Nat.add_mul_mod_self_left]
  rw [hx i, hhp i, hmod]

theorem z_mod {K S : ℕ} {x h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hhp : ∀ i, h (i + K) = h i) (i : ℕ) :
    z K S x h (i % K) = z K S x h i := by
  conv_rhs => rw [← Nat.mod_add_div i K]
  induction i / K with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, z_per hx hhp, ih]

theorem z_pos {K S : ℕ} {x h : ℕ → ℕ} (hodd : ∀ i, x i % 2 = 1) (i : ℕ) :
    0 < z K S x h i := by
  unfold z
  have hx0 : (0 : ℝ) < x i := by
    have : 0 < x i := by have := hodd i; omega
    exact_mod_cast this
  positivity

/-- One-step recurrence for `z`: `2^(S/K) * z (i + 1) = 3 * z i + w_i`. -/
theorem z_rec {K S : ℕ} (hK : 0 < K) {x e h : ℕ → ℕ}
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) (i : ℕ) :
    (2 : ℝ) ^ ((S : ℝ) / K) * z K S x h (i + 1) =
      3 * z K S x h i + (2 : ℝ) ^ (-(h i : ℝ) - ((i * S % K : ℕ) : ℝ) / K) := by
  unfold z
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hdiv_nat : (i * S % K + S) / K * K + (i * S % K + S) % K = i * S % K + S := by
    have := Nat.div_add_mod (i * S % K + S) K
    linarith
  have hdiv : (((i * S % K + S) / K : ℕ) : ℝ) * K + (((i * S % K + S) % K : ℕ) : ℝ) =
      ((i * S % K : ℕ) : ℝ) + (S : ℝ) := by
    exact_mod_cast hdiv_nat
  have hgap : (i * S % K + S) / K = (i + 1) * S / K - i * S / K :=
    (gap_eq hK S i).symm
  have hrank : (i * S % K + S) % K = (i + 1) * S % K :=
    (rank_succ K S i).symm
  rw [hgap, hrank] at hdiv
  have hle : i * S / K ≤ (i + 1) * S / K :=
    Nat.div_le_div_right (by nlinarith)
  have he_real : (e i : ℝ) + (h (i + 1) : ℝ) =
      (((i + 1) * S / K : ℕ) : ℝ) - ((i * S / K : ℕ) : ℝ) + (h i : ℝ) := by
    have hc : (e i : ℝ) + (h (i + 1) : ℝ) =
        (((i + 1) * S / K - i * S / K : ℕ) : ℝ) + (h i : ℝ) := by
      exact_mod_cast he i
    rw [Nat.cast_sub hle] at hc
    exact hc
  have hexp : (S : ℝ) / K + (-(h (i + 1) : ℝ) - (((i + 1) * S % K : ℕ) : ℝ) / K) =
      (-(h i : ℝ) - ((i * S % K : ℕ) : ℝ) / K) + (e i : ℝ) := by
    have hK2 : ((e i : ℝ) + (h (i + 1) : ℝ)) * K =
        ((((i + 1) * S / K : ℕ) : ℝ) - ((i * S / K : ℕ) : ℝ) + (h i : ℝ)) * K := by rw [he_real]
    rw [Nat.cast_sub hle] at hdiv
    field_simp [hKr]
    linarith [hdiv, hK2]
  have hs : (2 : ℝ) ^ (e i) * (x (i + 1) : ℝ) = 3 * (x i : ℝ) + 1 := by
    exact_mod_cast hstep i
  calc (2 : ℝ) ^ ((S : ℝ) / K) *
        ((2 : ℝ) ^ (-(h (i + 1) : ℝ) - (((i + 1) * S % K : ℕ) : ℝ) / K) * (x (i + 1) : ℝ))
      = (2 : ℝ) ^ ((S : ℝ) / K + (-(h (i + 1) : ℝ) - (((i + 1) * S % K : ℕ) : ℝ) / K)) *
          (x (i + 1) : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add h2pos]
    _ = (2 : ℝ) ^ ((-(h i : ℝ) - ((i * S % K : ℕ) : ℝ) / K) + (e i : ℝ)) *
          (x (i + 1) : ℝ) := by
        rw [hexp]
    _ = (2 : ℝ) ^ (-(h i : ℝ) - ((i * S % K : ℕ) : ℝ) / K) *
          ((2 : ℝ) ^ (e i) * (x (i + 1) : ℝ)) := by
        rw [Real.rpow_add h2pos, Real.rpow_natCast]
        ring
    _ = 3 * ((2 : ℝ) ^ (-(h i : ℝ) - ((i * S % K : ℕ) : ℝ) / K) * (x i : ℝ)) +
          (2 : ℝ) ^ (-(h i : ℝ) - ((i * S % K : ℕ) : ℝ) / K) := by
        rw [hs]
        ring

/-- Every normalized state satisfies `z_i ≤ Z = K / (3 * Λ)`, using `TwoLevelZMax.max_bound`. -/
theorem z_le_Z {K S : ℕ} (hK : 0 < K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    ∀ i < K, z K S x h i ≤ (K : ℝ) / (3 * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)) := by
  have hne : (range K).Nonempty := Finset.nonempty_range_iff.2 hK.ne'
  obtain ⟨i0, hi0_mem, hi0_max⟩ := Finset.exists_max_image (range K) (z K S x h) hne
  set M := z K S x h i0 with hM_def
  set j := i0 + K - 1 with hj_def
  have hj1 : j + 1 = i0 + K := by omega
  have hzj1 : z K S x h (j + 1) = M := by rw [hj1, z_per hx hhp, ← hM_def]
  have hzj_le : z K S x h j ≤ M := by
    rw [← z_mod hx hhp j]
    exact hi0_max (j % K) (Finset.mem_range.2 (Nat.mod_lt j hK))
  have hw_le : (2 : ℝ) ^ (-(h j : ℝ) - ((j * S % K : ℕ) : ℝ) / K) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have h1 : (0 : ℝ) ≤ (h j : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((j * S % K : ℕ) : ℝ) / K :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  set c := (2 : ℝ) ^ ((S : ℝ) / K) with hc_def
  have hrec_j : c * M = 3 * z K S x h j + (2 : ℝ) ^ (-(h j : ℝ) - ((j * S % K : ℕ) : ℝ) / K) := by
    rw [← hzj1]
    exact z_rec hK hstep hh he j
  have hcM : (c - 3) * M ≤ 1 := TwoLevelZMax.max_bound hrec_j hzj_le hw_le
  set Λ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 with hΛ_def
  have hΛ_pos : 0 < Λ := cycle_lam_pos hK hx hodd hstep hhp he
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hc_eq : c = 3 * Real.exp (Λ / K) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h3pos : (0 : ℝ) < 3 := by norm_num
    rw [hc_def, Real.rpow_def_of_pos h2pos,
        show (3 : ℝ) = Real.exp (Real.log 3) from (Real.exp_log h3pos).symm,
        ← Real.exp_add]
    congr 1
    rw [hΛ_def]
    field_simp [hKr.ne']
    ring
  have hexp : Λ / K + 1 ≤ Real.exp (Λ / K) := Real.add_one_le_exp (Λ / K)
  have hc_lb : 3 * Λ / K ≤ c - 3 := by
    rw [hc_eq]
    have : 3 * (Λ / K) = 3 * Λ / K := by ring
    linarith
  have hM_pos : 0 < M := z_pos hodd i0
  have hM_le : M ≤ (K : ℝ) / (3 * Λ) := by
    have h1 : (3 * Λ / K) * M ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hc_lb hM_pos.le) hcM
    rw [le_div_iff₀ (by positivity)]
    have h2 : M * (3 * Λ) = K * ((3 * Λ / K) * M) := by field_simp [hKr.ne']
    nlinarith
  intro i hi
  exact le_trans (hi0_max i (Finset.mem_range.2 hi)) hM_le

/-- Sharp paper bound in `ℝ`: `|D_r| < 4 * Z = 4 * K / (3 * Λ)` on every rank `r < K`. -/
theorem abs_D_lt_four_Z {K S u : ℕ} (hK : 0 < K) (hu : u * S % K = 1 % K)
    {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    ∀ r < K, ((|D (Y K u x h) r| : ℤ) : ℝ) <
      4 * ((K : ℝ) / (3 * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3))) := by
  set Z := (K : ℝ) / (3 * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)) with hZ_def
  have hz_bound := z_le_Z hK hx hodd hstep hh hhp he
  have hY_eq : ∀ r < K, (Y K u x h r : ℝ) =
      (2 : ℝ) ^ (1 + (r : ℝ) / K) * z K S x h (idx u K r) := by
    intro r hr
    unfold Y z
    rw [Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, pow_zero, one_mul]
    have hri : idx u K r * S % K = r := by
      rw [rank_idx hu r, Nat.mod_eq_of_lt hr]
    rw [hri]
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hexp : (1 + (r : ℝ) / K) + (-(h (idx u K r) : ℝ) - (r : ℝ) / K) =
        ((1 - h (idx u K r) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hh (idx u K r)), Nat.cast_one]
      ring
    rw [← mul_assoc, ← Real.rpow_add h2pos, hexp, Real.rpow_natCast]
    push_cast
    rfl
  have hY_bounds : ∀ r < K, 0 < (Y K u x h r : ℝ) ∧ (Y K u x h r : ℝ) < 4 * Z := by
    intro r hr
    rw [hY_eq r hr]
    have hzi_pos : 0 < z K S x h (idx u K r) := z_pos hodd _
    have hzi_le : z K S x h (idx u K r) ≤ Z := hz_bound _ (Nat.mod_lt _ hK)
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    have hrK : (r : ℝ) / K < 1 := by
      rw [div_lt_one hKr]
      exact_mod_cast hr
    have hpow_lt : (2 : ℝ) ^ (1 + (r : ℝ) / K) < 4 := by
      calc (2 : ℝ) ^ (1 + (r : ℝ) / K)
          < (2 : ℝ) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 4 := by norm_num
    exact ⟨by positivity, by nlinarith⟩
  intro r hr
  have hYr := hY_bounds r hr
  have hYr1 : 0 < (Y K u x h (r + 1) : ℝ) ∧ (Y K u x h (r + 1) : ℝ) ≤ 4 * Z := by
    rcases lt_or_ge (r + 1) K with h1 | h1
    · exact ⟨(hY_bounds (r + 1) h1).1, (hY_bounds (r + 1) h1).2.le⟩
    · have hr1 : r + 1 = K := by omega
      have hYK : (Y K u x h (r + 1) : ℝ) = 2 * (Y K u x h 0 : ℝ) := by
        have hnat : Y K u x h (r + 1) = 2 * Y K u x h 0 := by
          rw [hr1]
          unfold Y
          rw [Nat.div_self hK, Nat.mod_self, Nat.zero_div, Nat.zero_mod, pow_one, pow_zero, one_mul]
        exact_mod_cast hnat
      rw [hYK, hY_eq 0 hK]
      have hz0_pos : 0 < z K S x h (idx u K 0) := z_pos hodd _
      have hz0_le : z K S x h (idx u K 0) ≤ Z := hz_bound _ (Nat.mod_lt _ hK)
      simp only [Nat.cast_zero, zero_div, add_zero, Real.rpow_one]
      exact ⟨by linarith, by linarith⟩
  have hD_cast : ((|D (Y K u x h) r| : ℤ) : ℝ) =
      |(Y K u x h (r + 1) : ℝ) - (Y K u x h r : ℝ)| := by
    unfold D
    push_cast
    rfl
  rw [hD_cast]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Discharges the `hDL` hypothesis of `TwoLevelCycleRank.cycle_convexity` from `4 * Z ≤ 3 ^ L`. -/
theorem hDL_of_Z_le {K S u L : ℕ} (hK : 0 < K) (hu : u * S % K = 1 % K)
    {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hZ : 4 * ((K : ℝ) / (3 * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3))) ≤ (3 : ℝ) ^ L) :
    ∀ r < K, |D (Y K u x h) r| < 3 ^ L := by
  intro r hr
  have h1 := lt_of_lt_of_le (abs_D_lt_four_Z hK hu hx hodd hstep hh hhp he r hr) hZ
  exact_mod_cast h1


end CollatzConjecture.TwoLevelDBound
