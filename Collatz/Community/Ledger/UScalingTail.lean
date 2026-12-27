-- UScalingTail.lean
-- Conditional u-scaling tail estimate for lean-d110ccd06e3a, formalizing
-- section 2 of n-e2bb5270d1 with every input as an explicit hypothesis:
-- if a first-merge count sequence satisfies F t <= C_A * t^A for all t and
-- a coefficient sequence satisfies 0 <= a t <= C * (1 + t) * rho^t uniformly,
-- with 0 <= rho < 1, then every finite tail sum over t in (T, N] is
-- O(T^(A+2) * rho^T) with a constant independent of T and N. In the paper
-- rho = 2^(-h) * exp(tau * log(3/2)) = 0.631..., h = 0.9499555272 and
-- tau = 0.488077; see `tail_bound_0631` below. The polynomial first-merge
-- hypothesis and the BAL input behind the coefficient bound are NOT proved
-- here; they are assumptions of the conditional theorem.
import Mathlib
import Collatz.Community.Ledger.HV06GoodCutParameters

namespace CollatzConjecture.UScalingTail

open Finset

/-- Polynomial times geometric is summable when `‖rho‖ < 1`: compare
`|u^j * rho^u| = u^j * ‖rho‖^u` with a constant multiple of a slower
geometric `s^u`, `‖rho‖ < s < 1`. The key bound `u^j * (‖rho‖/s)^u ≤ C` is
proved by grouping `u = m*a + b` with `(‖rho‖/s)^m < 1/2` and using the
landed `eventually_mul_pow_le_two_pow`. -/
lemma summable_pow_mul_geometric {rho : ℝ} (hrho : ‖rho‖ < 1) (j : ℕ) :
    Summable fun u : ℕ => (u : ℝ) ^ j * rho ^ u := by
  set r : ℝ := ‖rho‖ with hr_def
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := hrho
  obtain ⟨s, hrs, hs1⟩ : ∃ s : ℝ, r < s ∧ s < 1 :=
    ⟨(r + 1) / 2, by linarith, by linarith⟩
  have hs0 : 0 < s := lt_of_le_of_lt hr0 hrs
  set q : ℝ := r / s with hq_def
  have hq0 : 0 ≤ q := div_nonneg hr0 hs0.le
  have hq1 : q < 1 := (div_lt_one hs0).mpr hrs
  have hqs : q * s = r := div_mul_cancel₀ r (ne_of_gt hs0)
  obtain ⟨m, hmpos, hqm⟩ : ∃ m : ℕ, 0 < m ∧ q ^ m < 1 / 2 := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (1 / 2) (by norm_num)
    refine ⟨N + 1, Nat.succ_pos N, ?_⟩
    have h := hN (N + 1) (Nat.le_succ N)
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 _)] at h
    exact h
  obtain ⟨A0, hA0⟩ := Filter.eventually_atTop.mp
    (CollatzConjecture.HV06GoodCut.eventually_mul_pow_le_two_pow 1 j)
  set A1 : ℕ := max A0 1 with hA1_def
  have hA1pos : 0 < A1 := Nat.lt_of_lt_of_le Nat.one_pos (le_max_right A0 1)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ u : ℕ, (u : ℝ) ^ j * q ^ u ≤ C := by
    refine ⟨(2 * (m : ℝ)) ^ j + ((m * A1 : ℕ) : ℝ) ^ j, fun u => ?_⟩
    set a : ℕ := u / m with ha_def
    set b : ℕ := u % m with hb_def
    have hu : m * a + b = u := Nat.div_add_mod u m
    have hb : b < m := Nat.mod_lt u hmpos
    by_cases ha : A1 ≤ a
    · have ha1 : 1 ≤ a := le_trans (le_max_right A0 1) ha
      have haA0 : A0 ≤ a := le_trans (le_max_left A0 1) ha
      have h1 : m ≤ m * a := by
        calc m = m * 1 := (mul_one m).symm
          _ ≤ m * a := Nat.mul_le_mul (le_refl m) ha1
      have hub : u ≤ m * a + m * a := by omega
      have hupow : (u : ℝ) ^ j ≤ (2 * (m : ℝ)) ^ j * (2 : ℝ) ^ a := by
        have hcast : (u : ℝ) ≤ 2 * (m : ℝ) * (a : ℝ) := by
          have h2 : ((u : ℕ) : ℝ) ≤ ((m * a + m * a : ℕ) : ℝ) := by exact_mod_cast hub
          push_cast at h2
          have he : (2 : ℝ) * (m : ℝ) * (a : ℝ) = (m : ℝ) * (a : ℝ) + (m : ℝ) * (a : ℝ) := by
            ring
          rw [he]
          exact h2
        calc (u : ℝ) ^ j ≤ (2 * (m : ℝ) * (a : ℝ)) ^ j :=
              pow_le_pow_left₀ (Nat.cast_nonneg u) hcast j
          _ = (2 * (m : ℝ)) ^ j * (a : ℝ) ^ j := by rw [mul_pow]
          _ ≤ (2 * (m : ℝ)) ^ j * (2 : ℝ) ^ a := by
              apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by positivity) j)
              have h := hA0 a haA0
              simp only [one_mul] at h
              exact_mod_cast h
      have hqu : q ^ u ≤ (1 / 2 : ℝ) ^ a := by
        have heq2 : q ^ u = (q ^ m) ^ a * q ^ b := by
          conv_lhs => rw [← hu]
          rw [pow_add, pow_mul]
        rw [heq2]
        have h1 : (q ^ m) ^ a ≤ (1 / 2 : ℝ) ^ a :=
          pow_le_pow_left₀ (pow_nonneg hq0 m) hqm.le a
        have h2 : q ^ b ≤ 1 := pow_le_one₀ hq0 hq1.le
        calc (q ^ m) ^ a * q ^ b ≤ (1 / 2 : ℝ) ^ a * 1 :=
              mul_le_mul h1 h2 (pow_nonneg hq0 b) (pow_nonneg (by norm_num) a)
          _ = (1 / 2 : ℝ) ^ a := mul_one _
      calc (u : ℝ) ^ j * q ^ u
          ≤ ((2 * (m : ℝ)) ^ j * (2 : ℝ) ^ a) * (1 / 2 : ℝ) ^ a :=
            mul_le_mul hupow hqu (pow_nonneg hq0 u)
              (mul_nonneg (pow_nonneg (by positivity) j) (pow_nonneg (by norm_num) a))
        _ = (2 * (m : ℝ)) ^ j := by
            have h21 : (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a = 1 := by
              rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow]
            rw [mul_assoc, h21, mul_one]
        _ ≤ (2 * (m : ℝ)) ^ j + ((m * A1 : ℕ) : ℝ) ^ j :=
            le_add_of_nonneg_right (pow_nonneg (Nat.cast_nonneg _) j)
    · push_neg at ha
      have hub : u ≤ m * A1 := by
        have h3 : m * (a + 1) ≤ m * A1 := Nat.mul_le_mul (le_refl m) ha
        have h4 : m * (a + 1) = m * a + m := by ring
        omega
      have hupow : (u : ℝ) ^ j ≤ ((m * A1 : ℕ) : ℝ) ^ j := by
        apply pow_le_pow_left₀ (Nat.cast_nonneg u) _ j
        exact_mod_cast hub
      have hqu : q ^ u ≤ 1 := pow_le_one₀ hq0 hq1.le
      calc (u : ℝ) ^ j * q ^ u
          ≤ ((m * A1 : ℕ) : ℝ) ^ j * 1 :=
            mul_le_mul hupow hqu (pow_nonneg hq0 u)
              (pow_nonneg (Nat.cast_nonneg _) j)
        _ = ((m * A1 : ℕ) : ℝ) ^ j := mul_one _
        _ ≤ (2 * (m : ℝ)) ^ j + ((m * A1 : ℕ) : ℝ) ^ j :=
            le_add_of_nonneg_left (pow_nonneg (by positivity) j)
  have hg : Summable fun u : ℕ => C * s ^ u := by
    simpa [smul_eq_mul] using
      (summable_geometric_of_lt_one hs0.le hs1).const_smul C
  refine Summable.of_norm_bounded (g := fun u : ℕ => C * s ^ u) hg (fun u => ?_)
  have hnorm : ‖(u : ℝ) ^ j * rho ^ u‖ = (u : ℝ) ^ j * q ^ u * s ^ u := by
    have hu0 : (0 : ℝ) ≤ (u : ℝ) ^ j := pow_nonneg (Nat.cast_nonneg u) j
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hu0, norm_pow, ← hr_def, ← hqs, mul_pow]
    ring
  rw [hnorm]
  exact mul_le_mul_of_nonneg_right (hC u) (pow_nonneg hs0.le u)

/-- The polynomial-geometric sequence `(1 + u)^(A+1) * rho^u` is summable
when `‖rho‖ < 1`, by expanding `(1 + u)^(A+1)` with the binomial theorem and
using summability of each `u^j * rho^u`. -/
lemma summable_one_add_pow_mul_geometric (A : ℕ) (rho : ℝ) (hrho : ‖rho‖ < 1) :
    Summable fun u : ℕ => (1 + (u : ℝ)) ^ (A + 1) * rho ^ u := by
  have heq : (fun u : ℕ => (1 + (u : ℝ)) ^ (A + 1) * rho ^ u) =
      fun u : ℕ => ∑ j ∈ Finset.range (A + 2),
        ((A + 1).choose j : ℝ) * ((u : ℝ) ^ j * rho ^ u) := by
    funext u
    rw [add_comm (1 : ℝ) (u : ℝ), add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [one_pow, mul_one]
    ring
  rw [heq]
  have hfin : ∀ s' : Finset ℕ,
      (∀ j ∈ s', Summable fun u : ℕ => ((A + 1).choose j : ℝ) * ((u : ℝ) ^ j * rho ^ u)) →
      Summable fun u : ℕ => ∑ j ∈ s', ((A + 1).choose j : ℝ) * ((u : ℝ) ^ j * rho ^ u) := by
    intro s'
    induction s' using Finset.induction with
    | empty =>
      intro _
      simpa using summable_zero
    | insert j s' hj ih =>
      intro hjs
      have h1 : Summable fun u : ℕ =>
          ((A + 1).choose j : ℝ) * ((u : ℝ) ^ j * rho ^ u) :=
        hjs j (Finset.mem_insert_self j s')
      have h2 : Summable fun u : ℕ =>
          ∑ k ∈ s', ((A + 1).choose k : ℝ) * ((u : ℝ) ^ k * rho ^ u) :=
        ih (fun i hi => hjs i (Finset.mem_insert_of_mem hi))
      have hfun : (fun u : ℕ => ∑ k ∈ insert j s',
            ((A + 1).choose k : ℝ) * ((u : ℝ) ^ k * rho ^ u)) =
          (fun u : ℕ => ((A + 1).choose j : ℝ) * ((u : ℝ) ^ j * rho ^ u) +
            ∑ k ∈ s', ((A + 1).choose k : ℝ) * ((u : ℝ) ^ k * rho ^ u)) := by
        funext u
        rw [Finset.sum_insert hj]
      rw [hfun]
      exact h1.add h2
  exact hfin _ (fun j _ => by
    simpa [smul_eq_mul] using
      (summable_pow_mul_geometric hrho j).const_smul ((A + 1).choose j : ℝ))

/-- Conditional tail estimate (finite-sum form of `sum_{t > T} F t * a t =
O(T^(A+2) * rho^T)`): under the explicit bounds `F t <= C_A * t^A` and
`0 <= a t <= C * (1 + t) * rho^t`, there is a constant `K`, independent of
`T` and `N`, bounding every partial tail sum over `(T, N]`. -/
theorem tail_bound {A : ℕ} {rho CA C : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    {F a : ℕ → ℝ}
    (hF0 : ∀ t, 0 ≤ F t) (hF : ∀ t, F t ≤ CA * (t : ℝ) ^ A)
    (ha0 : ∀ t, 0 ≤ a t) (ha : ∀ t, a t ≤ C * (1 + (t : ℝ)) * rho ^ t)
    (hCA : 0 ≤ CA) (hC : 0 ≤ C) :
    ∃ K : ℝ, ∀ T N : ℕ,
      ∑ t ∈ Finset.Ioc T N, F t * a t ≤ K * ((T : ℝ) + 1) ^ (A + 2) * rho ^ T := by
  classical
  have hnorm : ‖rho‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hrho0]; exact hrho1
  set hseq : ℕ → ℝ := fun u => (1 + (u : ℝ)) ^ (A + 1) * rho ^ u with hseq_def
  have hsumm : Summable hseq :=
    summable_one_add_pow_mul_geometric A rho hnorm
  have hh0 : ∀ u, 0 ≤ hseq u := fun u =>
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg u)) (A + 1))
      (pow_nonneg hrho0 u)
  set S : ℝ := ∑' u, hseq u with hS_def
  have hS0 : 0 ≤ S := tsum_nonneg hh0
  refine ⟨2 * CA * C * S, fun T N => ?_⟩
  -- The shifted tail sequence and its summability.
  set g : ℕ → ℝ := fun t => if T < t then hseq (t - T) else 0 with hg_def
  have hg0 : ∀ t, 0 ≤ g t := by
    intro t
    by_cases ht : T < t
    · simp only [hg_def, if_pos ht]; exact hh0 _
    · simp only [hg_def, if_neg ht]; exact le_refl 0
  have hshift : (fun n => g (n + (T + 1))) = (fun n => hseq (n + 1)) := by
    funext n
    have hpos : T < n + (T + 1) := by omega
    have hsub : n + (T + 1) - T = n + 1 := by omega
    simp only [hg_def, if_pos hpos, hsub]
  have hg_summ : Summable g := by
    have h1 : Summable fun n => hseq (n + 1) :=
      (summable_nat_add_iff 1).mpr hsumm
    have h2 : Summable fun n => g (n + (T + 1)) := by rw [hshift]; exact h1
    exact (summable_nat_add_iff (T + 1)).mp h2
  -- The tsum comparison is replaced by the finite reindexing below.
  -- Termwise bound for t > T, writing t = T + u.
  set M : ℝ := 2 * CA * C * ((T : ℝ) + 1) ^ (A + 1) * rho ^ T with hM_def
  have hM0 : 0 ≤ M := by
    rw [hM_def]
    positivity
  have hterm : ∀ t ∈ Finset.Ioc T N, F t * a t ≤ M * g t := by
    intro t htmem
    have htT : T < t := (Finset.mem_Ioc.mp htmem).1
    obtain ⟨u, hu⟩ : ∃ u, t = T + u := ⟨t - T, by omega⟩
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
      have : 1 ≤ t := by omega
      exact_mod_cast this
    have htR : (t : ℝ) = (T : ℝ) + (u : ℝ) := by exact_mod_cast hu
    have htu : (1 : ℝ) + (t : ℝ) ≤ 2 * (t : ℝ) := by linarith
    have hpoly1 : (t : ℝ) ^ A * (1 + (t : ℝ)) ≤ 2 * (t : ℝ) ^ (A + 1) := by
      calc (t : ℝ) ^ A * (1 + (t : ℝ)) ≤ (t : ℝ) ^ A * (2 * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left htu (by positivity)
        _ = 2 * (t : ℝ) ^ (A + 1) := by ring
    have hle : (t : ℝ) ≤ ((T : ℝ) + 1) * (1 + (u : ℝ)) := by
      rw [htR]
      have hnn : (0 : ℝ) ≤ (T : ℝ) * (u : ℝ) :=
        mul_nonneg (by positivity) (by positivity)
      nlinarith
    have hpoly2 : (t : ℝ) ^ (A + 1) ≤
        ((T : ℝ) + 1) ^ (A + 1) * (1 + (u : ℝ)) ^ (A + 1) := by
      have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (t : ℝ)) hle (A + 1)
      rwa [mul_pow] at h
    have hrhot : rho ^ t = rho ^ T * rho ^ u := by rw [hu, pow_add]
    have hgt : g t = (1 + (u : ℝ)) ^ (A + 1) * rho ^ u := by
      have hsub : t - T = u := by omega
      simp only [hg_def, if_pos htT, hsub, hseq_def]
    have hprod : F t * a t ≤ (CA * (t : ℝ) ^ A) * (C * (1 + (t : ℝ)) * rho ^ t) :=
      mul_le_mul (hF t) (ha t) (ha0 t)
        (mul_nonneg hCA (pow_nonneg (by positivity) A))
    have hstep1 : (CA * (t : ℝ) ^ A) * (C * (1 + (t : ℝ)) * rho ^ t) ≤
        CA * C * (2 * (t : ℝ) ^ (A + 1)) * rho ^ t := by
      have e : (CA * (t : ℝ) ^ A) * (C * (1 + (t : ℝ)) * rho ^ t) =
          (CA * C * rho ^ t) * ((t : ℝ) ^ A * (1 + (t : ℝ))) := by ring
      rw [e]
      have e2 : CA * C * (2 * (t : ℝ) ^ (A + 1)) * rho ^ t =
          (CA * C * rho ^ t) * (2 * (t : ℝ) ^ (A + 1)) := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left hpoly1
        (mul_nonneg (mul_nonneg hCA hC) (pow_nonneg hrho0 t))
    have hstep2 : CA * C * (2 * (t : ℝ) ^ (A + 1)) * rho ^ t ≤ M * g t := by
      rw [hgt, hrhot, hM_def]
      have hnn1 : (0 : ℝ) ≤ CA * C * 2 * rho ^ T * rho ^ u := by positivity
      have eL : CA * C * (2 * (t : ℝ) ^ (A + 1)) * (rho ^ T * rho ^ u) =
          (CA * C * 2 * rho ^ T * rho ^ u) * (t : ℝ) ^ (A + 1) := by ring
      have eR : (2 * CA * C * ((T : ℝ) + 1) ^ (A + 1) * rho ^ T) *
            ((1 + (u : ℝ)) ^ (A + 1) * rho ^ u) =
          (CA * C * 2 * rho ^ T * rho ^ u) *
            (((T : ℝ) + 1) ^ (A + 1) * (1 + (u : ℝ)) ^ (A + 1)) := by ring
      rw [eL, eR]
      exact mul_le_mul_of_nonneg_left hpoly2 hnn1
    exact le_trans hprod (le_trans hstep1 hstep2)
  -- Sum the termwise bound and majorize by the tsum.
  have hsumIoc : ∑ t ∈ Finset.Ioc T N, g t ≤ S := by
    have hbij : ∑ t ∈ Finset.Ioc T N, g t =
        ∑ u ∈ Finset.Ioc 0 (N - T), hseq u := by
      apply Finset.sum_bij (fun t _ => t - T)
      · intro t ht
        have ht1 : T < t := (Finset.mem_Ioc.mp ht).1
        have ht2 : t ≤ N := (Finset.mem_Ioc.mp ht).2
        rw [Finset.mem_Ioc]
        change 0 < t - T ∧ t - T ≤ N - T
        omega
      · intro t₁ ht₁ t₂ ht₂ h
        have h1 : T < t₁ := (Finset.mem_Ioc.mp ht₁).1
        have h2 : T < t₂ := (Finset.mem_Ioc.mp ht₂).1
        change t₁ - T = t₂ - T at h
        omega
      · intro u hu
        have hu1 : 0 < u := (Finset.mem_Ioc.mp hu).1
        have hu2 : u ≤ N - T := (Finset.mem_Ioc.mp hu).2
        refine ⟨T + u, ?_, ?_⟩
        · rw [Finset.mem_Ioc]
          omega
        · show T + u - T = u
          omega
      · intro t ht
        have ht1 : T < t := (Finset.mem_Ioc.mp ht).1
        show g t = hseq (t - T)
        simp only [hg_def, if_pos ht1]
    rw [hbij]
    exact sum_le_hasSum (Finset.Ioc 0 (N - T)) (fun b _ => hh0 b) hsumm.hasSum
  calc ∑ t ∈ Finset.Ioc T N, F t * a t
      ≤ ∑ t ∈ Finset.Ioc T N, M * g t := Finset.sum_le_sum hterm
    _ = M * ∑ t ∈ Finset.Ioc T N, g t := by rw [Finset.mul_sum]
    _ ≤ M * S := mul_le_mul_of_nonneg_left hsumIoc hM0
    _ = (2 * CA * C * S) * ((T : ℝ) + 1) ^ (A + 1) * rho ^ T := by
        rw [hM_def]; ring
    _ ≤ (2 * CA * C * S) * ((T : ℝ) + 1) ^ (A + 2) * rho ^ T := by
        have hpow : ((T : ℝ) + 1) ^ (A + 1) ≤ ((T : ℝ) + 1) ^ (A + 2) := by
          apply pow_le_pow_right₀ _ (Nat.le_succ _)
          have hnn : (0 : ℝ) ≤ (T : ℝ) := by positivity
          linarith
        have hK0 : (0 : ℝ) ≤ 2 * CA * C * S := by positivity
        have := mul_le_mul_of_nonneg_left hpow hK0
        exact mul_le_mul_of_nonneg_right this (pow_nonneg hrho0 T)

/-- The paper's constant: with `rho = 631/1000` (the value `0.631...` of
n-e2bb5270d1 section 2, rounded to three decimals), the same conditional
tail estimate holds. -/
theorem tail_bound_0631 {A : ℕ} {CA C : ℝ} {F a : ℕ → ℝ}
    (hF0 : ∀ t, 0 ≤ F t) (hF : ∀ t, F t ≤ CA * (t : ℝ) ^ A)
    (ha0 : ∀ t, 0 ≤ a t) (ha : ∀ t, a t ≤ C * (1 + (t : ℝ)) * (631 / 1000 : ℝ) ^ t)
    (hCA : 0 ≤ CA) (hC : 0 ≤ C) :
    ∃ K : ℝ, ∀ T N : ℕ,
      ∑ t ∈ Finset.Ioc T N, F t * a t ≤
        K * ((T : ℝ) + 1) ^ (A + 2) * (631 / 1000 : ℝ) ^ T :=
  tail_bound (by norm_num) (by norm_num) hF0 hF ha0 ha hCA hC

end CollatzConjecture.UScalingTail
