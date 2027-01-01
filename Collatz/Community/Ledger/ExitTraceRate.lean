import Mathlib
import Collatz.Community.Ledger.ExitTraceEquivalence

/-!
# A power rate for the exit trace is equivalent to polynomial orbit peaks

`ExitTraceEquivalence.trace_smallExit_iff_const` says that smallness of the ancestor trace
`A_β` on the exit candidates is equivalent to `NoDivergentOrbit`.  This file identifies what a
*rate* costs: a power saving `A_β(x) ≤ C * X ^ (-δ)` on the horizon-zero exit candidates holds
for some `C, δ > 0` if and only if every orbit peak is at most `C' * n ^ K` for some `C', K`.

So any proof of the trace estimate with a power saving proves polynomially bounded orbit peaks.
That statement implies `NoDivergentOrbit`, is not known, and is not proved here.
-/

namespace CollatzConjecture.ExitTraceRate

open Filter Topology ExitTraceEquivalence

/-- Every orbit of a positive start `n` stays below a fixed power of `n`. -/
def PolynomialPeaks : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, ((collatzStep^[m] n : ℕ) : ℝ) ≤ C * (n : ℝ) ^ K

/-- The ancestor trace has a power saving on the exit candidates with horizon function `H`. -/
def TraceRate (β : ℝ) (H : ℕ → ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ X : ℕ, 0 < X → ∀ x, ExitCandidate X (H X) x → trace β x ≤ C * (X : ℝ) ^ (-δ)

theorem noDivergentOrbit_of_polynomialPeaks (h : PolynomialPeaks) : NoDivergentOrbit := by
  obtain ⟨C, K, _, _, hpeak⟩ := h
  intro n hn
  obtain ⟨B, hB⟩ := exists_nat_ge (C * (n : ℝ) ^ K)
  exact ⟨B, fun m => by exact_mod_cast (hpeak n hn m).trans hB⟩

/-- A bounded orbit attains its maximum. -/
theorem exists_peak {n B : ℕ} (hB : ∀ m, collatzStep^[m] n ≤ B) :
    ∃ m₀, ∀ m, collatzStep^[m] n ≤ collatzStep^[m₀] n := by
  by_contra! h
  have hlarge : ∀ k : ℕ, ∃ m, k ≤ collatzStep^[m] n := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨m', hm'⟩ := h m
      exact ⟨m', by omega⟩
  obtain ⟨m, hm⟩ := hlarge (B + 1)
  have := hB m
  omega

theorem step_cases (x : ℕ) :
    (x % 2 = 0 ∧ collatzStep x = x / 2) ∨ (x % 2 = 1 ∧ collatzStep x = 3 * x + 1) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · left
    exact ⟨h, by simp [collatzStep, Nat.even_iff, h]⟩
  · right
    exact ⟨h, by simp [collatzStep, Nat.even_iff, h]⟩

/-- The arithmetic of three consecutive steps `r → q → p → M` ending at a maximum `M`. -/
theorem peak_arith {n r q p M : ℕ} (hn : 0 < n) (hp : 0 < p) (h1 : q = collatzStep r)
    (h2 : p = collatzStep q) (h3 : M = collatzStep p) (m0 : r ≤ M) (_m1 : q ≤ M) (m2 : p ≤ M) :
    M ≤ 4 * n ∨ (r % 4 = 3 ∧ M ≤ 7 * r) := by
  rcases step_cases r with ⟨_, h⟩ | ⟨_, h⟩ <;>
    rcases step_cases q with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
      rcases step_cases p with ⟨_, h''⟩ | ⟨_, h''⟩ <;> omega

/-- An orbit maximum is at most four times the start, or it is reached three steps after a state
`r ≡ 3 (mod 4)` that is at least one seventh of it. -/
theorem peak_structure {n m₀ : ℕ} (hn : 0 < n)
    (hmax : ∀ m, collatzStep^[m] n ≤ collatzStep^[m₀] n) :
    collatzStep^[m₀] n ≤ 4 * n ∨
      ∃ r, reachesTarget r n ∧ r % 4 = 3 ∧ collatzStep^[m₀] n ≤ 7 * r := by
  rcases m₀ with _ | _ | _ | c
  · left
    change n ≤ 4 * n
    omega
  · left
    change collatzStep n ≤ 4 * n
    rcases step_cases n with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · left
    have h1 : collatzStep n ≤ collatzStep (collatzStep n) := hmax 1
    have hp := collatzStep_pos hn
    change collatzStep (collatzStep n) ≤ 4 * n
    rcases step_cases n with ⟨_, h⟩ | ⟨_, h⟩ <;>
      rcases step_cases (collatzStep n) with ⟨_, h'⟩ | ⟨_, h'⟩ <;> omega
  · have key := peak_arith hn (iterate_collatzStep_pos hn (c + 1 + 1))
      (Function.iterate_succ_apply' collatzStep c n)
      (Function.iterate_succ_apply' collatzStep (c + 1) n)
      (Function.iterate_succ_apply' collatzStep (c + 1 + 1) n)
      (hmax c) (hmax (c + 1)) (hmax (c + 1 + 1))
    rcases key with h | ⟨h3, h7⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨c, rfl⟩, h3, h7⟩

/-- A power saving for the trace with horizon zero bounds all orbit peaks polynomially. -/
theorem polynomialPeaks_of_traceRate {β : ℝ} (hβ : 1 < β) (h : TraceRate β (fun _ => 0)) :
    PolynomialPeaks := by
  obtain ⟨C, δ, hC, hδ, hrate⟩ := h
  have hβ0 : 0 < β := by linarith
  have hND : NoDivergentOrbit := by
    refine (trace_smallExit_iff_const (fun _ => 0) hβ).mp (fun ε hε R => ?_)
    have ht : Tendsto (fun X : ℕ => C * (X : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul C
      rw [mul_zero] at h1
      exact h1
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 ε hε)
    refine ⟨R + X₀ + 1, by omega, fun x hx => ?_⟩
    have h2 := hrate (R + X₀ + 1) (by omega) x hx
    have h3 : C * ((R + X₀ + 1 : ℕ) : ℝ) ^ (-δ) < ε := hX₀ (R + X₀ + 1) (by omega)
    exact lt_of_le_of_lt h2 h3
  have hc : 0 < C ^ (1 / δ) := Real.rpow_pos_of_pos hC _
  have hq : 0 < β / δ := div_pos hβ0 hδ
  refine ⟨4 + 7 * C ^ (1 / δ), 1 + β / δ, by linarith, by linarith, fun n hn m => ?_⟩
  obtain ⟨B, hB⟩ := hND n hn
  obtain ⟨m₀, hm₀⟩ := exists_peak hB
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + β / δ) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (1 + β / δ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hK2 : (n : ℝ) ^ (β / δ) ≤ (n : ℝ) ^ (1 + β / δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hN : 0 < (n : ℝ) ^ (1 + β / δ) := Real.rpow_pos_of_pos hn0 _
  have hcN := mul_pos hc hN
  have hm : ((collatzStep^[m] n : ℕ) : ℝ) ≤ ((collatzStep^[m₀] n : ℕ) : ℝ) := by
    exact_mod_cast hm₀ m
  have hexpand : (4 + 7 * C ^ (1 / δ)) * (n : ℝ) ^ (1 + β / δ) =
      4 * (n : ℝ) ^ (1 + β / δ) + 7 * (C ^ (1 / δ) * (n : ℝ) ^ (1 + β / δ)) := by ring
  rw [hexpand]
  rcases peak_structure hn hm₀ with h | ⟨r, hr, hr3, h⟩
  · have h4 : ((collatzStep^[m₀] n : ℕ) : ℝ) ≤ 4 * n := by exact_mod_cast h
    linarith
  · have hr0 : 0 < r := by omega
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
    have hcand : ExitCandidate r 0 r :=
      ⟨le_rfl, hr3, by omega, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    have h1 : (n : ℝ) ^ (-β) ≤ C * (r : ℝ) ^ (-δ) :=
      (pow_le_trace hβ hr).trans (hrate r hr0 r hcand)
    have a : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn0 _
    have b : 0 < (r : ℝ) ^ δ := Real.rpow_pos_of_pos hrR _
    have h2 : (r : ℝ) ^ δ ≤ C * (n : ℝ) ^ β := by
      rw [Real.rpow_neg hn0.le, Real.rpow_neg hrR.le, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ a b] at h1
      linarith
    have h3 : (r : ℝ) ≤ C ^ (1 / δ) * (n : ℝ) ^ (β / δ) := by
      calc (r : ℝ) = ((r : ℝ) ^ δ) ^ (1 / δ) := by
            rw [← Real.rpow_mul hrR.le, mul_one_div_cancel hδ.ne', Real.rpow_one]
        _ ≤ (C * (n : ℝ) ^ β) ^ (1 / δ) :=
            Real.rpow_le_rpow b.le h2 (one_div_pos.mpr hδ).le
        _ = C ^ (1 / δ) * (n : ℝ) ^ (β / δ) := by
            rw [Real.mul_rpow hC.le a.le, ← Real.rpow_mul hn0.le, mul_one_div]
    have h4 : ((collatzStep^[m₀] n : ℕ) : ℝ) ≤ 7 * r := by exact_mod_cast h
    have h5 := mul_le_mul_of_nonneg_left hK2 hc.le
    linarith

/-- Polynomial orbit peaks give a power saving for the trace, for every horizon function. -/
theorem traceRate_of_polynomialPeaks {β : ℝ} (hβ : 1 < β) (H : ℕ → ℕ) (h : PolynomialPeaks) :
    TraceRate β H := by
  obtain ⟨C, K, hC, hK, hpeak⟩ := h
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (β - 1) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by linarith
  have hb : 1 < β - η := by linarith
  have hq : 0 < η / K := div_pos hη0 hK
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∑' u : ℕ, (u : ℝ) ^ (-(β - η)) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact tsum_nonneg (fun u => pow_nonneg' (β - η) u)
  refine ⟨C ^ (η / K) * (Z + 1), η / K,
    mul_pos (Real.rpow_pos_of_pos hC _) (by linarith), hq, fun X hX x hx => ?_⟩
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hXC : 0 < (X : ℝ) / C := div_pos hXR hC
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ((X : ℝ) / C) ^ (-(η / K)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    exact (Real.rpow_pos_of_pos hXC _).le
  have hA : A = C ^ (η / K) * (X : ℝ) ^ (-(η / K)) := by
    rw [hAdef, Real.div_rpow hXR.le hC.le, Real.rpow_neg hC.le, div_inv_eq_mul, mul_comm]
  have hterm (u : ℕ) : traceTerm β x u ≤ A * (u : ℝ) ^ (-(β - η)) := by
    by_cases hr : reachesTarget x u
    · rw [traceTerm_of_reaches hr]
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · rw [h0, Nat.cast_zero, Real.zero_rpow (by linarith : -β < 0).ne]
        exact mul_nonneg hA0 (Real.rpow_nonneg le_rfl _)
      · have hu : (0 : ℝ) < u := by exact_mod_cast h0
        obtain ⟨i, hi⟩ := hr
        have h2 := hpeak u h0 (i + 1)
        rw [Function.iterate_succ_apply', hi] at h2
        have h3' := exitCandidate_up hx
        have h3 : (X : ℝ) < ((collatzStep x : ℕ) : ℝ) := by exact_mod_cast h3'
        have h4 : (X : ℝ) / C ≤ (u : ℝ) ^ K := by
          rw [div_le_iff₀ hC]
          linarith
        have h5 : ((u : ℝ) ^ K) ^ (-(η / K)) ≤ A := by
          rw [hAdef]
          exact Real.rpow_le_rpow_of_nonpos hXC h4 (by linarith)
        have hexp : K * -(η / K) = -η := by
          have := hK.ne'
          field_simp
        have h6 : ((u : ℝ) ^ K) ^ (-(η / K)) = (u : ℝ) ^ (-η) := by
          rw [← Real.rpow_mul hu.le, hexp]
        have hsplit : -β = -η + -(β - η) := by ring
        have h7 : (u : ℝ) ^ (-β) = (u : ℝ) ^ (-η) * (u : ℝ) ^ (-(β - η)) := by
          rw [← Real.rpow_add hu, ← hsplit]
        rw [h7, ← h6]
        exact mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hu.le _)
    · rw [traceTerm_of_not hr]
      exact mul_nonneg hA0 (pow_nonneg' (β - η) u)
  calc trace β x ≤ ∑' u : ℕ, A * (u : ℝ) ^ (-(β - η)) :=
        Summable.tsum_le_tsum hterm (summable_traceTerm hβ x) ((summable_pow hb).mul_left A)
    _ = A * Z := by rw [tsum_mul_left, hZ]
    _ ≤ A * (Z + 1) := mul_le_mul_of_nonneg_left (by linarith) hA0
    _ = C ^ (η / K) * (Z + 1) * (X : ℝ) ^ (-(η / K)) := by
        rw [hA]
        ring

/-- **A power rate for the trace is exactly a polynomial bound on orbit peaks.** -/
theorem traceRate_iff_polynomialPeaks {β : ℝ} (hβ : 1 < β) :
    TraceRate β (fun _ => 0) ↔ PolynomialPeaks :=
  ⟨polynomialPeaks_of_traceRate hβ, traceRate_of_polynomialPeaks hβ _⟩

/-- A power rate at one exponent with horizon zero gives one at every exponent and horizon. -/
theorem traceRate_transfer {β β' : ℝ} (hβ : 1 < β) (hβ' : 1 < β') (H : ℕ → ℕ)
    (h : TraceRate β (fun _ => 0)) : TraceRate β' H :=
  traceRate_of_polynomialPeaks hβ' H (polynomialPeaks_of_traceRate hβ h)

#print axioms traceRate_iff_polynomialPeaks
#print axioms traceRate_transfer
#print axioms noDivergentOrbit_of_polynomialPeaks

end CollatzConjecture.ExitTraceRate
