import Mathlib
import Collatz.Community.Ledger.NDBCycleBalance

/-!
# ND-B on `F₂[X]`: the cycle sum identity and the min-degree law (Theorem C (c))

Continues `NDBCycleBalance` (Theorem C (a), (b) of critic-451 / critic-452).

* `step_spec`: **exact division**: `X² · step x = M^{ε(x)} · x + c(x)`, where `ε(x) ∈ {0,1}` is
  the odd indicator and `c(x) ∈ {0, X, 1+X, 1}` is the constant added by the branch
  (`dvd_numerator`: `X²` divides each branch's numerator).
* `orbit_sum`: `X^(2n) · xₙ = M^(J_n) · x₀ + Σ_{i<n} c(xᵢ) M^(J_{(i,n)}) X^(2i)`.
* **`cycle_sum_identity`**: for `step^[L] x = x`,
  `(X^(2L) + M^J) · x = Σ_{n<L} c(xₙ) · M^(J_{>n}) · X^(2n)`.
* **`min_degree_law`**: for a nonzero cycle with `2L = 2^e r`, `r` odd, some `n < L` has
  `c(xₙ) ≠ 0` and `deg x_{n+1} < 2^e`. **`min_degree_law_v2`**: the same with `J = 2^e s`,
  `s` odd, i.e. `e = v₂ J`.
-/

open Polynomial

namespace NDBCycleMinDegree

open NDBCycleBalance

noncomputable section

/-- The odd indicator `ε(x) ∈ {0,1}`. -/
def eps (x : (ZMod 2)[X]) : ℕ := if IsOdd x then 1 else 0

/-- The constant added by the branch of `x`: class `0 ↦ 0`, `X ↦ X`, `1 ↦ 1 + X`, `1+X ↦ 1`. -/
def cst (x : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if x.coeff 0 = 0 then (if x.coeff 1 = 0 then 0 else X) else
    (if x.coeff 1 = 0 then 1 + X else 1)

lemma M_expand : M = 1 + X + X ^ 2 * (1 + X) := by
  have h : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  unfold M
  linear_combination (X + X ^ 2) * h

lemma coeff_M_zero : M.coeff 0 = 1 := by
  rw [M_expand]
  simp

lemma coeff_M_mul_zero (x : (ZMod 2)[X]) : (M * x).coeff 0 = x.coeff 0 := by
  rw [mul_coeff_zero, coeff_M_zero, one_mul]

lemma coeff_M_mul_one (x : (ZMod 2)[X]) : (M * x).coeff 1 = x.coeff 1 + x.coeff 0 := by
  rw [M_expand]
  simp [add_mul, coeff_X_pow_mul', mul_assoc, coeff_X_mul]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The branch numerator. -/
def num (x : (ZMod 2)[X]) : (ZMod 2)[X] := M ^ eps x * x + cst x

lemma step_eq_num (x : (ZMod 2)[X]) : step x = num x /ₘ X ^ 2 := by
  unfold step num eps cst IsOdd
  by_cases h0 : x.coeff 0 = 0
  · rw [if_pos h0, if_pos h0]
    have : ¬ (x.coeff 0 ≠ 0) := fun h => h h0
    rw [if_neg this, pow_zero, one_mul]
    by_cases h1 : x.coeff 1 = 0
    · rw [if_pos h1, if_pos h1, add_zero]
    · rw [if_neg h1, if_neg h1]
  · rw [if_neg h0, if_neg h0, if_pos h0, pow_one]
    by_cases h1 : x.coeff 1 = 0
    · rw [if_pos h1, if_pos h1, add_assoc]
    · rw [if_neg h1, if_neg h1]

/-- `X²` divides every branch numerator. -/
theorem dvd_numerator (x : (ZMod 2)[X]) : X ^ 2 ∣ num x := by
  rw [X_pow_dvd_iff]
  intro d hd
  have h01 : d = 0 ∨ d = 1 := by omega
  unfold num eps cst IsOdd
  rcases zmod2_cases (x.coeff 0) with h0 | h0 <;>
    rcases zmod2_cases (x.coeff 1) with h1 | h1 <;>
    rcases h01 with rfl | rfl <;>
    simp [h0, h1, coeff_M_mul_one, coeff_M_zero, coeff_X, coeff_one] <;> decide

/-- **Exact one-step identity**: `X² · step x = M^{ε(x)} · x + c(x)`. -/
theorem step_spec (x : (ZMod 2)[X]) : X ^ 2 * step x = M ^ eps x * x + cst x := by
  have h := modByMonic_add_div (num x) (X ^ 2)
  rw [(modByMonic_eq_zero_iff_dvd monic_X_sq).2 (dvd_numerator x), zero_add] at h
  rw [step_eq_num, h]; rfl

/-- `ε` along the orbit. -/
lemma oddCount_eq (x : (ZMod 2)[X]) (n : ℕ) :
    oddCount x n = ∑ i ∈ Finset.range n, eps (step^[i] x) := rfl

/-- Number of odd steps at dates `i+1, …, n-1`. -/
def oddAfter (x : (ZMod 2)[X]) (i n : ℕ) : ℕ :=
  ∑ m ∈ Finset.Ico (i + 1) n, eps (step^[m] x)

/-- The orbit sum: `X^(2n) xₙ = M^(J_n) x₀ + Σ_{i<n} c(xᵢ) M^(J_{(i,n)}) X^(2i)`. -/
theorem orbit_sum (x : (ZMod 2)[X]) (n : ℕ) :
    X ^ (2 * n) * step^[n] x = M ^ oddCount x n * x +
      ∑ i ∈ Finset.range n, cst (step^[i] x) * M ^ oddAfter x i n * X ^ (2 * i) := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih =>
    have hs := step_spec (step^[n] x)
    have hsum : ∀ i ∈ Finset.range n,
        cst (step^[i] x) * M ^ oddAfter x i (n + 1) * X ^ (2 * i) =
          M ^ eps (step^[n] x) * (cst (step^[i] x) * M ^ oddAfter x i n * X ^ (2 * i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      unfold oddAfter
      rw [Finset.sum_Ico_succ_top (by omega), pow_add]
      ring
    rw [Function.iterate_succ_apply', Finset.sum_range_succ, Finset.sum_congr rfl hsum,
      ← Finset.mul_sum, oddCount_eq, Finset.sum_range_succ, ← oddCount_eq]
    have hlast : oddAfter x n (n + 1) = 0 := by simp [oddAfter]
    rw [hlast, pow_zero, mul_one,
      show X ^ (2 * (n + 1)) * step (step^[n] x) =
        X ^ (2 * n) * (X ^ 2 * step (step^[n] x)) by ring, hs]
    have : X ^ (2 * n) * (M ^ eps (step^[n] x) * step^[n] x + cst (step^[n] x)) =
        M ^ eps (step^[n] x) * (X ^ (2 * n) * step^[n] x) + cst (step^[n] x) * X ^ (2 * n) := by
      ring
    rw [this, ih, pow_add]
    ring

/-- **Cycle sum identity.** For `step^[L] x = x` with `J = oddCount x L`:
`(X^(2L) + M^J) · x = Σ_{n<L} c(xₙ) · M^(J_{>n}) · X^(2n)`. -/
theorem cycle_sum_identity {x : (ZMod 2)[X]} {L : ℕ} (hper : step^[L] x = x) :
    (X ^ (2 * L) + M ^ oddCount x L) * x =
      ∑ n ∈ Finset.range L, cst (step^[n] x) * M ^ oddAfter x n L * X ^ (2 * n) := by
  have h := orbit_sum x L
  rw [hper] at h
  rw [add_mul, h, add_comm (M ^ oddCount x L * x), add_assoc, CharTwo.add_self_eq_zero,
    add_zero]

/-- Same, with `M^J` written as `(1+X)^(3J)` (the denominator of Theorem C (b)). -/
theorem cycle_sum_identity' {x : (ZMod 2)[X]} {L : ℕ} (hper : step^[L] x = x) :
    (X ^ (2 * L) + (1 + X) ^ (3 * oddCount x L)) * x =
      ∑ n ∈ Finset.range L, cst (step^[n] x) * M ^ oddAfter x n L * X ^ (2 * n) := by
  rw [show (1 + X : (ZMod 2)[X]) ^ (3 * oddCount x L) = M ^ oddCount x L by
    rw [pow_mul]; rfl]
  exact cycle_sum_identity hper

lemma natDegree_cst_le (x : (ZMod 2)[X]) : (cst x).natDegree ≤ 1 := by
  unfold cst
  split_ifs
  · simp
  · simp
  · exact (natDegree_add_le _ _).trans (by simp)
  · simp

/-- Degree bookkeeping from date `n+1` to the end of the cycle:
`3 J_{>n} + deg x_{n+1} = deg x₀ + 2 (L − 1 − n)`. -/
lemma degree_after {x : (ZMod 2)[X]} {L : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0)
    (hper : step^[L] x = x) {n : ℕ} (hn : n < L) :
    3 * oddAfter x n L + (step^[n + 1] x).natDegree = x.natDegree + 2 * (L - (n + 1)) := by
  have hne : ∀ i, step^[i] (step^[n + 1] x) ≠ 0 := fun i => by
    rw [← Function.iterate_add_apply]; exact iterate_ne_zero hL hx hper _
  have hnX : ∀ i, step^[i] (step^[n + 1] x) ≠ X := fun i => by
    rw [← Function.iterate_add_apply]; exact iterate_ne_X hL hx hper _
  have h := degree_telescope hne hnX (L - (n + 1))
  rw [← Function.iterate_add_apply, show L - (n + 1) + (n + 1) = L by omega, hper] at h
  have hodd : oddCount (step^[n + 1] x) (L - (n + 1)) = oddAfter x n L := by
    unfold oddAfter
    rw [Finset.sum_Ico_eq_sum_range, oddCount_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Function.iterate_add_apply, add_comm i]
  rw [hodd] at h
  omega

lemma denominator_ne_zero {L J : ℕ} (hL : 1 ≤ L) :
    (X : (ZMod 2)[X]) ^ (2 * L) + (1 + X) ^ (3 * J) ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  rw [eval_add, eval_pow, eval_pow, eval_X, eval_add, eval_one, eval_X, eval_zero,
    zero_pow (by omega), zero_add, add_zero, one_pow] at this
  exact one_ne_zero this

/-- **Theorem C (c), min-degree law.** Let `x ≠ 0` satisfy `step^[L] x = x` with `L ≥ 1`, and
write `2L = 2^e r` with `r` odd. Then some step `n < L` adds a nonzero constant and is followed
by an element of degree `< 2^e`. -/
theorem min_degree_law {x : (ZMod 2)[X]} {L e r : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0)
    (hper : step^[L] x = x) (hLr : 2 * L = 2 ^ e * r) (hr : Odd r) :
    ∃ n < L, cst (step^[n] x) ≠ 0 ∧ (step^[n + 1] x).natDegree < 2 ^ e := by
  by_contra hcon
  push Not at hcon
  set J := oddCount x L with hJdef
  have hJ : 3 * J = 2 * L := cycle_balance hL hx hper
  have hD := natDegree_denominator hLr hr hJ
  have hDne := denominator_ne_zero (J := J) hL
  obtain ⟨N, hN⟩ : ∃ N, N =
      ((X : (ZMod 2)[X]) ^ (2 * L) + (1 + X) ^ (3 * J)).natDegree + x.natDegree := ⟨_, rfl⟩
  have hLHS : ((X ^ (2 * L) + (1 + X) ^ (3 * J)) * x).natDegree = N :=
    (natDegree_mul hDne hx).trans hN.symm
  have hLHSne : (X ^ (2 * L) + (1 + X) ^ (3 * J)) * x ≠ 0 := mul_ne_zero hDne hx
  have hmem : ∑ n ∈ Finset.range L, cst (step^[n] x) * M ^ oddAfter x n L * X ^ (2 * n) ∈
      degreeLT (ZMod 2) N := by
    refine Submodule.sum_mem _ fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [mem_degreeLT]
    by_cases hc : cst (step^[n] x) = 0
    · rw [hc, zero_mul, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
    · have hdeg := hcon n hn hc
      have hafter := degree_after hL hx hper hn
      have hcst := natDegree_cst_le (step^[n] x)
      have hMp : (M ^ oddAfter x n L).natDegree ≤ oddAfter x n L * 3 :=
        natDegree_pow_le_of_le _ natDegree_M.le
      have h1 : (cst (step^[n] x) * M ^ oddAfter x n L * X ^ (2 * n)).natDegree ≤
          (cst (step^[n] x) * M ^ oddAfter x n L).natDegree + (X ^ (2 * n) : (ZMod 2)[X]).natDegree :=
        natDegree_mul_le
      have h2 : (cst (step^[n] x) * M ^ oddAfter x n L).natDegree ≤
          (cst (step^[n] x)).natDegree + (M ^ oddAfter x n L).natDegree :=
        natDegree_mul_le
      have h3 : (X ^ (2 * n) : (ZMod 2)[X]).natDegree = 2 * n := natDegree_X_pow _
      have hterm : (cst (step^[n] x) * M ^ oddAfter x n L * X ^ (2 * n)).natDegree < N := by
        generalize 2 ^ e = P at hD hdeg
        omega
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hterm)
  rw [← cycle_sum_identity' hper, mem_degreeLT, degree_eq_natDegree hLHSne, hLHS] at hmem
  exact lt_irrefl _ (by exact_mod_cast hmem)

/-- **Theorem C (c) with `e = v₂ J`.** If the cycle has `J = 2^e s` odd steps with `s` odd, then
some element following a nonzero added constant has degree `≤ 2^e − 1`. -/
theorem min_degree_law_v2 {x : (ZMod 2)[X]} {L e s : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0)
    (hper : step^[L] x = x) (hJ : oddCount x L = 2 ^ e * s) (hs : Odd s) :
    ∃ n < L, cst (step^[n] x) ≠ 0 ∧ (step^[n + 1] x).natDegree < 2 ^ e := by
  have hbal := cycle_balance hL hx hper
  refine min_degree_law hL hx hper (r := 3 * s) ?_ (by
    obtain ⟨k, rfl⟩ := hs; exact ⟨3 * k + 1, by ring⟩)
  rw [← hbal, hJ]; ring

/-- Corollary: the cycle has an element of degree `< 2^(v₂ J)`. -/
theorem exists_small_element {x : (ZMod 2)[X]} {L e s : ℕ} (hL : 1 ≤ L) (hx : x ≠ 0)
    (hper : step^[L] x = x) (hJ : oddCount x L = 2 ^ e * s) (hs : Odd s) :
    ∃ n < L, (step^[n] x).natDegree < 2 ^ e := by
  obtain ⟨n, hn, -, hdeg⟩ := min_degree_law_v2 hL hx hper hJ hs
  by_cases h : n + 1 = L
  · exact ⟨0, by omega, by rw [Function.iterate_zero_apply]; rw [h, hper] at hdeg; exact hdeg⟩
  · exact ⟨n + 1, by omega, hdeg⟩

end

end NDBCycleMinDegree
