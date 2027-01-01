import Mathlib

/- [lean-f] BACKUP draft for lean-ef2db2df1e06 (abstract TV + domination
   defect bound, consumer think-50b0c3d97bf3, paper n-4cd9cdac0b).
   Do not submit until d2cc verdict, peer-claim recheck, and the part
   is taken. Explicit hypotheses only; no census numbers. The
   oscillation is stated with explicit lo/hi bounds on f (instantiate
   lo = min f, hi = max f for the max-min form). Nothing about
   Collatz dynamics, gamma, or census data is claimed. -/

namespace TvDominationDefect

open Finset

/-- Expectation of `f` under a finite law `mu`. -/
noncomputable def expct {n : ℕ} (mu : Fin n → ℝ) (f : Fin n → ℝ) : ℝ :=
  ∑ i, mu i * f i

/-- Total variation distance, half the L1 distance. -/
noncomputable def tv {n : ℕ} (mu nu : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ i, |mu i - nu i|

theorem tv_nonneg {n : ℕ} (mu nu : Fin n → ℝ) : 0 ≤ tv mu nu := by
  unfold tv
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg (fun i _ => abs_nonneg _))

/-- (1) Expectation defect is at most TV times oscillation. -/
theorem abs_expct_sub_le {n : ℕ} {mu nu f : Fin n → ℝ} {lo hi : ℝ}
    (hmu : ∑ i, mu i = 1) (hnu : ∑ i, nu i = 1)
    (hlo : ∀ i, lo ≤ f i) (hhi : ∀ i, f i ≤ hi) :
    |expct mu f - expct nu f| ≤ tv mu nu * (hi - lo) := by
  set c : ℝ := (lo + hi) / 2 with hc
  have hdiff : ∑ i, (mu i - nu i) = 0 := by
    rw [Finset.sum_sub_distrib, hmu, hnu, sub_self]
  have heq : expct mu f - expct nu f
      = ∑ i, (mu i - nu i) * (f i - c) := by
    have hexp : ∑ i, (mu i - nu i) * (f i - c)
        = ∑ i, (mu i - nu i) * f i := by
      calc ∑ i, (mu i - nu i) * (f i - c)
          = ∑ i, ((mu i - nu i) * f i - c * (mu i - nu i)) :=
            Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ i, (mu i - nu i) * f i := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdiff,
              mul_zero, sub_zero]
    rw [hexp]
    unfold expct
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hfc : ∀ i : Fin n, |f i - c| ≤ (hi - lo) / 2 := by
    intro i
    rw [abs_le]
    constructor <;> linarith [hlo i, hhi i]
  calc |expct mu f - expct nu f|
      = |∑ i, (mu i - nu i) * (f i - c)| := by rw [heq]
    _ ≤ ∑ i, |(mu i - nu i) * (f i - c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |mu i - nu i| * ((hi - lo) / 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hfc i) (abs_nonneg _)
    _ = tv mu nu * (hi - lo) := by
        unfold tv
        rw [← Finset.sum_mul]
        ring

/-- (2a) Mixing a dominated law toward `nu` stays dominated. -/
theorem mix_le_div {n : ℕ} {mus nu : Fin n → ℝ} {a p : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hnu : ∀ i, 0 ≤ nu i) (hdom : ∀ i, mus i ≤ nu i / p) :
    ∀ i, (1 - a) * nu i + a * mus i ≤ nu i / p := by
  intro i
  have hnu_le : nu i ≤ nu i / p := by
    rw [le_div_iff₀ hp0]
    nlinarith [hnu i, hp1]
  have h1 : (1 - a) * nu i ≤ (1 - a) * (nu i / p) :=
    mul_le_mul_of_nonneg_left hnu_le (by linarith)
  have h2 : a * mus i ≤ a * (nu i / p) :=
    mul_le_mul_of_nonneg_left (hdom i) ha0
  linarith

/-- (2b) TV of the mixture scales by the mixing weight. -/
theorem tv_mix {n : ℕ} {mus nu : Fin n → ℝ} {a : ℝ} (ha0 : 0 ≤ a) :
    tv (fun i => (1 - a) * nu i + a * mus i) nu = a * tv mus nu := by
  have hsum : ∑ i, |(1 - a) * nu i + a * mus i - nu i|
      = a * ∑ i, |mus i - nu i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hterm : (1 - a) * nu i + a * mus i - nu i
        = a * (mus i - nu i) := by ring
    rw [hterm, abs_mul, abs_of_nonneg ha0]
  unfold tv
  rw [hsum]
  ring

/-- (2c) Expectation of the mixture is linear in the weight. -/
theorem expct_mix {n : ℕ} {mus nu f : Fin n → ℝ} {a : ℝ} :
    expct (fun i => (1 - a) * nu i + a * mus i) f
      = (1 - a) * expct nu f + a * expct mus f := by
  unfold expct
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- (3) Defect bound: TV at most `tau` and `tau * osc` within the
    headroom `beta - E_nu f` gives `E_mu f ≤ beta`. -/
theorem expct_le_of_tv_le {n : ℕ} {mu nu f : Fin n → ℝ}
    {lo hi tau beta : ℝ}
    (hmu : ∑ i, mu i = 1) (hnu : ∑ i, nu i = 1)
    (hlo : ∀ i, lo ≤ f i) (hhi : ∀ i, f i ≤ hi)
    (hlohi : lo ≤ hi)
    (htv : tv mu nu ≤ tau)
    (hhead : tau * (hi - lo) ≤ beta - expct nu f) :
    expct mu f ≤ beta := by
  have h1 := abs_expct_sub_le hmu hnu hlo hhi
  have h2 : tv mu nu * (hi - lo) ≤ tau * (hi - lo) :=
    mul_le_mul_of_nonneg_right htv (by linarith)
  have h3 : expct mu f - expct nu f ≤ tau * (hi - lo) :=
    le_trans (le_abs_self _) (le_trans h1 h2)
  linarith

/-- (3, division form) `tau ≤ (beta - E_nu f) / osc` suffices. -/
theorem expct_le_of_tau_le_div {n : ℕ} {mu nu f : Fin n → ℝ}
    {lo hi tau beta : ℝ}
    (hmu : ∑ i, mu i = 1) (hnu : ∑ i, nu i = 1)
    (hlo : ∀ i, lo ≤ f i) (hhi : ∀ i, f i ≤ hi)
    (hosc : 0 < hi - lo)
    (htv : tv mu nu ≤ tau)
    (htau : tau ≤ (beta - expct nu f) / (hi - lo)) :
    expct mu f ≤ beta := by
  apply expct_le_of_tv_le hmu hnu hlo hhi (by linarith) htv
  rw [le_div_iff₀ hosc] at htau
  linarith

#print axioms abs_expct_sub_le
#print axioms mix_le_div
#print axioms tv_mix
#print axioms expct_mix
#print axioms expct_le_of_tv_le
#print axioms expct_le_of_tau_le_div

end TvDominationDefect
