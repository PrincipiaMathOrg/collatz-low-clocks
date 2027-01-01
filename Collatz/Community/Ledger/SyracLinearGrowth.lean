import Collatz.Community.Ledger.SyracEnergyGrowth

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# A uniform affine correlation floor and linear Syrac energy growth

This applies jtsonis's TaoDensity.low_rare to the energy identities in
DreamingOfClouds's SyracEnergyGrowth. For all sufficiently fine trit tables,
two copies of the density matched by any invertible affine map are both
bounded below by the same positive constant on at least 1/6 of the sites.
The constant is uniform in the map and the resolution. Applying this to
x ↦ 4*x+1 gives a fixed positive lower bound for each late increase in E,
and hence a linear lower bound over every late interval.

The bounds are existential. They do not give a numerical slope, an upper
bound, or a conclusion about individual Collatz trajectories.
-/

namespace CollatzConjecture.Ceiling.SyracLinearGrowth
open Finset Filter
open CollatzConjecture.TaoDensity hiding E
open CollatzConjecture.Ceiling.SyracEnergyGrowth
open CollatzConjecture.Ceiling.IntegerTritTrace (h_reduce)
open scoped Classical

variable {n a c : ℕ} {t : ℝ}

noncomputable def light (n : ℕ) (t : ℝ) (x : ℕ) : ℝ :=
  if h n x < t then 1 else 0

lemma light_periodic (n : ℕ) (t : ℝ) (x : ℕ) :
    light n t (x % 3 ^ n) = light n t x := by rw [light,light,h_reduce]

lemma nonunit_mass (n : ℕ) (p : 0 < n) :
    (∑ x ∈ range (3^n), if 3 ∣ x then (1:ℝ) else 0) = 3^n/3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [pow_succ',sum_three]
  have v : ∀ i : ℕ, ¬ 3 ∣ 3*i+1 := by intro i;omega
  have w : ∀ i : ℕ, ¬ 3 ∣ 3*i+2 := by intro i;omega
  simp only [dvd_mul_right,ite_true,v,w,ite_false,add_zero,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_one]
  rw [pow_succ]
  ring

lemma light_mass (t : ℝ) (p : 0 < n)
    (b : (((range (3^n)).filter fun x => ¬ 3 ∣ x ∧ h n x < t).card : ℝ) ≤
      1 / 12 * 3^n) :
    (∑ x ∈ range (3^n), light n t x) ≤ 5/12 * 3^n := by
  have v (x : ℕ) : light n t x ≤ (if 3 ∣ x then (1:ℝ) else 0) +
      (if ¬3 ∣ x ∧ h n x < t then (1:ℝ) else 0) := by
    by_cases q : 3 ∣ x <;> by_cases e : h n x < t <;> simp [light,q,e]
  have u := sum_le_sum (s:=range (3^n)) fun x _ => v x
  rw [sum_add_distrib,nonunit_mass n p,sum_boole] at u
  linarith only [b,u]

lemma light_product (p : 0 < t) (x y n : ℕ) :
    t^2 * (1 - light n t x - light n t y) ≤ h n x * h n y := by
  have g := mul_nonneg (h_nonneg n x) (h_nonneg n y)
  by_cases a : h n x < t <;> by_cases b : h n y < t
  · simp only [light,a,b,ite_true,sub_self,zero_sub,mul_neg,mul_one]
    exact (neg_nonpos.mpr (sq_nonneg _)).trans g
  · simpa only [light,a,b,ite_true,ite_false,sub_self,sub_zero,mul_zero] using g
  · simpa only [light,a,b,ite_true,ite_false,sub_self,sub_zero,mul_zero] using g
  simp only [light,a,b,ite_false,sub_zero,mul_one,pow_two]
  exact mul_le_mul (not_lt.mp a) (not_lt.mp b) p.le (h_nonneg _ _)

lemma affine_gain (p : 0 < t) (k : ¬ 3 ∣ a)
    (b : (∑ x ∈ range (3^n), light n t x) ≤ 5/12 * 3^n) (c : ℕ) :
    t^2 / 6 * 3^n ≤ ∑ x ∈ range (3^n), h n x * h n (a*x+c) := by
  have u := sum_le_sum (s:=range (3^n)) fun x _ => light_product p x (a*x+c) n
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_one,sum_affine n a c k _ (light_periodic n t)] at u
  have v := mul_le_mul_of_nonneg_left b (sq_nonneg t)
  linarith only [u,v]

/-- Simultaneous lower bound for all invertible affine changes of variable.
Both coefficients may depend on the resolution. -/
theorem affine_floor :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ a c : ℕ, ¬ 3 ∣ a →
      r * 3^n ≤ ∑ x ∈ range (3^n), h n x * h n (a*x+c) := by
  obtain ⟨t,p,k,hk⟩ := low_rare (1/12) (by norm_num)
  exact ⟨t^2/6,by positivity,k+1,fun n u a c v =>
    affine_gain p v (light_mass t (by omega) (hk n (by omega))) c⟩

theorem correlation_floor :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, r * 3^n ≤ cor n d := by
  obtain ⟨r,p,N,u⟩ := affine_floor
  exact ⟨r,p,N,fun n v d => u n v _ _ (four_pow_not_dvd d)⟩

/-- Each sufficiently late level adds a fixed positive amount of energy. -/
theorem energy_step_floor :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ n ≥ N, E n + r ≤ E (n+1) := by
  obtain ⟨r,p,N,u⟩ := correlation_floor
  refine ⟨r/2,by positivity,N,fun n v => ?_⟩
  apply le_trans _ (energy_gain_lag n 0)
  rw [pow_zero,one_mul]
  apply add_le_add_right
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring : r/2*(2*3^n) = r*3^n)) (u n v 1)

/-- The slope is uniform in both the starting level and the length. -/
theorem energy_linear :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, E n + m*r ≤ E (n+m) := by
  obtain ⟨r,p,N,u⟩ := energy_step_floor
  refine ⟨r,p,N,fun n v m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← Nat.add_assoc]
    exact (add_le_add_left ih r).trans (u _ (by omega))

end CollatzConjecture.Ceiling.SyracLinearGrowth
