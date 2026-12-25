import Mathlib
import Collatz.Community.Ledger.TritriginticLegendreCapMomentsMid

/-!
Tritrigintic Legendre cap shifted moments, generic binomial reduction
(thinking-g), abstract closed forms. The shifted moment at order p <= 33
equals the basis moment at order p, because every lower basis moment
vanishes. Split for the check limit; no census/persistence/route
identification claimed.
-/

namespace TritriginticLegendreCap

open intervalIntegral Finset

noncomputable section

@[continuity]
theorem basis_continuous_generic : Continuous basis := by
  unfold basis
  fun_prop

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
theorem basis_moment_eq_zero_of_lt {j : ℕ} (hj : j < 33) :
    ∫ u in (-1)..(1 : ℝ), u ^ j * (basis u / 2) = 0 := by
  have hj0 : 0 ≤ j := Nat.zero_le j
  interval_cases j
  · exact basis_moment0
  · exact basis_moment1
  · exact basis_moment2
  · exact basis_moment3
  · exact basis_moment4
  · exact basis_moment5
  · exact basis_moment6
  · exact basis_moment7
  · exact basis_moment8
  · exact basis_moment9
  · exact basis_moment10
  · exact basis_moment11
  · exact basis_moment12
  · exact basis_moment13
  · exact basis_moment14
  · exact basis_moment15
  · exact basis_moment16
  · exact basis_moment17
  · exact basis_moment18
  · exact basis_moment19
  · exact basis_moment20
  · exact basis_moment21
  · exact basis_moment22
  · exact basis_moment23
  · exact basis_moment24
  · exact basis_moment25
  · exact basis_moment26
  · exact basis_moment27
  · exact basis_moment28
  · exact basis_moment29
  · exact basis_moment30
  · exact basis_moment31
  · exact basis_moment32


theorem integral_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume (-1) 1) :
    ∫ u in (-1)..(1 : ℝ), ∑ j ∈ s, f j u
      = ∑ j ∈ s, ∫ u in (-1)..(1 : ℝ), f j u := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
      have h1 : IntervalIntegrable (f a) MeasureTheory.volume (-1) 1 :=
        hf a (Finset.mem_insert_self a s)
      have h2 : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume (-1) 1 :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hsum : IntervalIntegrable (fun u => ∑ j ∈ s, f j u)
          MeasureTheory.volume (-1) 1 := by
        have hsum' := IntervalIntegrable.sum s h2
        have hfun2 : (∑ i ∈ s, f i) = fun u => ∑ j ∈ s, f j u := by
          ext u
          simp [Finset.sum_apply]
        rw [← hfun2]
        exact hsum'
      have hfun : (fun u : ℝ => ∑ j ∈ insert a s, f j u)
          = fun u : ℝ => f a u + ∑ j ∈ s, f j u := by
        ext u
        rw [Finset.sum_insert has]
      rw [hfun, intervalIntegral.integral_add h1 hsum, Finset.sum_insert has, ih h2]

theorem moment_eq_basis_moment {p : ℕ} (hp : p ≤ 33) (k : ℝ) :
    ∫ u in (-1)..(1 : ℝ), (u - k / 3) ^ p * (basis u / 2)
      = ∫ u in (-1)..(1 : ℝ), u ^ p * (basis u / 2) := by
  have hexp : (fun u : ℝ => (u - k / 3) ^ p * (basis u / 2))
      = fun u : ℝ => ∑ j ∈ Finset.range (p + 1),
          ((-(k / 3)) ^ (p - j) * (Nat.choose p j : ℝ)) * (u ^ j * (basis u / 2)) := by
    ext u
    have h1 : (u - k / 3) ^ p
        = ∑ j ∈ Finset.range (p + 1), u ^ j * (-(k / 3)) ^ (p - j) * (Nat.choose p j : ℝ) := by
      rw [show u - k / 3 = u + (-(k / 3)) by ring, add_pow]
    rw [h1, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexp, integral_finset_sum_aux (Finset.range (p + 1))
    (fun j u => ((-(k / 3)) ^ (p - j) * (Nat.choose p j : ℝ)) * (u ^ j * (basis u / 2)))]
  · rw [Finset.sum_eq_single p]
    · rw [intervalIntegral.integral_const_mul]
      simp
    · intro j hj hjp
      rw [Finset.mem_range] at hj
      have hjlt : j < p := by omega
      rw [intervalIntegral.integral_const_mul,
        basis_moment_eq_zero_of_lt (by omega : j < 33), mul_zero]
    · intro hmem
      rw [Finset.mem_range] at hmem
      omega
  · intro j _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul
      ((continuous_id.pow j).mul (basis_continuous_generic.div_const (2 : ℝ)))

end

end TritriginticLegendreCap

#print axioms TritriginticLegendreCap.moment_eq_basis_moment
