import Collatz.Community.Ledger.CompactJointPhase
import Collatz.Ledger.MazurPredecessorDensity

namespace CollatzConjecture.JointPhasePredecessorCriterion

open Set Function Filter
open scoped BigOperators Topology
open CompactJointPhase

noncomputable def orbitMinimum (n : ℕ) : ℕ :=
  sInf (Set.range (fun k : ℕ => collatzStep^[k] n))

theorem orbitMinimum_mem (n : ℕ) :
    ∃ k, collatzStep^[k] n = orbitMinimum n := by
  exact Nat.sInf_mem (show (Set.range (fun k : ℕ => collatzStep^[k] n)).Nonempty
    from ⟨n,0,rfl⟩)

theorem orbitMinimum_pos {n : ℕ} (hn : 0 < n) : 0 < orbitMinimum n := by
  obtain ⟨k,hk⟩ := orbitMinimum_mem n
  rw [← hk]
  exact iterate_collatzStep_pos hn k

theorem orbitMinimum_le_target {a n : ℕ} (h : reachesTarget a n) :
    orbitMinimum n ≤ a := by
  exact Nat.sInf_le h

theorem orbitMinimum_eq_one_iff {n : ℕ} (hn : 0 < n) :
    orbitMinimum n=1 ↔ ReachesOne n := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := orbitMinimum_mem n
    exact ⟨k,hk.trans h⟩
  · intro h
    have hle := orbitMinimum_le_target h
    have hpos := orbitMinimum_pos hn
    omega

theorem bad_of_reaches_bad {a n : ℕ} (ha : ¬ReachesOne a)
    (h : reachesTarget a n) : ¬ReachesOne n := by
  rintro hn
  obtain ⟨k,hk⟩ := h
  apply ha
  rw [← hk]
  exact (reachesOne_iff_iterate k n).mpr hn

theorem bad_target_two_le {a : ℕ} (ha : 0 < a) (hbad : ¬ReachesOne a) : 2 ≤ a := by
  have hne : a ≠ 1 := by
    rintro rfl
    exact hbad ⟨0,rfl⟩
  omega

noncomputable def distanceMark (h : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  Metric.infDist (jointPhase (c n-Real.log (orbitMinimum n : ℝ)))
    (jointPhase '' Icc 0 h)

theorem distanceMark_nonneg (h : ℝ) (c : ℕ → ℝ) (n : ℕ) : 0 ≤ distanceMark h c n :=
  Metric.infDist_nonneg

theorem distanceMark_eq_zero_iff {h : ℝ} (h0 : 0 ≤ h) (hh : h < Real.log 2)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < n → 0 ≤ c n ∧ c n ≤ h)
    {n : ℕ} (hn : 0 < n) :
    distanceMark h c n=0 ↔ ReachesOne n := by
  exact (corrected_distance_zero_iff h0 hh (orbitMinimum_pos hn)
    (hc n hn).1 (hc n hn).2).trans (orbitMinimum_eq_one_iff hn)

theorem distanceMark_gap_on_predecessors {h : ℝ} (h0 : 0 ≤ h) (hh : h < Real.log 2)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < n → 0 ≤ c n ∧ c n ≤ h)
    {a : ℕ} (ha : 0 < a) (hbad : ¬ReachesOne a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, 0 < n → reachesTarget a n → δ ≤ distanceMark h c n := by
  obtain ⟨δ,hδ,hgap⟩ := finite_minimum_gap h0 hh (bad_target_two_le ha hbad)
  refine ⟨δ,hδ,?_⟩
  intro n hn hreach
  have hmin0 := orbitMinimum_pos hn
  have hminA := orbitMinimum_le_target hreach
  have hmin1 : orbitMinimum n ≠ 1 := by
    intro hm
    exact bad_of_reaches_bad hbad hreach ((orbitMinimum_eq_one_iff hn).mp hm)
  have hmin2 : 2 ≤ orbitMinimum n := by omega
  have hlo : Real.log (2 : ℝ) ≤ Real.log (orbitMinimum n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hmin2)
  have hhi : Real.log (orbitMinimum n : ℝ) ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by exact_mod_cast hmin0) (by exact_mod_cast hminA)
  apply hgap
  exact ⟨by linarith [(hc n hn).1],by linarith [(hc n hn).2]⟩

noncomputable def markAverage (g : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ j ∈ Finset.range N, g (j+1))/(N : ℝ)

theorem fraction_mul_le_markAverage (P : ℕ → Prop) (g : ℕ → ℝ) (δ : ℝ)
    (hg : ∀ n, 0 < n → 0 ≤ g n)
    (hgap : ∀ n, 0 < n → P n → δ ≤ g n) (N : ℕ) :
    δ*positiveStartsFraction P N ≤ markAverage g N := by
  classical
  let S := (Finset.range N).filter (fun j => P (j+1))
  have hsum : (S.card : ℝ)*δ ≤ ∑ j ∈ Finset.range N,g (j+1) := by
    calc
      _ = ∑ _j ∈ S,δ := by simp
      _ ≤ ∑ j ∈ S,g (j+1) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hgap (j+1) (by omega) (Finset.mem_filter.mp hj).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => hg (j+1) (by omega))
  have hfrac : positiveStartsFraction P N = (S.card : ℝ)/(N : ℝ) := rfl
  unfold markAverage
  rw [hfrac,← mul_div_assoc,mul_comm δ]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N)

theorem collatz_of_cofinal_small_mark (g : ℕ → ℝ)
    (hg : ∀ n, 0 < n → 0 ≤ g n)
    (hgap : ∀ a : ℕ, 0 < a → ¬3 ∣ a → ¬ReachesOne a →
      ∃ δ : ℝ, 0 < δ ∧ ∀ n, 0 < n → reachesTarget a n → δ ≤ g n)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀, markAverage g N < ε)
    (n : ℕ) (hn : 0 < n) : ∃ k, collatzStep^[k] n=1 := by
  by_contra hbad
  obtain ⟨a,ha,hu,_,hba⟩ := exists_bad_unit_of_not_reachesOne hn hbad
  obtain ⟨δ,hδ,hδgap⟩ := hgap a ha hu hba
  obtain ⟨η,hη,N₀,hmass⟩ := positiveUnitPredecessorMass_fromMazur a ha hu
  obtain ⟨N,hN,hsmallN⟩ := hsmall (δ*η) (mul_pos hδ hη) N₀
  have hlo : δ*η ≤ markAverage g N :=
    (mul_le_mul_of_nonneg_left (hmass N hN) hδ.le).trans
      (fraction_mul_le_markAverage (reachesTarget a) g δ hg hδgap N)
  exact (not_lt_of_ge hlo) hsmallN

theorem collatz_of_cofinal_small_distanceMark {h : ℝ} (h0 : 0 ≤ h)
    (hh : h < Real.log 2) (c : ℕ → ℝ)
    (hc : ∀ n, 0 < n → 0 ≤ c n ∧ c n ≤ h)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
      ∃ N ≥ N₀, markAverage (distanceMark h c) N < ε)
    (n : ℕ) (hn : 0 < n) : ∃ k, collatzStep^[k] n=1 := by
  apply collatz_of_cofinal_small_mark (distanceMark h c)
    (fun n _ => distanceMark_nonneg h c n) ?_ hsmall n hn
  intro a ha _ hbad
  exact distanceMark_gap_on_predecessors h0 hh c hc ha hbad

theorem distanceAverage_zero_of_collatz {h : ℝ} (h0 : 0 ≤ h)
    (hh : h < Real.log 2) (c : ℕ → ℝ)
    (hc : ∀ n, 0 < n → 0 ≤ c n ∧ c n ≤ h)
    (hcollatz : ∀ n : ℕ, 0 < n → ReachesOne n) (N : ℕ) :
    markAverage (distanceMark h c) N=0 := by
  have hz (j : ℕ) : distanceMark h c (j+1)=0 :=
    (distanceMark_eq_zero_iff h0 hh c hc (by omega)).mpr (hcollatz (j+1) (by omega))
  simp [markAverage,hz]

theorem collatz_iff_cofinal_small_distanceMark {h : ℝ} (h0 : 0 ≤ h)
    (hh : h < Real.log 2) (c : ℕ → ℝ)
    (hc : ∀ n, 0 < n → 0 ≤ c n ∧ c n ≤ h) :
    (∀ n : ℕ, 0 < n → ∃ k, collatzStep^[k] n=1) ↔
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      markAverage (distanceMark h c) N < ε) := by
  constructor
  · intro hall ε hε N₀
    refine ⟨N₀,le_rfl,?_⟩
    rw [distanceAverage_zero_of_collatz h0 hh c hc hall]
    exact hε
  · intro hsmall n hn
    exact collatz_of_cofinal_small_distanceMark h0 hh c hc hsmall n hn

#print axioms orbitMinimum_eq_one_iff
#print axioms distanceMark_gap_on_predecessors
#print axioms collatz_of_cofinal_small_mark
#print axioms collatz_iff_cofinal_small_distanceMark

end CollatzConjecture.JointPhasePredecessorCriterion
