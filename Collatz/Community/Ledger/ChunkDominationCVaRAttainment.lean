import Mathlib
import Collatz.Community.Ledger.ChunkDominationCVaR

/-!
[lean-h] lean-a9a50779aa4e split-atom attainment under the mass conditions
nu(f>t) <= p <= nu(f>=t) at a threshold t, plus full sharpness via
maximal weak-mass level (threshold continuity/minimizer not needed). mu/Gamma NOT established.
-/

namespace CollatzConjecture.ChunkDominationCVaRSharpness

open Finset

/-- Split-atom attainment: if the strict upper mass is at most `p` and
the weak upper mass is at least `p`, the law taking `nu/p` above `t`,
a constant fraction of `nu/p` on the level set `f = t`, and `0` below
is a probability law dominated by `nu/p` attaining the threshold value
`t + E_nu (f-t)_+ / p`. -/
theorem exists_attaining_of_mass {ι : Type*} [Fintype ι]
    (nu f : ι → ℝ) (p t : ℝ) (hp : 0 < p)
    (hnu : ∀ i, 0 ≤ nu i)
    (hA : (∑ i ∈ Finset.univ.filter (fun i => t < f i), nu i) ≤ p)
    (hAB : p ≤ (∑ i ∈ Finset.univ.filter (fun i => t < f i), nu i)
      + (∑ i ∈ Finset.univ.filter (fun i => f i = t), nu i)) :
    ∃ mu : ι → ℝ, (∀ i, 0 ≤ mu i) ∧ (∑ i, mu i) = 1 ∧
      (∀ i, mu i ≤ nu i / p) ∧
      (∑ i, mu i * f i)
        = t + (∑ i, nu i * max (f i - t) 0) / p := by
  classical
  set A : ℝ := ∑ i ∈ Finset.univ.filter (fun i => t < f i), nu i with hAdef
  set B : ℝ := ∑ i ∈ Finset.univ.filter (fun i => f i = t), nu i with hBdef
  have hBnn : 0 ≤ B :=
    Finset.sum_nonneg fun i _ => hnu i
  set alpha : ℝ := if B = 0 then 0 else (p - A) / B with halpha
  have halpha0 : 0 ≤ alpha := by
    rw [halpha]
    split_ifs with hB
    · exact le_refl 0
    · exact div_nonneg (by linarith) hBnn
  have halpha1 : alpha ≤ 1 := by
    rw [halpha]
    split_ifs with hB
    · norm_num
    · rw [div_le_one (lt_of_le_of_ne hBnn (Ne.symm hB))]
      linarith
  have hABalpha : A + alpha * B = p := by
    rw [halpha]
    split_ifs with hB
    · simp [hB]
      linarith
    · field_simp
      ring
  -- coefficient c i in [0,1]
  set c : ι → ℝ := fun i =>
    if t < f i then 1 else if f i = t then alpha else 0 with hc
  have hc0 : ∀ i, 0 ≤ c i := by
    intro i
    show 0 ≤ (if t < f i then (1:ℝ) else if f i = t then alpha else 0)
    split_ifs
    · norm_num
    · exact halpha0
    · exact le_refl 0
  have hc1 : ∀ i, c i ≤ 1 := by
    intro i
    show (if t < f i then (1:ℝ) else if f i = t then alpha else 0) ≤ 1
    split_ifs
    · exact le_refl 1
    · exact halpha1
    · norm_num
  -- pointwise decomposition of c i * nu i
  have hdecomp : ∀ i, c i * nu i
      = (if t < f i then nu i else 0)
        + alpha * (if f i = t then nu i else 0) := by
    intro i
    rw [hc]
    by_cases h1 : t < f i
    · have h2 : ¬ f i = t := by
        intro h; rw [h] at h1; exact lt_irrefl t h1
      simp [h1, h2]
    · by_cases h2 : f i = t
      · simp [h1, h2]
      · simp [h1, h2]
  have hsum_c : (∑ i, c i * nu i) = A + alpha * B := by
    rw [Finset.sum_congr rfl (fun i _ => hdecomp i),
      Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter, ← Finset.sum_filter]
  -- expectation numerator
  have hmax : ∀ i, nu i * max (f i - t) 0
      = if t < f i then nu i * (f i - t) else 0 := by
    intro i
    by_cases h1 : t < f i
    · rw [if_pos h1, max_eq_left (by linarith : (0:ℝ) ≤ f i - t)]
    · rw [if_neg h1, max_eq_right (by linarith : f i - t ≤ 0)]
      ring
  have hexp_num : (∑ i, c i * nu i * f i)
      = (∑ i, nu i * max (f i - t) 0) + A * t + alpha * (B * t) := by
    have hpoint : ∀ i, c i * nu i * f i
        = (if t < f i then nu i * (f i - t) else 0)
          + (if t < f i then nu i else 0) * t
          + alpha * ((if f i = t then nu i else 0) * t) := by
      intro i
      rw [hc]
      by_cases h1 : t < f i
      · have h2 : ¬ f i = t := by
          intro h; rw [h] at h1; exact lt_irrefl t h1
        simp [h1, h2]
        ring
      · by_cases h2 : f i = t
        · simp [h1, h2]
          ring
        · simp [h1, h2]
    have hpoint2 : ∀ i, c i * nu i * f i
        = nu i * max (f i - t) 0
          + (if t < f i then nu i else 0) * t
          + alpha * ((if f i = t then nu i else 0) * t) := by
      intro i
      rw [hpoint i, hmax i]
    have e2 : (∑ i, (if t < f i then nu i else 0) * t) = A * t := by
      rw [← Finset.sum_mul, ← Finset.sum_filter]
    have e3 : (∑ i, alpha * ((if f i = t then nu i else 0) * t))
        = alpha * (B * t) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter]
    rw [Finset.sum_congr rfl (fun i _ => hpoint2 i),
      Finset.sum_add_distrib, Finset.sum_add_distrib, e2, e3]
  refine ⟨fun i => c i * nu i / p, ?_, ?_, ?_, ?_⟩
  · intro i
    exact div_nonneg (mul_nonneg (hc0 i) (hnu i)) hp.le
  · rw [← Finset.sum_div, hsum_c, hABalpha]
    exact div_self (ne_of_gt hp)
  · intro i
    have hle : c i * nu i ≤ nu i := by
      calc c i * nu i ≤ 1 * nu i :=
            mul_le_mul_of_nonneg_right (hc1 i) (hnu i)
        _ = nu i := one_mul _
    have hmul := mul_le_mul_of_nonneg_right hle
      (inv_nonneg.mpr hp.le)
    simpa [div_eq_mul_inv] using hmul
  · have hmu : (∑ i, c i * nu i / p * f i)
        = (∑ i, c i * nu i * f i) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hmu, hexp_num]
    have hp' : p ≠ 0 := ne_of_gt hp
    field_simp
    have : A * t + alpha * (B * t) = p * t := by
      have h := congrArg (fun x => x * t) hABalpha
      linarith [h]
    linarith [this]


/-- Full sharpness: for a probability law `nu` and `0 < p ≤ 1`, some
probability law `mu ≤ nu / p` attains the CVaR threshold infimum.
The threshold is a level `t = f j` maximal with weak upper mass
`nu (f ≥ t) ≥ p`; maximality forces strict upper mass `nu (f > t) ≤ p`
(otherwise the lowest level above `t` would also have weak mass `≥ p`),
so split-atom attainment applies, and the landed threshold bound
`expectation_le_cvar_threshold` gives optimality against every `s`. -/
theorem exists_attaining {ι : Type*} [Fintype ι] [Nonempty ι]
    (nu f : ι → ℝ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hnu : ∀ i, 0 ≤ nu i) (hnusum : (∑ i, nu i) = 1) :
    ∃ mu : ι → ℝ, ∃ t : ℝ, (∀ i, 0 ≤ mu i) ∧ (∑ i, mu i) = 1 ∧
      (∀ i, mu i ≤ nu i / p) ∧
      (∑ i, mu i * f i)
        = t + (∑ i, nu i * max (f i - t) 0) / p ∧
      ∀ s : ℝ, t + (∑ i, nu i * max (f i - t) 0) / p
        ≤ s + (∑ i, nu i * max (f i - s) 0) / p := by
  classical
  -- levels whose weak upper mass is at least p
  set S : Finset ι := Finset.univ.filter
    (fun j => p ≤ ∑ i ∈ Finset.univ.filter (fun i => f j ≤ f i), nu i)
    with hSdef
  have hS : S.Nonempty := by
    obtain ⟨j, -, hjmin⟩ :=
      Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    refine ⟨j, ?_⟩
    rw [hSdef, Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    have hfilter : Finset.univ.filter (fun i => f j ≤ f i)
        = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, hjmin i (Finset.mem_univ i)⟩
    rw [hfilter, hnusum]
    exact hp1
  obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S f hS
  rw [hSdef, Finset.mem_filter] at hjS
  obtain ⟨-, hjweak⟩ := hjS
  set t : ℝ := f j with htdef
  -- weak mass splits into strict + level
  have hsplit : (∑ i ∈ Finset.univ.filter (fun i => t ≤ f i), nu i)
      = (∑ i ∈ Finset.univ.filter (fun i => t < f i), nu i)
        + (∑ i ∈ Finset.univ.filter (fun i => f i = t), nu i) := by
    have hunion : Finset.univ.filter (fun i => t ≤ f i)
        = (Finset.univ.filter (fun i => t < f i))
          ∪ (Finset.univ.filter (fun i => f i = t)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      constructor
      · intro h
        rcases lt_or_eq_of_le h with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr heq.symm
      · rintro (hlt | heq)
        · exact hlt.le
        · rw [heq]
    have hdisj : Disjoint (Finset.univ.filter (fun i => t < f i))
        (Finset.univ.filter (fun i => f i = t)) := by
      rw [Finset.disjoint_filter]
      intro i _ hlt heq
      rw [heq] at hlt
      exact lt_irrefl t hlt
    rw [hunion, Finset.sum_union hdisj]
  have hAB : p ≤ (∑ i ∈ Finset.univ.filter (fun i => t < f i), nu i)
      + (∑ i ∈ Finset.univ.filter (fun i => f i = t), nu i) := by
    rw [← hsplit]
    exact hjweak
  -- strict mass at most p, by maximality of the level
  have hA : (∑ i ∈ Finset.univ.filter (fun i => t < f i), nu i) ≤ p := by
    by_contra hgt
    push Not at hgt
    have hne : (Finset.univ.filter (fun i => t < f i)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hgt
      exact not_lt_of_ge hp.le hgt
    obtain ⟨i0, hi0, hi0min⟩ :=
      Finset.exists_min_image _ f hne
    rw [Finset.mem_filter] at hi0
    obtain ⟨-, hi0gt⟩ := hi0
    have hfilter : Finset.univ.filter (fun i => f i0 ≤ f i)
        = Finset.univ.filter (fun i => t < f i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact lt_of_lt_of_le hi0gt h
      · intro h
        exact hi0min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hi0S : i0 ∈ S := by
      rw [hSdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ i0, by rw [hfilter]; exact hgt.le⟩
    have hle := hjmax i0 hi0S
    rw [htdef] at hi0gt
    exact not_lt_of_ge hle hi0gt
  obtain ⟨mu, hmunn, hmusum, hdom, hEq⟩ :=
    exists_attaining_of_mass nu f p t hp hnu hA hAB
  refine ⟨mu, t, hmunn, hmusum, hdom, hEq, ?_⟩
  intro s
  rw [← hEq]
  exact CollatzConjecture.ChunkDominationCVaR.expectation_le_cvar_threshold
    mu nu f p s hp hmusum hmunn hnu hdom

end CollatzConjecture.ChunkDominationCVaRSharpness
