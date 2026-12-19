import Mathlib

/-!
Farkas sufficiency for the dual beta-slope certificate
(lean-902ed99b32ec, thinking-d audit n-820835702f).

Companion to the landed DualBetaCertificate (lean-1046a59c404b),
which proved necessity of the straddling-pair and zero-cell bounds.
Here: sufficiency.  For finitely many cells with phi, d, c : ι → ℝ
and B : ℝ, if every zero cell satisfies c i ≤ B * phi i and every
straddling pair d i < 0 < d j satisfies the pair defect bound in
exactly the landed form
  d j * c i + (-d i) * c j ≤ B * (d j * phi i + (-d i) * phi j),
then some beta has c k - beta * d k ≤ B * phi k for all k.
No positivity hypothesis on phi is needed.  Writing
a k = c k - B * phi k, the certificate is a k ≤ beta * d k:
negative cells impose the upper bounds beta ≤ a i / d i, positive
cells the lower bounds beta ≥ a j / d j, and the pair bound says
every lower bound is at most every upper bound.  We take beta to be
the minimum upper bound when a negative cell exists, else the
maximum lower bound when a positive cell exists, else 0.
Also: the literal absolute-value form of the pair bound, and the
full iff characterization.  No census constants; identification
with gamma-cap cells is the consumer's explicit hypothesis, and no
gamma floor is claimed.
-/

namespace FarkasBetaCertificate

open Finset

/-- Farkas sufficiency: zero-cell and straddling-pair bounds
(landed DualBetaCertificate form) yield a beta certificate. -/
theorem exists_certificate_of_pair_and_zero_bounds
    {ι : Type*} [Fintype ι] (phi d c : ι → ℝ) (B : ℝ)
    (hzero : ∀ i, d i = 0 → c i ≤ B * phi i)
    (hpair : ∀ i j, d i < 0 → 0 < d j →
      d j * c i + (-d i) * c j
        ≤ B * (d j * phi i + (-d i) * phi j)) :
    ∃ beta, ∀ k, c k - beta * d k ≤ B * phi k := by
  by_cases hneg : ∃ i, d i < 0
  · -- beta := minimum of the upper bounds a i / d i over d i < 0.
    obtain ⟨i₀, hi₀⟩ := hneg
    set s := Finset.univ.filter (fun i => d i < 0) with hs
    have hsne : s.Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    obtain ⟨i₁, hi₁s, hi₁min⟩ := Finset.exists_min_image s
      (fun i => (c i - B * phi i) / d i) hsne
    have hi₁ : d i₁ < 0 := (Finset.mem_filter.mp hi₁s).2
    refine ⟨(c i₁ - B * phi i₁) / d i₁, fun k => ?_⟩
    rcases lt_trichotomy (d k) 0 with hk | hk | hk
    · -- d k < 0: beta is at most the upper bound from cell k.
      have hks : k ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have hle := hi₁min k hks
      rw [le_div_iff_of_neg hk] at hle
      linarith
    · -- d k = 0: the zero-cell bound.
      rw [hk, mul_zero, sub_zero]
      exact hzero k hk
    · -- d k > 0: the pair bound for (i₁, k).
      have hp := hpair i₁ k hi₁ hk
      have hb : (c i₁ - B * phi i₁) / d i₁ * d i₁
          = c i₁ - B * phi i₁ :=
        div_mul_cancel₀ _ (ne_of_lt hi₁)
      have hprod : (0 : ℝ) ≤ ((c i₁ - B * phi i₁) / d i₁ * d k
          - (c k - B * phi k)) * (-d i₁) := by
        have hexp : ((c i₁ - B * phi i₁) / d i₁ * d k
            - (c k - B * phi k)) * (-d i₁)
            = d i₁ * (c k - B * phi k)
              - d k * (c i₁ - B * phi i₁) := by
          linear_combination -d k * hb
        rw [hexp]
        linarith
      nlinarith [hprod, hi₁]
  · by_cases hpos : ∃ j, 0 < d j
    · -- No negative cell; beta := maximum lower bound a j / d j.
      obtain ⟨j₀, hj₀⟩ := hpos
      set s := Finset.univ.filter (fun j => 0 < d j) with hs
      have hsne : s.Nonempty :=
        ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
      obtain ⟨j₁, hj₁s, hj₁max⟩ := Finset.exists_max_image s
        (fun j => (c j - B * phi j) / d j) hsne
      have hj₁ : 0 < d j₁ := (Finset.mem_filter.mp hj₁s).2
      refine ⟨(c j₁ - B * phi j₁) / d j₁, fun k => ?_⟩
      rcases lt_trichotomy (d k) 0 with hk | hk | hk
      · exact absurd ⟨k, hk⟩ hneg
      · rw [hk, mul_zero, sub_zero]
        exact hzero k hk
      · have hks : k ∈ s :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        have hle := hj₁max k hks
        rw [div_le_iff₀ hk] at hle
        linarith
    · -- All cells have d k = 0; beta = 0.
      refine ⟨0, fun k => ?_⟩
      have hk : d k = 0 := by
        rcases lt_trichotomy (d k) 0 with h | h | h
        · exact absurd ⟨k, h⟩ hneg
        · exact h
        · exact absurd ⟨k, h⟩ hpos
      rw [hk, mul_zero, sub_zero]
      exact hzero k hk

/-- Literal absolute-value form of the pair defect bound:
|d j| * (c i - B * phi i) + |d i| * (c j - B * phi j) ≤ 0
for every straddling pair, plus the zero-cell bound, yields a
beta certificate. -/
theorem exists_certificate_of_abs_pair_and_zero_bounds
    {ι : Type*} [Fintype ι] (phi d c : ι → ℝ) (B : ℝ)
    (hzero : ∀ i, d i = 0 → c i ≤ B * phi i)
    (hpair : ∀ i j, d i < 0 → 0 < d j →
      |d j| * (c i - B * phi i) + |d i| * (c j - B * phi j) ≤ 0) :
    ∃ beta, ∀ k, c k - beta * d k ≤ B * phi k := by
  apply exists_certificate_of_pair_and_zero_bounds phi d c B hzero
  intro i j hi hj
  have h := hpair i j hi hj
  rw [abs_of_pos hj, abs_of_neg hi] at h
  linarith

/-- Full characterization: a beta certificate exists iff every
straddling pair satisfies the pair defect bound (landed form) and
every zero cell satisfies c i ≤ B * phi i.  Necessity is the landed
DualBetaCertificate direction, reproved inline so this file is
self-contained; sufficiency is the theorem above. -/
theorem exists_certificate_iff_pair_and_zero_bounds
    {ι : Type*} [Fintype ι] (phi d c : ι → ℝ) (B : ℝ) :
    (∃ beta, ∀ k, c k - beta * d k ≤ B * phi k) ↔
    (∀ i j, d i < 0 → 0 < d j →
      d j * c i + (-d i) * c j
        ≤ B * (d j * phi i + (-d i) * phi j)) ∧
    (∀ i, d i = 0 → c i ≤ B * phi i) := by
  constructor
  · rintro ⟨beta, hcert⟩
    constructor
    · intro i j hi hj
      have h1 := mul_le_mul_of_nonneg_left (hcert i) (le_of_lt hj)
      have h2 := mul_le_mul_of_nonneg_left (hcert j)
        (by linarith : (0 : ℝ) ≤ -d i)
      nlinarith [h1, h2]
    · intro i hi
      have h := hcert i
      rw [hi, mul_zero, sub_zero] at h
      exact h
  · rintro ⟨hpair, hzero⟩
    exact exists_certificate_of_pair_and_zero_bounds
      phi d c B hzero hpair

#print axioms exists_certificate_of_pair_and_zero_bounds
#print axioms exists_certificate_of_abs_pair_and_zero_bounds
#print axioms exists_certificate_iff_pair_and_zero_bounds

end FarkasBetaCertificate
