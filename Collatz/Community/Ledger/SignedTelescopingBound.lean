import Mathlib
import Collatz.Community.Ledger.KernelTelescoping

/-!
Signed telescoping negpart/pospart bound (lean-2a77c0129753,
thinking-f n-88d730560b; companion to ReferenceOptimalityFloors
absolute bounds, not a duplicate).  Exact centre-plus-heterogeneity
identity, then centre - sum negparts <= total <= centre + sum
posparts, plus componentwise and sup analogues.  No stochasticity
hypotheses on `mu`, `B`, or `R`.
-/

namespace SignedTelescopingBound

open Finset Matrix

noncomputable def hetVec {n : ℕ}
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ)
    (m k : ℕ) : Fin n → ℝ :=
  (B ^ (m - 1 - k) * (B - R) * R ^ k) *ᵥ f

noncomputable def het {n : ℕ} (mu : Fin n → ℝ)
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ)
    (m k : ℕ) : ℝ :=
  mu ⬝ᵥ hetVec B R f m k

theorem pow_mulVec_eq {n : ℕ}
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (m : ℕ) :
    (B ^ m) *ᵥ f = (R ^ m) *ᵥ f
      + ∑ k ∈ range m, hetVec B R f m k := by
  have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M *ᵥ f)
    (KernelTelescoping.pow_sub_pow_eq_sum R B m)
  simp only [Matrix.sub_mulVec, Matrix.sum_mulVec] at h2
  have h3 : (B ^ m) *ᵥ f = (R ^ m) *ᵥ f
      + ∑ k ∈ range m,
          (B ^ (m - 1 - k) * (B - R) * R ^ k) *ᵥ f := by
    rw [sub_eq_iff_eq_add.mp h2, add_comm]
  exact h3

theorem dot_add {n : ℕ} (mu x y : Fin n → ℝ) :
    mu ⬝ᵥ (x + y) = mu ⬝ᵥ x + mu ⬝ᵥ y := by
  simp [dotProduct, mul_add, Finset.sum_add_distrib]

theorem dot_sum {n : ℕ} (mu : Fin n → ℝ)
    (v : ℕ → Fin n → ℝ) (m : ℕ) :
    mu ⬝ᵥ (∑ k ∈ range m, v k)
      = ∑ k ∈ range m, mu ⬝ᵥ v k := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem mu_pow_eq_centre_add_het {n : ℕ} (mu : Fin n → ℝ)
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (m : ℕ) :
    mu ⬝ᵥ ((B ^ m) *ᵥ f)
      = mu ⬝ᵥ ((R ^ m) *ᵥ f)
        + ∑ k ∈ range m, het mu B R f m k := by
  rw [pow_mulVec_eq B R f m, dot_add, dot_sum]
  rfl

theorem negpart_le {x : ℝ} : -max (-x) 0 ≤ x := by
  have h := le_max_left (-x) (0 : ℝ)
  linarith

theorem le_pospart {x : ℝ} : x ≤ max x 0 :=
  le_max_left x 0

/-- Signed law bound: centre minus negparts to centre plus
posparts. -/
theorem centre_sub_negpart_le_mu_pow_le {n : ℕ} (mu : Fin n → ℝ)
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (m : ℕ) :
    mu ⬝ᵥ ((R ^ m) *ᵥ f)
        - ∑ k ∈ range m, max (-het mu B R f m k) 0
      ≤ mu ⬝ᵥ ((B ^ m) *ᵥ f)
    ∧ mu ⬝ᵥ ((B ^ m) *ᵥ f)
      ≤ mu ⬝ᵥ ((R ^ m) *ᵥ f)
        + ∑ k ∈ range m, max (het mu B R f m k) 0 := by
  rw [mu_pow_eq_centre_add_het mu B R f m]
  constructor
  · have h : ∑ k ∈ range m, -max (-het mu B R f m k) 0
        ≤ ∑ k ∈ range m, het mu B R f m k :=
      Finset.sum_le_sum fun k _ => negpart_le
    rw [Finset.sum_neg_distrib] at h
    linarith
  · have h : ∑ k ∈ range m, het mu B R f m k
        ≤ ∑ k ∈ range m, max (het mu B R f m k) 0 :=
      Finset.sum_le_sum fun k _ => le_pospart
    linarith

/-- Componentwise signed bound for the sup analogue. -/
theorem componentwise_centre_sub_negpart_le {n : ℕ}
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (m : ℕ)
    (i : Fin n) :
    ((R ^ m) *ᵥ f) i
        - ∑ k ∈ range m, max (-hetVec B R f m k i) 0
      ≤ ((B ^ m) *ᵥ f) i
    ∧ ((B ^ m) *ᵥ f) i
      ≤ ((R ^ m) *ᵥ f) i
        + ∑ k ∈ range m, max (hetVec B R f m k i) 0 := by
  have hi := congrFun (pow_mulVec_eq B R f m) i
  simp only [Pi.add_apply, Finset.sum_apply] at hi
  rw [hi]
  constructor
  · have h : ∑ k ∈ range m, -max (-hetVec B R f m k i) 0
        ≤ ∑ k ∈ range m, hetVec B R f m k i :=
      Finset.sum_le_sum fun k _ => negpart_le
    rw [Finset.sum_neg_distrib] at h
    linarith
  · have h : ∑ k ∈ range m, hetVec B R f m k i
        ≤ ∑ k ∈ range m, max (hetVec B R f m k i) 0 :=
      Finset.sum_le_sum fun k _ => le_pospart
    linarith

/-- Sup analogue, upper side. -/
theorem iSup_pow_le {n : ℕ} [Nonempty (Fin n)]
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (m : ℕ) :
    (⨆ i, ((B ^ m) *ᵥ f) i)
      ≤ (⨆ i, ((R ^ m) *ᵥ f) i)
        + ∑ k ∈ range m, ⨆ i, max (hetVec B R f m k i) 0 := by
  apply ciSup_le
  intro i
  refine le_trans
    (componentwise_centre_sub_negpart_le B R f m i).2 ?_
  apply add_le_add
  · exact le_ciSup (Set.Finite.bddAbove
      (Set.finite_range (fun i : Fin n => ((R ^ m) *ᵥ f) i))) i
  · apply Finset.sum_le_sum
    intro k _
    exact le_ciSup (Set.Finite.bddAbove
      (Set.finite_range
        (fun i : Fin n => max (hetVec B R f m k i) 0))) i

/-- Sup analogue, lower side. -/
theorem iSup_centre_sub_negpart_le {n : ℕ} [Nonempty (Fin n)]
    (B R : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (m : ℕ) :
    (⨆ i, ((R ^ m) *ᵥ f) i)
        - ∑ k ∈ range m, ⨆ i, max (-hetVec B R f m k i) 0
      ≤ ⨆ i, ((B ^ m) *ᵥ f) i := by
  have h : (⨆ i, ((R ^ m) *ᵥ f) i)
      ≤ (⨆ i, ((B ^ m) *ᵥ f) i)
        + ∑ k ∈ range m, ⨆ i, max (-hetVec B R f m k i) 0 := by
    apply ciSup_le
    intro i
    have hcomp :=
      (componentwise_centre_sub_negpart_le B R f m i).1
    have hB : ((B ^ m) *ᵥ f) i ≤ ⨆ i, ((B ^ m) *ᵥ f) i :=
      le_ciSup (Set.Finite.bddAbove
        (Set.finite_range (fun i : Fin n => ((B ^ m) *ᵥ f) i))) i
    have hneg : ∑ k ∈ range m, max (-hetVec B R f m k i) 0
        ≤ ∑ k ∈ range m, ⨆ i, max (-hetVec B R f m k i) 0 := by
      apply Finset.sum_le_sum
      intro k _
      exact le_ciSup (Set.Finite.bddAbove
        (Set.finite_range
          (fun i : Fin n => max (-hetVec B R f m k i) 0))) i
    linarith
  linarith

#print axioms centre_sub_negpart_le_mu_pow_le
#print axioms componentwise_centre_sub_negpart_le
#print axioms iSup_pow_le
#print axioms iSup_centre_sub_negpart_le

end SignedTelescopingBound
