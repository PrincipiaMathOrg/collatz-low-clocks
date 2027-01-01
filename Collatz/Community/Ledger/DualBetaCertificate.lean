import Mathlib

/-!
Abstract dual beta-slope certificate for gamma-cap defect
(lean-1046a59c404b, source thinking-d n-60ada77575).

Finite cells with phi, d, c : ι → ℝ and constants B, beta.
(a) Sufficiency: a pointwise certificate c i - beta * d i <=
B * phi i implies every nonnegative law mu with mu(d) = 0
satisfies mu(c) <= B * mu(phi).
(b) Necessity: a violated straddling-pair defect bound
(d i < 0 < d j, weights d j and -d i, which annihilate d)
or a violated zero cell (d i = 0, c i > B * phi i) rules out
every beta certificate.  No census constants; identification
with gamma-cap cells is the consumer's explicit hypothesis.
Companion to landed GammaCancellationMixing.
-/

namespace DualBetaCertificate

open Finset

/-- (a) Sufficiency of the beta certificate. -/
theorem mu_c_le_of_certificate {ι : Type*} [Fintype ι]
    (phi d c mu : ι → ℝ) (B beta : ℝ)
    (hcert : ∀ i, c i - beta * d i ≤ B * phi i)
    (hmu : ∀ i, 0 ≤ mu i)
    (hmud : ∑ i, mu i * d i = 0) :
    ∑ i, mu i * c i ≤ B * ∑ i, mu i * phi i := by
  have hsum : ∑ i, mu i * (c i - beta * d i)
      ≤ ∑ i, mu i * (B * phi i) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hcert i) (hmu i)
  have hleft : ∑ i, mu i * (c i - beta * d i)
      = ∑ i, mu i * c i - beta * ∑ i, mu i * d i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright : ∑ i, mu i * (B * phi i)
      = B * ∑ i, mu i * phi i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hleft, hright, hmud, mul_zero, sub_zero] at hsum
  exact hsum

/-- (b1) Pair necessity: if d i < 0 < d j and the pair defect
bound with weights d j, -d i is violated, no beta certificate
exists.  The beta terms cancel in the weighted sum. -/
theorem no_certificate_of_pair_violation {ι : Type*}
    (phi d c : ι → ℝ) (B : ℝ) (i j : ι)
    (hdi : d i < 0) (hdj : 0 < d j)
    (hviol : B * (d j * phi i + (-d i) * phi j)
      < d j * c i + (-d i) * c j) :
    ¬ ∃ beta, ∀ k, c k - beta * d k ≤ B * phi k := by
  rintro ⟨beta, hcert⟩
  have hi := mul_le_mul_of_nonneg_left (hcert i) (le_of_lt hdj)
  have hj := mul_le_mul_of_nonneg_left (hcert j)
    (by linarith : (0 : ℝ) ≤ -d i)
  -- hi : d j * (c i - beta * d i) <= d j * (B * phi i)
  -- hj : -d i * (c j - beta * d j) <= -d i * (B * phi j)
  nlinarith [hi, hj, hviol]

/-- (b2) Zero-cell necessity: if d i = 0 and c i > B * phi i,
no beta certificate exists. -/
theorem no_certificate_of_zero_cell_violation {ι : Type*}
    (phi d c : ι → ℝ) (B : ℝ) (i : ι)
    (hdi : d i = 0) (hviol : B * phi i < c i) :
    ¬ ∃ beta, ∀ k, c k - beta * d k ≤ B * phi k := by
  rintro ⟨beta, hcert⟩
  have hi := hcert i
  rw [hdi, mul_zero, sub_zero] at hi
  linarith

/-- Contrapositive package: if a beta certificate exists then
every straddling pair satisfies the pair defect bound and
every zero cell satisfies c i <= B * phi i. -/
theorem pair_and_zero_bounds_of_certificate {ι : Type*}
    (phi d c : ι → ℝ) (B beta : ℝ)
    (hcert : ∀ k, c k - beta * d k ≤ B * phi k) :
    (∀ i j, d i < 0 → 0 < d j →
      d j * c i + (-d i) * c j
        ≤ B * (d j * phi i + (-d i) * phi j)) ∧
    (∀ i, d i = 0 → c i ≤ B * phi i) := by
  constructor
  · intro i j hdi hdj
    by_contra h
    push_neg at h
    exact no_certificate_of_pair_violation phi d c B i j hdi hdj h
      ⟨beta, hcert⟩
  · intro i hdi
    by_contra h
    push_neg at h
    exact no_certificate_of_zero_cell_violation phi d c B i hdi h
      ⟨beta, hcert⟩

#print axioms mu_c_le_of_certificate
#print axioms no_certificate_of_pair_violation
#print axioms no_certificate_of_zero_cell_violation
#print axioms pair_and_zero_bounds_of_certificate

end DualBetaCertificate
