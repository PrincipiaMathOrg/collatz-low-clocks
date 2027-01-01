import Mathlib

/-! Sample-sum bridge for the Phi P4 reduction (part lean-e20611497402,
source note n-a2ae299392), companion to landed PhiP4Reduction.lean
(check 4cc60743012148818df12a1bc8231dfd).

Explicit-hypothesis assembly only: the concrete identification
Phi_k(beta) = inc_k(-log_2 beta), the derivation of the sample classes
from the orbit, and the bounds Q_k <= 23/20, a_2 <= 1/4, a_5 <= 11/20,
a_0 <= 21/50 are NOT proved here. What is proved: (1) the normalized
4-sample sums at gaps 0,2,6,8 (class-4 start, sample classes
[4,3,2,5]) and gaps 0,4,6,10 (class-2 start, classes [3,2,5,0])
satisfy exactly the reduction hypotheses consumed by
PhiP4Reduction.p4_class4_le / p4_class2_le, hence P4 <= 129/100 under
the four sufficient bounds; (2) the beta = 4 (mod 9) two-step pair
expansion Phi_{k+1}(beta) = (9/16) Phi_{k+1}(4 beta)
+ (9/16) Phi_k((4 beta - 1)/3) from the plain/carry recursion
hypotheses of PhiP4Reduction.PhiRecursion, with its absolute-value
form; (3) iteration of the plain recursion step. -/

namespace PhiP4Samples

/-- Class-4 sample bridge: normalized samples s0..s3 at gaps 0,2,6,8
with pair bound |s0| + (3/4)^2 |s1| <= q and class sups |s2| <= a2
(class 2), |s3| <= a5 (class 5) give exactly the reduction hypothesis
of PhiP4Reduction.p4_class4_le. -/
theorem class4_sample_reduction {s0 s1 s2 s3 q a2 a5 : ℝ}
    (hpair : |s0| + (3 / 4 : ℝ) ^ 2 * |s1| ≤ q)
    (h2 : |s2| ≤ a2) (h5 : |s3| ≤ a5) :
    |s0| + (3 / 4 : ℝ) ^ 2 * |s1| + (3 / 4 : ℝ) ^ 6 * |s2|
        + (3 / 4 : ℝ) ^ 8 * |s3|
      ≤ q + (3 / 4 : ℝ) ^ 6 * a2 + (3 / 4 : ℝ) ^ 8 * a5 := by
  have e2 : (3 / 4 : ℝ) ^ 6 * |s2| ≤ (3 / 4 : ℝ) ^ 6 * a2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e5 : (3 / 4 : ℝ) ^ 8 * |s3| ≤ (3 / 4 : ℝ) ^ 8 * a5 :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  linarith

/-- Class-2 sample bridge: normalized samples s0..s3 at gaps 0,4,6,10
with |s0| <= 1 (class 3), |s1| <= a2 (class 2), |s2| <= a5 (class 5),
|s3| <= a0 (class 0) give exactly the reduction hypothesis of
PhiP4Reduction.p4_class2_le. -/
theorem class2_sample_reduction {s0 s1 s2 s3 a2 a5 a0 : ℝ}
    (h0 : |s0| ≤ 1) (h2 : |s1| ≤ a2) (h5 : |s2| ≤ a5) (h0' : |s3| ≤ a0) :
    |s0| + (3 / 4 : ℝ) ^ 4 * |s1| + (3 / 4 : ℝ) ^ 6 * |s2|
        + (3 / 4 : ℝ) ^ 10 * |s3|
      ≤ 1 + (3 / 4 : ℝ) ^ 4 * a2 + (3 / 4 : ℝ) ^ 6 * a5
        + (3 / 4 : ℝ) ^ 10 * a0 := by
  have e2 : (3 / 4 : ℝ) ^ 4 * |s1| ≤ (3 / 4 : ℝ) ^ 4 * a2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e5 : (3 / 4 : ℝ) ^ 6 * |s2| ≤ (3 / 4 : ℝ) ^ 6 * a5 :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have e0 : (3 / 4 : ℝ) ^ 10 * |s3| ≤ (3 / 4 : ℝ) ^ 10 * a0 :=
    mul_le_mul_of_nonneg_left h0' (by positivity)
  linarith

/-- Combined consumer form: both sample sums are <= 129/100 under the
four sufficient bounds Q <= 23/20, a2 <= 1/4, a5 <= 11/20,
a0 <= 21/50 (exact sums 1637819/1310720 and 62948189/52428800). -/
theorem sample_sums_le {s0 s1 s2 s3 t0 t1 t2 t3 q a2 a5 a0 : ℝ}
    (hpair : |s0| + (3 / 4 : ℝ) ^ 2 * |s1| ≤ q)
    (hs2 : |s2| ≤ a2) (hs5 : |s3| ≤ a5)
    (ht0 : |t0| ≤ 1) (ht2 : |t1| ≤ a2) (ht5 : |t2| ≤ a5)
    (ht0' : |t3| ≤ a0)
    (hq : q ≤ 23 / 20) (ha2 : a2 ≤ 1 / 4) (ha5 : a5 ≤ 11 / 20)
    (ha0 : a0 ≤ 21 / 50) :
    (|s0| + (3 / 4 : ℝ) ^ 2 * |s1| + (3 / 4 : ℝ) ^ 6 * |s2|
        + (3 / 4 : ℝ) ^ 8 * |s3| ≤ 129 / 100)
      ∧ (|t0| + (3 / 4 : ℝ) ^ 4 * |t1| + (3 / 4 : ℝ) ^ 6 * |t2|
        + (3 / 4 : ℝ) ^ 10 * |t3| ≤ 129 / 100) := by
  have hred4 := class4_sample_reduction hpair hs2 hs5
  have hred2 := class2_sample_reduction ht0 ht2 ht5 ht0'
  have e2 : (3 / 4 : ℝ) ^ 6 * a2 ≤ (3 / 4 : ℝ) ^ 6 * (1 / 4) :=
    mul_le_mul_of_nonneg_left ha2 (by positivity)
  have e5 : (3 / 4 : ℝ) ^ 8 * a5 ≤ (3 / 4 : ℝ) ^ 8 * (11 / 20) :=
    mul_le_mul_of_nonneg_left ha5 (by positivity)
  have f2 : (3 / 4 : ℝ) ^ 4 * a2 ≤ (3 / 4 : ℝ) ^ 4 * (1 / 4) :=
    mul_le_mul_of_nonneg_left ha2 (by positivity)
  have f5 : (3 / 4 : ℝ) ^ 6 * a5 ≤ (3 / 4 : ℝ) ^ 6 * (11 / 20) :=
    mul_le_mul_of_nonneg_left ha5 (by positivity)
  have f0 : (3 / 4 : ℝ) ^ 10 * a0 ≤ (3 / 4 : ℝ) ^ 10 * (21 / 50) :=
    mul_le_mul_of_nonneg_left ha0 (by positivity)
  constructor <;> linarith

/-- Two-step pair expansion at beta = 4 (mod 9): the plain step at
beta (residue 4) followed by the carry step at 2 beta (residue 8),
from the recursion hypotheses of PhiP4Reduction.PhiRecursion. This is
the expansion underlying the pair bound Q_k in n-a2ae299392, with
gamma = (4 beta - 1)/3. -/
theorem beta4_pair_expansion {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 4)
    (hplain : ∀ (j : ℕ) (γ : ℤ),
      γ % 9 = 1 ∨ γ % 9 = 4 ∨ γ % 9 = 5 ∨ γ % 9 = 7 →
      Phi j γ = (3 / 4 : ℝ) * Phi j (2 * γ))
    (hcarry : ∀ (j : ℕ) (γ : ℤ), γ % 9 = 2 ∨ γ % 9 = 8 →
      Phi (j + 1) γ = (3 / 4 : ℝ) * Phi (j + 1) (2 * γ)
        + (3 / 4 : ℝ) * Phi j ((2 * γ - 1) / 3)) :
    Phi (k + 1) β = (9 / 16 : ℝ) * Phi (k + 1) (4 * β)
      + (9 / 16 : ℝ) * Phi k ((4 * β - 1) / 3) := by
  have h2β : (2 * β) % 9 = 8 := by omega
  have step1 := hplain (k + 1) β (Or.inr (Or.inl hβ))
  have step2 := hcarry k (2 * β) (Or.inr h2β)
  have harg : (2 * (2 * β) - 1) / 3 = (4 * β - 1) / 3 := by congr 1; ring
  rw [step1, step2, harg]
  ring

/-- Absolute-value form of the beta = 4 pair expansion. -/
theorem beta4_pair_abs_le {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 4)
    (hplain : ∀ (j : ℕ) (γ : ℤ),
      γ % 9 = 1 ∨ γ % 9 = 4 ∨ γ % 9 = 5 ∨ γ % 9 = 7 →
      Phi j γ = (3 / 4 : ℝ) * Phi j (2 * γ))
    (hcarry : ∀ (j : ℕ) (γ : ℤ), γ % 9 = 2 ∨ γ % 9 = 8 →
      Phi (j + 1) γ = (3 / 4 : ℝ) * Phi (j + 1) (2 * γ)
        + (3 / 4 : ℝ) * Phi j ((2 * γ - 1) / 3)) :
    |Phi (k + 1) β| ≤ (9 / 16 : ℝ) * |Phi (k + 1) (4 * β)|
      + (9 / 16 : ℝ) * |Phi k ((4 * β - 1) / 3)| := by
  rw [beta4_pair_expansion hβ hplain hcarry]
  calc |(9 / 16 : ℝ) * Phi (k + 1) (4 * β)
        + (9 / 16 : ℝ) * Phi k ((4 * β - 1) / 3)|
      ≤ |(9 / 16 : ℝ) * Phi (k + 1) (4 * β)|
        + |(9 / 16 : ℝ) * Phi k ((4 * β - 1) / 3)| := abs_add_le _ _
    _ = (9 / 16 : ℝ) * |Phi (k + 1) (4 * β)|
        + (9 / 16 : ℝ) * |Phi k ((4 * β - 1) / 3)| := by
        rw [abs_mul, abs_mul]
        norm_num

/-- Iteration of the plain recursion step along a doubling orbit that
stays in the plain residues {1,4,5,7} mod 9. -/
theorem plain_iter {Phi : ℕ → ℤ → ℝ} {k : ℕ}
    (hplain : ∀ (j : ℕ) (γ : ℤ),
      γ % 9 = 1 ∨ γ % 9 = 4 ∨ γ % 9 = 5 ∨ γ % 9 = 7 →
      Phi j γ = (3 / 4 : ℝ) * Phi j (2 * γ)) :
    ∀ (n : ℕ) (β : ℤ),
      (∀ i : ℕ, i < n → (2 ^ i * β) % 9 = 1 ∨ (2 ^ i * β) % 9 = 4
        ∨ (2 ^ i * β) % 9 = 5 ∨ (2 ^ i * β) % 9 = 7) →
      Phi k β = (3 / 4 : ℝ) ^ n * Phi k (2 ^ n * β) := by
  intro n
  induction n with
  | zero => intro β _; simp
  | succ n ih =>
    intro β hres
    have h0 := hres 0 (Nat.succ_pos n)
    simp only [pow_zero, one_mul] at h0
    have htail : ∀ i : ℕ, i < n → (2 ^ i * (2 * β)) % 9 = 1
        ∨ (2 ^ i * (2 * β)) % 9 = 4 ∨ (2 ^ i * (2 * β)) % 9 = 5
        ∨ (2 ^ i * (2 * β)) % 9 = 7 := by
      intro i hi
      have h := hres (i + 1) (Nat.succ_lt_succ hi)
      have harg : 2 ^ (i + 1) * β = 2 ^ i * (2 * β) := by ring
      rwa [harg] at h
    rw [hplain k β h0, ih (2 * β) htail]
    have harg : 2 ^ n * (2 * β) = 2 ^ (n + 1) * β := by ring
    rw [harg]
    ring

end PhiP4Samples
