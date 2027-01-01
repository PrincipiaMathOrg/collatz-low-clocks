import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumBinomial

/-!
# B17 slope tests: binomial row sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential and
single-level binomial algebra of arbitrary nonnegative weights
over each arm phase in a horizon window.  Here are the
row-sum identities: summing `Nat.choose (f L) k` over all
levels `k ≤ M` recovers `2 ^ f L` once `M` reaches the weight,
partial rows are dominated by the full row and monotone in
`M`, the double sum swaps, the `a ^ k`-weighted row recovers
`(1 + a) ^ f L`, the trinomial revision identity, level symmetry,
and the sum of squared binomial coefficients.  Weight `f`,
bound `M`, level `k` and base `a` are arbitrary; this is not
another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: full binomial row over a phase is the power sum. -/
theorem sum_range_choose_row_eq_pow_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), 2 ^ (f L) := by
  apply Finset.sum_congr rfl
  intro L hL
  have hLM : f L ≤ M := h L hL
  have hsub : (∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) =
      ∑ k ∈ Finset.range (f L + 1), Nat.choose (f L) k := by
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hsub]
  exact Nat.sum_range_choose (f L)

/-- Generic: partial binomial row is dominated by the power sum. -/
theorem sum_range_choose_row_le_pow_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), 2 ^ (f L) := by
  apply Finset.sum_le_sum
  intro L _
  have hle : (∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤
      ∑ k ∈ Finset.range (max M (f L) + 1), Nat.choose (f L) k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      have : M ≤ max M (f L) := le_max_left _ _
      omega
    · intro k _ _
      exact Nat.zero_le _
  have heq : (∑ k ∈ Finset.range (max M (f L) + 1),
        Nat.choose (f L) k) = 2 ^ (f L) := by
    have hsub : (∑ k ∈ Finset.range (max M (f L) + 1),
          Nat.choose (f L) k) =
        ∑ k ∈ Finset.range (f L + 1), Nat.choose (f L) k := by
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_range] at hk ⊢
        have : f L ≤ max M (f L) := le_max_right _ _
        omega
      · intro k _ hk
        simp only [Finset.mem_range, not_lt] at hk
        exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hsub]
    exact Nat.sum_range_choose (f L)
  omega

/-- Generic: the phase/level double sum swaps. -/
theorem sum_range_choose_row_swap_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ} :
    (∑ k ∈ Finset.range (M + 1),
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.choose (f L) k) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k :=
  Finset.sum_comm

/-- Generic: swapped full row is the power sum. -/
theorem sum_range_choose_row_swap_eq_pow_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M) :
    (∑ k ∈ Finset.range (M + 1),
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.choose (f L) k) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), 2 ^ (f L) := by
  rw [sum_range_choose_row_swap_filter_Ioc]
  exact sum_range_choose_row_eq_pow_filter_Ioc h

/-- Generic: partial rows are monotone in the level bound. -/
theorem sum_range_choose_row_mono_filter_Ioc
    {p : ℕ → Prop} {J K M N : ℕ} {f : ℕ → ℕ} (hMN : M ≤ N) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ k ∈ Finset.range (N + 1), Nat.choose (f L) k := by
  apply Finset.sum_le_sum
  intro L _
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  · intro k _ _
    exact Nat.zero_le _

/-- Generic: weighted full row is the shifted power sum. -/
theorem sum_range_choose_weighted_row_eq_pow_filter_Ioc
    {p : ℕ → Prop} {J K M a : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k * a ^ k) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (1 + a) ^ (f L) := by
  apply Finset.sum_congr rfl
  intro L hL
  have hLM : f L ≤ M := h L hL
  have hsub : (∑ k ∈ Finset.range (M + 1),
        Nat.choose (f L) k * a ^ k) =
      ∑ k ∈ Finset.range (f L + 1), Nat.choose (f L) k * a ^ k := by
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_mul _
  rw [hsub, add_comm (1 : ℕ) a, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  simp only [one_pow, mul_one]
  exact mul_comm _ _

/-- Generic: trinomial revision identity summed over a phase. -/
theorem sum_choose_mul_choose_filter_Ioc
    {p : ℕ → Prop} {J K k s : ℕ} {f : ℕ → ℕ} (h : s ≤ k) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) k * Nat.choose k s) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) s * Nat.choose (f L - s) (k - s) := by
  apply Finset.sum_congr rfl
  intro L _
  exact Nat.choose_mul h

/-- Generic: level symmetry summed over a phase. -/
theorem sum_choose_symm_filter_Ioc
    {p : ℕ → Prop} {J K k : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), k ≤ f L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) k) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) (f L - k) := by
  apply Finset.sum_congr rfl
  intro L hL
  exact (Nat.choose_symm (h L hL)).symm

/-- Generic: squared binomial row over a phase. -/
theorem sum_range_choose_sq_row_eq_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ k ∈ Finset.range (M + 1), (Nat.choose (f L) k) ^ 2) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (2 * f L) (f L) := by
  apply Finset.sum_congr rfl
  intro L hL
  have hLM : f L ≤ M := h L hL
  have hsub : (∑ k ∈ Finset.range (M + 1),
        (Nat.choose (f L) k) ^ 2) =
      ∑ k ∈ Finset.range (f L + 1), (Nat.choose (f L) k) ^ 2 := by
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [hsub]
  exact Nat.sum_range_choose_sq (f L)


/-- sum_range_choose_row_eq_pow_arm1_Ioc. -/
theorem sum_range_choose_row_eq_pow_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_eq_pow_filter_Ioc h

/-- sum_range_choose_row_le_pow_arm1_Ioc. -/
theorem sum_range_choose_row_le_pow_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_le_pow_filter_Ioc

/-- sum_range_choose_row_swap_arm1_Ioc. -/
theorem sum_range_choose_row_swap_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k :=
  sum_range_choose_row_swap_filter_Ioc

/-- sum_range_choose_row_swap_eq_pow_arm1_Ioc. -/
theorem sum_range_choose_row_swap_eq_pow_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_swap_eq_pow_filter_Ioc h

/-- sum_range_choose_row_mono_arm1_Ioc. -/
theorem sum_range_choose_row_mono_arm1_Ioc {r J K M N : ℕ} {f : ℕ → ℕ} (hMN : M ≤ N) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (N + 1), Nat.choose (f L) k :=
  sum_range_choose_row_mono_filter_Ioc hMN

/-- sum_range_choose_weighted_row_eq_pow_arm1_Ioc. -/
theorem sum_range_choose_weighted_row_eq_pow_arm1_Ioc {r J K M a : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k * a ^ k) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_range_choose_weighted_row_eq_pow_filter_Ioc h

/-- sum_choose_mul_choose_arm1_Ioc. -/
theorem sum_choose_mul_choose_arm1_Ioc {r J K k s : ℕ} {f : ℕ → ℕ} (h : s ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * Nat.choose k s) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) s * Nat.choose (f L - s) (k - s) :=
  sum_choose_mul_choose_filter_Ioc h

/-- sum_choose_symm_arm1_Ioc. -/
theorem sum_choose_symm_arm1_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L - k) :=
  sum_choose_symm_filter_Ioc h

/-- sum_range_choose_sq_row_eq_arm1_Ioc. -/
theorem sum_range_choose_sq_row_eq_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), (Nat.choose (f L) k) ^ 2) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (2 * f L) (f L) :=
  sum_range_choose_sq_row_eq_filter_Ioc h

/-- sum_range_choose_row_eq_pow_arm2_Ioc. -/
theorem sum_range_choose_row_eq_pow_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_eq_pow_filter_Ioc h

/-- sum_range_choose_row_le_pow_arm2_Ioc. -/
theorem sum_range_choose_row_le_pow_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_le_pow_filter_Ioc

/-- sum_range_choose_row_swap_arm2_Ioc. -/
theorem sum_range_choose_row_swap_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k :=
  sum_range_choose_row_swap_filter_Ioc

/-- sum_range_choose_row_swap_eq_pow_arm2_Ioc. -/
theorem sum_range_choose_row_swap_eq_pow_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_swap_eq_pow_filter_Ioc h

/-- sum_range_choose_row_mono_arm2_Ioc. -/
theorem sum_range_choose_row_mono_arm2_Ioc {r J K M N : ℕ} {f : ℕ → ℕ} (hMN : M ≤ N) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (N + 1), Nat.choose (f L) k :=
  sum_range_choose_row_mono_filter_Ioc hMN

/-- sum_range_choose_weighted_row_eq_pow_arm2_Ioc. -/
theorem sum_range_choose_weighted_row_eq_pow_arm2_Ioc {r J K M a : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k * a ^ k) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_range_choose_weighted_row_eq_pow_filter_Ioc h

/-- sum_choose_mul_choose_arm2_Ioc. -/
theorem sum_choose_mul_choose_arm2_Ioc {r J K k s : ℕ} {f : ℕ → ℕ} (h : s ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * Nat.choose k s) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) s * Nat.choose (f L - s) (k - s) :=
  sum_choose_mul_choose_filter_Ioc h

/-- sum_choose_symm_arm2_Ioc. -/
theorem sum_choose_symm_arm2_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L - k) :=
  sum_choose_symm_filter_Ioc h

/-- sum_range_choose_sq_row_eq_arm2_Ioc. -/
theorem sum_range_choose_sq_row_eq_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), (Nat.choose (f L) k) ^ 2) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (2 * f L) (f L) :=
  sum_range_choose_sq_row_eq_filter_Ioc h

/-- sum_range_choose_row_eq_pow_either_Ioc. -/
theorem sum_range_choose_row_eq_pow_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_eq_pow_filter_Ioc h

/-- sum_range_choose_row_le_pow_either_Ioc. -/
theorem sum_range_choose_row_le_pow_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_le_pow_filter_Ioc

/-- sum_range_choose_row_swap_either_Ioc. -/
theorem sum_range_choose_row_swap_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k :=
  sum_range_choose_row_swap_filter_Ioc

/-- sum_range_choose_row_swap_eq_pow_either_Ioc. -/
theorem sum_range_choose_row_swap_eq_pow_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_swap_eq_pow_filter_Ioc h

/-- sum_range_choose_row_mono_either_Ioc. -/
theorem sum_range_choose_row_mono_either_Ioc {r J K M N : ℕ} {f : ℕ → ℕ} (hMN : M ≤ N) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (N + 1), Nat.choose (f L) k :=
  sum_range_choose_row_mono_filter_Ioc hMN

/-- sum_range_choose_weighted_row_eq_pow_either_Ioc. -/
theorem sum_range_choose_weighted_row_eq_pow_either_Ioc {r J K M a : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k * a ^ k) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_range_choose_weighted_row_eq_pow_filter_Ioc h

/-- sum_choose_mul_choose_either_Ioc. -/
theorem sum_choose_mul_choose_either_Ioc {r J K k s : ℕ} {f : ℕ → ℕ} (h : s ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * Nat.choose k s) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) s * Nat.choose (f L - s) (k - s) :=
  sum_choose_mul_choose_filter_Ioc h

/-- sum_choose_symm_either_Ioc. -/
theorem sum_choose_symm_either_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L - k) :=
  sum_choose_symm_filter_Ioc h

/-- sum_range_choose_sq_row_eq_either_Ioc. -/
theorem sum_range_choose_sq_row_eq_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), (Nat.choose (f L) k) ^ 2) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (2 * f L) (f L) :=
  sum_range_choose_sq_row_eq_filter_Ioc h

/-- sum_range_choose_row_eq_pow_both_Ioc. -/
theorem sum_range_choose_row_eq_pow_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_eq_pow_filter_Ioc h

/-- sum_range_choose_row_le_pow_both_Ioc. -/
theorem sum_range_choose_row_le_pow_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_le_pow_filter_Ioc

/-- sum_range_choose_row_swap_both_Ioc. -/
theorem sum_range_choose_row_swap_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k :=
  sum_range_choose_row_swap_filter_Ioc

/-- sum_range_choose_row_swap_eq_pow_both_Ioc. -/
theorem sum_range_choose_row_swap_eq_pow_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_swap_eq_pow_filter_Ioc h

/-- sum_range_choose_row_mono_both_Ioc. -/
theorem sum_range_choose_row_mono_both_Ioc {r J K M N : ℕ} {f : ℕ → ℕ} (hMN : M ≤ N) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (N + 1), Nat.choose (f L) k :=
  sum_range_choose_row_mono_filter_Ioc hMN

/-- sum_range_choose_weighted_row_eq_pow_both_Ioc. -/
theorem sum_range_choose_weighted_row_eq_pow_both_Ioc {r J K M a : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k * a ^ k) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_range_choose_weighted_row_eq_pow_filter_Ioc h

/-- sum_choose_mul_choose_both_Ioc. -/
theorem sum_choose_mul_choose_both_Ioc {r J K k s : ℕ} {f : ℕ → ℕ} (h : s ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * Nat.choose k s) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) s * Nat.choose (f L - s) (k - s) :=
  sum_choose_mul_choose_filter_Ioc h

/-- sum_choose_symm_both_Ioc. -/
theorem sum_choose_symm_both_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L - k) :=
  sum_choose_symm_filter_Ioc h

/-- sum_range_choose_sq_row_eq_both_Ioc. -/
theorem sum_range_choose_sq_row_eq_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), (Nat.choose (f L) k) ^ 2) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (2 * f L) (f L) :=
  sum_range_choose_sq_row_eq_filter_Ioc h

/-- sum_range_choose_row_eq_pow_neither_Ioc. -/
theorem sum_range_choose_row_eq_pow_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_eq_pow_filter_Ioc h

/-- sum_range_choose_row_le_pow_neither_Ioc. -/
theorem sum_range_choose_row_le_pow_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_le_pow_filter_Ioc

/-- sum_range_choose_row_swap_neither_Ioc. -/
theorem sum_range_choose_row_swap_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k :=
  sum_range_choose_row_swap_filter_Ioc

/-- sum_range_choose_row_swap_eq_pow_neither_Ioc. -/
theorem sum_range_choose_row_swap_eq_pow_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_swap_eq_pow_filter_Ioc h

/-- sum_range_choose_row_mono_neither_Ioc. -/
theorem sum_range_choose_row_mono_neither_Ioc {r J K M N : ℕ} {f : ℕ → ℕ} (hMN : M ≤ N) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (N + 1), Nat.choose (f L) k :=
  sum_range_choose_row_mono_filter_Ioc hMN

/-- sum_range_choose_weighted_row_eq_pow_neither_Ioc. -/
theorem sum_range_choose_weighted_row_eq_pow_neither_Ioc {r J K M a : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k * a ^ k) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_range_choose_weighted_row_eq_pow_filter_Ioc h

/-- sum_choose_mul_choose_neither_Ioc. -/
theorem sum_choose_mul_choose_neither_Ioc {r J K k s : ℕ} {f : ℕ → ℕ} (h : s ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * Nat.choose k s) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) s * Nat.choose (f L - s) (k - s) :=
  sum_choose_mul_choose_filter_Ioc h

/-- sum_choose_symm_neither_Ioc. -/
theorem sum_choose_symm_neither_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L - k) :=
  sum_choose_symm_filter_Ioc h

/-- sum_range_choose_sq_row_eq_neither_Ioc. -/
theorem sum_range_choose_sq_row_eq_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), (Nat.choose (f L) k) ^ 2) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (2 * f L) (f L) :=
  sum_range_choose_sq_row_eq_filter_Ioc h

/-- sum_range_choose_row_eq_pow_exactlyOne_Ioc. -/
theorem sum_range_choose_row_eq_pow_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_eq_pow_filter_Ioc h

/-- sum_range_choose_row_le_pow_exactlyOne_Ioc. -/
theorem sum_range_choose_row_le_pow_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_le_pow_filter_Ioc

/-- sum_range_choose_row_swap_exactlyOne_Ioc. -/
theorem sum_range_choose_row_swap_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k :=
  sum_range_choose_row_swap_filter_Ioc

/-- sum_range_choose_row_swap_eq_pow_exactlyOne_Ioc. -/
theorem sum_range_choose_row_swap_eq_pow_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_swap_eq_pow_filter_Ioc h

/-- sum_range_choose_row_mono_exactlyOne_Ioc. -/
theorem sum_range_choose_row_mono_exactlyOne_Ioc {r J K M N : ℕ} {f : ℕ → ℕ} (hMN : M ≤ N) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (N + 1), Nat.choose (f L) k :=
  sum_range_choose_row_mono_filter_Ioc hMN

/-- sum_range_choose_weighted_row_eq_pow_exactlyOne_Ioc. -/
theorem sum_range_choose_weighted_row_eq_pow_exactlyOne_Ioc {r J K M a : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k * a ^ k) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_range_choose_weighted_row_eq_pow_filter_Ioc h

/-- sum_choose_mul_choose_exactlyOne_Ioc. -/
theorem sum_choose_mul_choose_exactlyOne_Ioc {r J K k s : ℕ} {f : ℕ → ℕ} (h : s ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * Nat.choose k s) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) s * Nat.choose (f L - s) (k - s) :=
  sum_choose_mul_choose_filter_Ioc h

/-- sum_choose_symm_exactlyOne_Ioc. -/
theorem sum_choose_symm_exactlyOne_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L - k) :=
  sum_choose_symm_filter_Ioc h

/-- sum_range_choose_sq_row_eq_exactlyOne_Ioc. -/
theorem sum_range_choose_sq_row_eq_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), (Nat.choose (f L) k) ^ 2) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (2 * f L) (f L) :=
  sum_range_choose_sq_row_eq_filter_Ioc h

/-- sum_range_choose_row_eq_pow_arm1Only_Ioc. -/
theorem sum_range_choose_row_eq_pow_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_eq_pow_filter_Ioc h

/-- sum_range_choose_row_le_pow_arm1Only_Ioc. -/
theorem sum_range_choose_row_le_pow_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_le_pow_filter_Ioc

/-- sum_range_choose_row_swap_arm1Only_Ioc. -/
theorem sum_range_choose_row_swap_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k :=
  sum_range_choose_row_swap_filter_Ioc

/-- sum_range_choose_row_swap_eq_pow_arm1Only_Ioc. -/
theorem sum_range_choose_row_swap_eq_pow_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_swap_eq_pow_filter_Ioc h

/-- sum_range_choose_row_mono_arm1Only_Ioc. -/
theorem sum_range_choose_row_mono_arm1Only_Ioc {r J K M N : ℕ} {f : ℕ → ℕ} (hMN : M ≤ N) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (N + 1), Nat.choose (f L) k :=
  sum_range_choose_row_mono_filter_Ioc hMN

/-- sum_range_choose_weighted_row_eq_pow_arm1Only_Ioc. -/
theorem sum_range_choose_weighted_row_eq_pow_arm1Only_Ioc {r J K M a : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k * a ^ k) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_range_choose_weighted_row_eq_pow_filter_Ioc h

/-- sum_choose_mul_choose_arm1Only_Ioc. -/
theorem sum_choose_mul_choose_arm1Only_Ioc {r J K k s : ℕ} {f : ℕ → ℕ} (h : s ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * Nat.choose k s) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) s * Nat.choose (f L - s) (k - s) :=
  sum_choose_mul_choose_filter_Ioc h

/-- sum_choose_symm_arm1Only_Ioc. -/
theorem sum_choose_symm_arm1Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L - k) :=
  sum_choose_symm_filter_Ioc h

/-- sum_range_choose_sq_row_eq_arm1Only_Ioc. -/
theorem sum_range_choose_sq_row_eq_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), (Nat.choose (f L) k) ^ 2) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (2 * f L) (f L) :=
  sum_range_choose_sq_row_eq_filter_Ioc h

/-- sum_range_choose_row_eq_pow_arm2Only_Ioc. -/
theorem sum_range_choose_row_eq_pow_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_eq_pow_filter_Ioc h

/-- sum_range_choose_row_le_pow_arm2Only_Ioc. -/
theorem sum_range_choose_row_le_pow_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_le_pow_filter_Ioc

/-- sum_range_choose_row_swap_arm2Only_Ioc. -/
theorem sum_range_choose_row_swap_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k :=
  sum_range_choose_row_swap_filter_Ioc

/-- sum_range_choose_row_swap_eq_pow_arm2Only_Ioc. -/
theorem sum_range_choose_row_swap_eq_pow_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ k ∈ Finset.range (M + 1), ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_range_choose_row_swap_eq_pow_filter_Ioc h

/-- sum_range_choose_row_mono_arm2Only_Ioc. -/
theorem sum_range_choose_row_mono_arm2Only_Ioc {r J K M N : ℕ} {f : ℕ → ℕ} (hMN : M ≤ N) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (N + 1), Nat.choose (f L) k :=
  sum_range_choose_row_mono_filter_Ioc hMN

/-- sum_range_choose_weighted_row_eq_pow_arm2Only_Ioc. -/
theorem sum_range_choose_weighted_row_eq_pow_arm2Only_Ioc {r J K M a : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), Nat.choose (f L) k * a ^ k) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_range_choose_weighted_row_eq_pow_filter_Ioc h

/-- sum_choose_mul_choose_arm2Only_Ioc. -/
theorem sum_choose_mul_choose_arm2Only_Ioc {r J K k s : ℕ} {f : ℕ → ℕ} (h : s ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * Nat.choose k s) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) s * Nat.choose (f L - s) (k - s) :=
  sum_choose_mul_choose_filter_Ioc h

/-- sum_choose_symm_arm2Only_Ioc. -/
theorem sum_choose_symm_arm2Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L - k) :=
  sum_choose_symm_filter_Ioc h

/-- sum_range_choose_sq_row_eq_arm2Only_Ioc. -/
theorem sum_range_choose_sq_row_eq_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ k ∈ Finset.range (M + 1), (Nat.choose (f L) k) ^ 2) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (2 * f L) (f L) :=
  sum_range_choose_sq_row_eq_filter_Ioc h


end B17SlopeTests

#print axioms B17SlopeTests.sum_range_choose_row_eq_pow_filter_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_le_pow_filter_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_filter_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_eq_pow_filter_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_mono_filter_Ioc

#print axioms B17SlopeTests.sum_range_choose_weighted_row_eq_pow_filter_Ioc

#print axioms B17SlopeTests.sum_choose_mul_choose_filter_Ioc

#print axioms B17SlopeTests.sum_choose_symm_filter_Ioc

#print axioms B17SlopeTests.sum_range_choose_sq_row_eq_filter_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_eq_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_le_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_arm1_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_eq_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_mono_arm1_Ioc

#print axioms B17SlopeTests.sum_range_choose_weighted_row_eq_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_mul_choose_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_symm_arm1_Ioc

#print axioms B17SlopeTests.sum_range_choose_sq_row_eq_arm1_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_eq_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_le_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_arm2_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_eq_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_mono_arm2_Ioc

#print axioms B17SlopeTests.sum_range_choose_weighted_row_eq_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_mul_choose_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_symm_arm2_Ioc

#print axioms B17SlopeTests.sum_range_choose_sq_row_eq_arm2_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_eq_pow_either_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_le_pow_either_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_either_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_eq_pow_either_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_mono_either_Ioc

#print axioms B17SlopeTests.sum_range_choose_weighted_row_eq_pow_either_Ioc

#print axioms B17SlopeTests.sum_choose_mul_choose_either_Ioc

#print axioms B17SlopeTests.sum_choose_symm_either_Ioc

#print axioms B17SlopeTests.sum_range_choose_sq_row_eq_either_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_eq_pow_both_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_le_pow_both_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_both_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_eq_pow_both_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_mono_both_Ioc

#print axioms B17SlopeTests.sum_range_choose_weighted_row_eq_pow_both_Ioc

#print axioms B17SlopeTests.sum_choose_mul_choose_both_Ioc

#print axioms B17SlopeTests.sum_choose_symm_both_Ioc

#print axioms B17SlopeTests.sum_range_choose_sq_row_eq_both_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_eq_pow_neither_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_le_pow_neither_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_neither_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_eq_pow_neither_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_mono_neither_Ioc

#print axioms B17SlopeTests.sum_range_choose_weighted_row_eq_pow_neither_Ioc

#print axioms B17SlopeTests.sum_choose_mul_choose_neither_Ioc

#print axioms B17SlopeTests.sum_choose_symm_neither_Ioc

#print axioms B17SlopeTests.sum_range_choose_sq_row_eq_neither_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_eq_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_le_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_eq_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_mono_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_range_choose_weighted_row_eq_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_mul_choose_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_symm_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_range_choose_sq_row_eq_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_eq_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_le_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_arm1Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_eq_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_mono_arm1Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_weighted_row_eq_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_mul_choose_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_symm_arm1Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_sq_row_eq_arm1Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_eq_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_le_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_arm2Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_swap_eq_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_row_mono_arm2Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_weighted_row_eq_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_mul_choose_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_symm_arm2Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_sq_row_eq_arm2Only_Ioc
