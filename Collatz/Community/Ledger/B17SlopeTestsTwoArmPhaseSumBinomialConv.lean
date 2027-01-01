import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumBinomialRow

/-!
# B17 slope tests: binomial convolution and absorption over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential and
binomial row algebra of arbitrary nonnegative weights over
each arm phase in a horizon window.  Here are the convolution
and absorption identities: Vandermonde splitting of
`Nat.choose (f L + g L) k`, a single binomial coefficient
dominated by the full row power (plain and `a ^ k`-weighted),
cardinality dominated by the coefficient sum at levels below
the weight, the absorption identity
`choose (f L) k * k = f L * choose (f L - 1) (k - 1)` and its
complement and row-shifted forms, and the level-two and
level-three factorial forms.  Weights `f g`, level `k`, bound
`M` and base `a` are arbitrary; this is not another fixed
moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: Vandermonde convolution summed over a phase. -/
theorem sum_add_choose_eq_filter_Ioc
    {p : ℕ → Prop} {J K k : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L + g L) k) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
          Nat.choose (f L) ij.1 * Nat.choose (g L) ij.2 := by
  apply Finset.sum_congr rfl
  intro L _
  exact Nat.add_choose_eq (f L) (g L) k

/-- Generic: one binomial level is dominated by the row power. -/
theorem sum_choose_le_pow_filter_Ioc
    {p : ℕ → Prop} {J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) k) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), 2 ^ (f L) := by
  apply Finset.sum_le_sum
  intro L _
  by_cases hk : k ≤ f L
  · have hle : Nat.choose (f L) k ≤
        ∑ j ∈ Finset.range (f L + 1), Nat.choose (f L) j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    rwa [Nat.sum_range_choose] at hle
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

/-- Generic: cardinality is dominated by a coefficient sum
at a level below every weight. -/
theorem card_le_sum_choose_filter_Ioc
    {p : ℕ → Prop} {J K k : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), k ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) k := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro L hL
  exact Nat.choose_pos (h L hL)

/-- Generic: absorption identity summed over a phase. -/
theorem sum_choose_mul_eq_filter_Ioc
    {p : ℕ → Prop} {J K k : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) k * k) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L * Nat.choose (f L - 1) (k - 1) := by
  apply Finset.sum_congr rfl
  intro L _
  have h := Nat.choose_mul (n := f L) (k := k) (s := 1) hk
  simpa [Nat.choose_one_right] using h

/-- Generic: complement absorption summed over a phase. -/
theorem sum_choose_mul_sub_eq_filter_Ioc
    {p : ℕ → Prop} {J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) k * (f L - k)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L * Nat.choose (f L - 1) k := by
  apply Finset.sum_congr rfl
  intro L _
  by_cases hk : k < f L
  · have hsym : Nat.choose (f L) k = Nat.choose (f L) (f L - k) :=
      (Nat.choose_symm (Nat.le_of_lt hk)).symm
    have habs : Nat.choose (f L) (f L - k) * (f L - k) =
        f L * Nat.choose (f L - 1) (f L - k - 1) := by
      have h := Nat.choose_mul (n := f L) (k := f L - k) (s := 1)
        (by omega)
      simpa [Nat.choose_one_right] using h
    calc Nat.choose (f L) k * (f L - k)
        = Nat.choose (f L) (f L - k) * (f L - k) := by rw [hsym]
      _ = f L * Nat.choose (f L - 1) (f L - k - 1) := habs
      _ = f L * Nat.choose (f L - 1) k := by
          congr 1
          have hsub : f L - k - 1 = f L - 1 - k := by omega
          rw [hsub]
          exact Nat.choose_symm (by omega)
  · have hsub : f L - k = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hk)
    rw [hsub, Nat.mul_zero]
    by_cases hf : f L = 0
    · simp [hf]
    · have hz : Nat.choose (f L - 1) k = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hz]
      exact (Nat.mul_zero (f L)).symm

/-- Generic: row absorption shifts the level sum down. -/
theorem sum_range_choose_mul_eq_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ j ∈ Finset.range (M + 1), Nat.choose (f L) j * j) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L * ∑ j ∈ Finset.range M, Nat.choose (f L - 1) j := by
  apply Finset.sum_congr rfl
  intro L _
  have hshift : (∑ j ∈ Finset.range (M + 1),
        Nat.choose (f L) j * j) =
      ∑ j ∈ Finset.range M, f L * Nat.choose (f L - 1) j := by
    rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, Nat.add_zero]
    apply Finset.sum_congr rfl
    intro j _
    have h := Nat.choose_mul (n := f L) (k := j + 1) (s := 1)
      (Nat.le_add_left 1 j)
    simpa [Nat.choose_one_right] using h
  rw [hshift, Finset.mul_sum]

/-- Generic: one weighted binomial term is dominated by the
shifted row power. -/
theorem sum_choose_mul_pow_le_filter_Ioc
    {p : ℕ → Prop} {J K k a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) k * a ^ k) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (1 + a) ^ (f L) := by
  apply Finset.sum_le_sum
  intro L _
  by_cases hk : k ≤ f L
  · have hle : Nat.choose (f L) k * a ^ k ≤
        ∑ j ∈ Finset.range (f L + 1), Nat.choose (f L) j * a ^ j :=
      Finset.single_le_sum
        (f := fun j => Nat.choose (f L) j * a ^ j)
        (fun j _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have heq : (∑ j ∈ Finset.range (f L + 1),
          Nat.choose (f L) j * a ^ j) = (1 + a) ^ (f L) := by
      rw [add_comm (1 : ℕ) a, add_pow]
      apply Finset.sum_congr rfl
      intro j _
      simp only [one_pow, mul_one]
      exact mul_comm _ _
    omega
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    simp

/-- Generic: level-two factorial form summed over a phase. -/
theorem sum_two_mul_choose_two_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        2 * Nat.choose (f L) 2) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L * (f L - 1) := by
  apply Finset.sum_congr rfl
  intro L _
  have h : Nat.choose (f L) 2 * 2 =
      f L * Nat.choose (f L - 1) (2 - 1) := by
    have h := Nat.choose_mul (n := f L) (k := 2) (s := 1) (by norm_num)
    simpa [Nat.choose_one_right] using h
  rw [show (2 - 1 : ℕ) = 1 from rfl, Nat.choose_one_right] at h
  omega

/-- Generic: level-three factorial form summed over a phase. -/
theorem sum_six_mul_choose_three_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        6 * Nat.choose (f L) 3) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L * (f L - 1) * (f L - 2) := by
  apply Finset.sum_congr rfl
  intro L _
  have h1 : Nat.choose (f L) 3 * 3 =
      f L * Nat.choose (f L - 1) 2 := by
    have h := Nat.choose_mul (n := f L) (k := 3) (s := 1) (by norm_num)
    simpa [Nat.choose_one_right] using h
  have h2 : 2 * Nat.choose (f L - 1) 2 =
      (f L - 1) * (f L - 2) := by
    have h : Nat.choose (f L - 1) 2 * 2 =
        (f L - 1) * Nat.choose (f L - 1 - 1) (2 - 1) := by
      have h := Nat.choose_mul (n := f L - 1) (k := 2) (s := 1)
        (by norm_num)
      simpa [Nat.choose_one_right] using h
    rw [show (2 - 1 : ℕ) = 1 from rfl, Nat.choose_one_right] at h
    have hsub : f L - 1 - 1 = f L - 2 := by omega
    rw [hsub] at h
    omega
  calc 6 * Nat.choose (f L) 3
      = 2 * (Nat.choose (f L) 3 * 3) := by ring
    _ = 2 * (f L * Nat.choose (f L - 1) 2) := by rw [h1]
    _ = f L * (2 * Nat.choose (f L - 1) 2) := by ring
    _ = f L * ((f L - 1) * (f L - 2)) := by rw [h2]
    _ = f L * (f L - 1) * (f L - 2) := by ring


/-- sum_add_choose_eq_arm1_Ioc. -/
theorem sum_add_choose_eq_arm1_Ioc {r J K k : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + g L) k) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, Nat.choose (f L) ij.1 * Nat.choose (g L) ij.2 :=
  sum_add_choose_eq_filter_Ioc

/-- sum_choose_le_pow_arm1_Ioc. -/
theorem sum_choose_le_pow_arm1_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_choose_le_pow_filter_Ioc

/-- card_le_sum_choose_arm1_Ioc. -/
theorem card_le_sum_choose_arm1_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  card_le_sum_choose_filter_Ioc h

/-- sum_choose_mul_eq_arm1_Ioc. -/
theorem sum_choose_mul_eq_arm1_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * k) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) (k - 1) :=
  sum_choose_mul_eq_filter_Ioc hk

/-- sum_choose_mul_sub_eq_arm1_Ioc. -/
theorem sum_choose_mul_sub_eq_arm1_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * (f L - k)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) k :=
  sum_choose_mul_sub_eq_filter_Ioc

/-- sum_range_choose_mul_eq_arm1_Ioc. -/
theorem sum_range_choose_mul_eq_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ j ∈ Finset.range (M + 1), Nat.choose (f L) j * j) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * ∑ j ∈ Finset.range M, Nat.choose (f L - 1) j :=
  sum_range_choose_mul_eq_filter_Ioc

/-- sum_choose_mul_pow_le_arm1_Ioc. -/
theorem sum_choose_mul_pow_le_arm1_Ioc {r J K k a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * a ^ k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_choose_mul_pow_le_filter_Ioc

/-- sum_two_mul_choose_two_arm1_Ioc. -/
theorem sum_two_mul_choose_two_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 * Nat.choose (f L) 2) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) :=
  sum_two_mul_choose_two_filter_Ioc

/-- sum_six_mul_choose_three_arm1_Ioc. -/
theorem sum_six_mul_choose_three_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 6 * Nat.choose (f L) 3) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) * (f L - 2) :=
  sum_six_mul_choose_three_filter_Ioc

/-- sum_add_choose_eq_arm2_Ioc. -/
theorem sum_add_choose_eq_arm2_Ioc {r J K k : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + g L) k) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, Nat.choose (f L) ij.1 * Nat.choose (g L) ij.2 :=
  sum_add_choose_eq_filter_Ioc

/-- sum_choose_le_pow_arm2_Ioc. -/
theorem sum_choose_le_pow_arm2_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_choose_le_pow_filter_Ioc

/-- card_le_sum_choose_arm2_Ioc. -/
theorem card_le_sum_choose_arm2_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  card_le_sum_choose_filter_Ioc h

/-- sum_choose_mul_eq_arm2_Ioc. -/
theorem sum_choose_mul_eq_arm2_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * k) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) (k - 1) :=
  sum_choose_mul_eq_filter_Ioc hk

/-- sum_choose_mul_sub_eq_arm2_Ioc. -/
theorem sum_choose_mul_sub_eq_arm2_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * (f L - k)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) k :=
  sum_choose_mul_sub_eq_filter_Ioc

/-- sum_range_choose_mul_eq_arm2_Ioc. -/
theorem sum_range_choose_mul_eq_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ j ∈ Finset.range (M + 1), Nat.choose (f L) j * j) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * ∑ j ∈ Finset.range M, Nat.choose (f L - 1) j :=
  sum_range_choose_mul_eq_filter_Ioc

/-- sum_choose_mul_pow_le_arm2_Ioc. -/
theorem sum_choose_mul_pow_le_arm2_Ioc {r J K k a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * a ^ k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_choose_mul_pow_le_filter_Ioc

/-- sum_two_mul_choose_two_arm2_Ioc. -/
theorem sum_two_mul_choose_two_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 * Nat.choose (f L) 2) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) :=
  sum_two_mul_choose_two_filter_Ioc

/-- sum_six_mul_choose_three_arm2_Ioc. -/
theorem sum_six_mul_choose_three_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 6 * Nat.choose (f L) 3) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) * (f L - 2) :=
  sum_six_mul_choose_three_filter_Ioc

/-- sum_add_choose_eq_either_Ioc. -/
theorem sum_add_choose_eq_either_Ioc {r J K k : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + g L) k) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, Nat.choose (f L) ij.1 * Nat.choose (g L) ij.2 :=
  sum_add_choose_eq_filter_Ioc

/-- sum_choose_le_pow_either_Ioc. -/
theorem sum_choose_le_pow_either_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_choose_le_pow_filter_Ioc

/-- card_le_sum_choose_either_Ioc. -/
theorem card_le_sum_choose_either_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  card_le_sum_choose_filter_Ioc h

/-- sum_choose_mul_eq_either_Ioc. -/
theorem sum_choose_mul_eq_either_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * k) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) (k - 1) :=
  sum_choose_mul_eq_filter_Ioc hk

/-- sum_choose_mul_sub_eq_either_Ioc. -/
theorem sum_choose_mul_sub_eq_either_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * (f L - k)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) k :=
  sum_choose_mul_sub_eq_filter_Ioc

/-- sum_range_choose_mul_eq_either_Ioc. -/
theorem sum_range_choose_mul_eq_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ j ∈ Finset.range (M + 1), Nat.choose (f L) j * j) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * ∑ j ∈ Finset.range M, Nat.choose (f L - 1) j :=
  sum_range_choose_mul_eq_filter_Ioc

/-- sum_choose_mul_pow_le_either_Ioc. -/
theorem sum_choose_mul_pow_le_either_Ioc {r J K k a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * a ^ k) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_choose_mul_pow_le_filter_Ioc

/-- sum_two_mul_choose_two_either_Ioc. -/
theorem sum_two_mul_choose_two_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 * Nat.choose (f L) 2) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) :=
  sum_two_mul_choose_two_filter_Ioc

/-- sum_six_mul_choose_three_either_Ioc. -/
theorem sum_six_mul_choose_three_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 6 * Nat.choose (f L) 3) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) * (f L - 2) :=
  sum_six_mul_choose_three_filter_Ioc

/-- sum_add_choose_eq_both_Ioc. -/
theorem sum_add_choose_eq_both_Ioc {r J K k : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + g L) k) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, Nat.choose (f L) ij.1 * Nat.choose (g L) ij.2 :=
  sum_add_choose_eq_filter_Ioc

/-- sum_choose_le_pow_both_Ioc. -/
theorem sum_choose_le_pow_both_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_choose_le_pow_filter_Ioc

/-- card_le_sum_choose_both_Ioc. -/
theorem card_le_sum_choose_both_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  card_le_sum_choose_filter_Ioc h

/-- sum_choose_mul_eq_both_Ioc. -/
theorem sum_choose_mul_eq_both_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * k) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) (k - 1) :=
  sum_choose_mul_eq_filter_Ioc hk

/-- sum_choose_mul_sub_eq_both_Ioc. -/
theorem sum_choose_mul_sub_eq_both_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * (f L - k)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) k :=
  sum_choose_mul_sub_eq_filter_Ioc

/-- sum_range_choose_mul_eq_both_Ioc. -/
theorem sum_range_choose_mul_eq_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ j ∈ Finset.range (M + 1), Nat.choose (f L) j * j) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * ∑ j ∈ Finset.range M, Nat.choose (f L - 1) j :=
  sum_range_choose_mul_eq_filter_Ioc

/-- sum_choose_mul_pow_le_both_Ioc. -/
theorem sum_choose_mul_pow_le_both_Ioc {r J K k a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * a ^ k) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_choose_mul_pow_le_filter_Ioc

/-- sum_two_mul_choose_two_both_Ioc. -/
theorem sum_two_mul_choose_two_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 * Nat.choose (f L) 2) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) :=
  sum_two_mul_choose_two_filter_Ioc

/-- sum_six_mul_choose_three_both_Ioc. -/
theorem sum_six_mul_choose_three_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 6 * Nat.choose (f L) 3) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) * (f L - 2) :=
  sum_six_mul_choose_three_filter_Ioc

/-- sum_add_choose_eq_neither_Ioc. -/
theorem sum_add_choose_eq_neither_Ioc {r J K k : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + g L) k) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, Nat.choose (f L) ij.1 * Nat.choose (g L) ij.2 :=
  sum_add_choose_eq_filter_Ioc

/-- sum_choose_le_pow_neither_Ioc. -/
theorem sum_choose_le_pow_neither_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_choose_le_pow_filter_Ioc

/-- card_le_sum_choose_neither_Ioc. -/
theorem card_le_sum_choose_neither_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  card_le_sum_choose_filter_Ioc h

/-- sum_choose_mul_eq_neither_Ioc. -/
theorem sum_choose_mul_eq_neither_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * k) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) (k - 1) :=
  sum_choose_mul_eq_filter_Ioc hk

/-- sum_choose_mul_sub_eq_neither_Ioc. -/
theorem sum_choose_mul_sub_eq_neither_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * (f L - k)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) k :=
  sum_choose_mul_sub_eq_filter_Ioc

/-- sum_range_choose_mul_eq_neither_Ioc. -/
theorem sum_range_choose_mul_eq_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ j ∈ Finset.range (M + 1), Nat.choose (f L) j * j) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * ∑ j ∈ Finset.range M, Nat.choose (f L - 1) j :=
  sum_range_choose_mul_eq_filter_Ioc

/-- sum_choose_mul_pow_le_neither_Ioc. -/
theorem sum_choose_mul_pow_le_neither_Ioc {r J K k a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * a ^ k) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_choose_mul_pow_le_filter_Ioc

/-- sum_two_mul_choose_two_neither_Ioc. -/
theorem sum_two_mul_choose_two_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 * Nat.choose (f L) 2) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) :=
  sum_two_mul_choose_two_filter_Ioc

/-- sum_six_mul_choose_three_neither_Ioc. -/
theorem sum_six_mul_choose_three_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 6 * Nat.choose (f L) 3) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) * (f L - 2) :=
  sum_six_mul_choose_three_filter_Ioc

/-- sum_add_choose_eq_exactlyOne_Ioc. -/
theorem sum_add_choose_eq_exactlyOne_Ioc {r J K k : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + g L) k) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, Nat.choose (f L) ij.1 * Nat.choose (g L) ij.2 :=
  sum_add_choose_eq_filter_Ioc

/-- sum_choose_le_pow_exactlyOne_Ioc. -/
theorem sum_choose_le_pow_exactlyOne_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_choose_le_pow_filter_Ioc

/-- card_le_sum_choose_exactlyOne_Ioc. -/
theorem card_le_sum_choose_exactlyOne_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  card_le_sum_choose_filter_Ioc h

/-- sum_choose_mul_eq_exactlyOne_Ioc. -/
theorem sum_choose_mul_eq_exactlyOne_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * k) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) (k - 1) :=
  sum_choose_mul_eq_filter_Ioc hk

/-- sum_choose_mul_sub_eq_exactlyOne_Ioc. -/
theorem sum_choose_mul_sub_eq_exactlyOne_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * (f L - k)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) k :=
  sum_choose_mul_sub_eq_filter_Ioc

/-- sum_range_choose_mul_eq_exactlyOne_Ioc. -/
theorem sum_range_choose_mul_eq_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ j ∈ Finset.range (M + 1), Nat.choose (f L) j * j) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * ∑ j ∈ Finset.range M, Nat.choose (f L - 1) j :=
  sum_range_choose_mul_eq_filter_Ioc

/-- sum_choose_mul_pow_le_exactlyOne_Ioc. -/
theorem sum_choose_mul_pow_le_exactlyOne_Ioc {r J K k a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * a ^ k) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_choose_mul_pow_le_filter_Ioc

/-- sum_two_mul_choose_two_exactlyOne_Ioc. -/
theorem sum_two_mul_choose_two_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 * Nat.choose (f L) 2) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) :=
  sum_two_mul_choose_two_filter_Ioc

/-- sum_six_mul_choose_three_exactlyOne_Ioc. -/
theorem sum_six_mul_choose_three_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 6 * Nat.choose (f L) 3) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) * (f L - 2) :=
  sum_six_mul_choose_three_filter_Ioc

/-- sum_add_choose_eq_arm1Only_Ioc. -/
theorem sum_add_choose_eq_arm1Only_Ioc {r J K k : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + g L) k) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, Nat.choose (f L) ij.1 * Nat.choose (g L) ij.2 :=
  sum_add_choose_eq_filter_Ioc

/-- sum_choose_le_pow_arm1Only_Ioc. -/
theorem sum_choose_le_pow_arm1Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_choose_le_pow_filter_Ioc

/-- card_le_sum_choose_arm1Only_Ioc. -/
theorem card_le_sum_choose_arm1Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  card_le_sum_choose_filter_Ioc h

/-- sum_choose_mul_eq_arm1Only_Ioc. -/
theorem sum_choose_mul_eq_arm1Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * k) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) (k - 1) :=
  sum_choose_mul_eq_filter_Ioc hk

/-- sum_choose_mul_sub_eq_arm1Only_Ioc. -/
theorem sum_choose_mul_sub_eq_arm1Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * (f L - k)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) k :=
  sum_choose_mul_sub_eq_filter_Ioc

/-- sum_range_choose_mul_eq_arm1Only_Ioc. -/
theorem sum_range_choose_mul_eq_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ j ∈ Finset.range (M + 1), Nat.choose (f L) j * j) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * ∑ j ∈ Finset.range M, Nat.choose (f L - 1) j :=
  sum_range_choose_mul_eq_filter_Ioc

/-- sum_choose_mul_pow_le_arm1Only_Ioc. -/
theorem sum_choose_mul_pow_le_arm1Only_Ioc {r J K k a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * a ^ k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_choose_mul_pow_le_filter_Ioc

/-- sum_two_mul_choose_two_arm1Only_Ioc. -/
theorem sum_two_mul_choose_two_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 * Nat.choose (f L) 2) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) :=
  sum_two_mul_choose_two_filter_Ioc

/-- sum_six_mul_choose_three_arm1Only_Ioc. -/
theorem sum_six_mul_choose_three_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 6 * Nat.choose (f L) 3) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) * (f L - 2) :=
  sum_six_mul_choose_three_filter_Ioc

/-- sum_add_choose_eq_arm2Only_Ioc. -/
theorem sum_add_choose_eq_arm2Only_Ioc {r J K k : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + g L) k) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, Nat.choose (f L) ij.1 * Nat.choose (g L) ij.2 :=
  sum_add_choose_eq_filter_Ioc

/-- sum_choose_le_pow_arm2Only_Ioc. -/
theorem sum_choose_le_pow_arm2Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_choose_le_pow_filter_Ioc

/-- card_le_sum_choose_arm2Only_Ioc. -/
theorem card_le_sum_choose_arm2Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  card_le_sum_choose_filter_Ioc h

/-- sum_choose_mul_eq_arm2Only_Ioc. -/
theorem sum_choose_mul_eq_arm2Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * k) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) (k - 1) :=
  sum_choose_mul_eq_filter_Ioc hk

/-- sum_choose_mul_sub_eq_arm2Only_Ioc. -/
theorem sum_choose_mul_sub_eq_arm2Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * (f L - k)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * Nat.choose (f L - 1) k :=
  sum_choose_mul_sub_eq_filter_Ioc

/-- sum_range_choose_mul_eq_arm2Only_Ioc. -/
theorem sum_range_choose_mul_eq_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ j ∈ Finset.range (M + 1), Nat.choose (f L) j * j) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * ∑ j ∈ Finset.range M, Nat.choose (f L - 1) j :=
  sum_range_choose_mul_eq_filter_Ioc

/-- sum_choose_mul_pow_le_arm2Only_Ioc. -/
theorem sum_choose_mul_pow_le_arm2Only_Ioc {r J K k a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k * a ^ k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (1 + a) ^ (f L) :=
  sum_choose_mul_pow_le_filter_Ioc

/-- sum_two_mul_choose_two_arm2Only_Ioc. -/
theorem sum_two_mul_choose_two_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 * Nat.choose (f L) 2) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) :=
  sum_two_mul_choose_two_filter_Ioc

/-- sum_six_mul_choose_three_arm2Only_Ioc. -/
theorem sum_six_mul_choose_three_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 6 * Nat.choose (f L) 3) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * (f L - 1) * (f L - 2) :=
  sum_six_mul_choose_three_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_add_choose_eq_filter_Ioc

#print axioms B17SlopeTests.sum_choose_le_pow_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_choose_filter_Ioc

#print axioms B17SlopeTests.sum_choose_mul_eq_filter_Ioc

#print axioms B17SlopeTests.sum_choose_mul_sub_eq_filter_Ioc

#print axioms B17SlopeTests.sum_range_choose_mul_eq_filter_Ioc

#print axioms B17SlopeTests.sum_choose_mul_pow_le_filter_Ioc

#print axioms B17SlopeTests.sum_two_mul_choose_two_filter_Ioc

#print axioms B17SlopeTests.sum_six_mul_choose_three_filter_Ioc

#print axioms B17SlopeTests.sum_add_choose_eq_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_le_pow_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_choose_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_mul_eq_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_mul_sub_eq_arm1_Ioc

#print axioms B17SlopeTests.sum_range_choose_mul_eq_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_mul_pow_le_arm1_Ioc

#print axioms B17SlopeTests.sum_two_mul_choose_two_arm1_Ioc

#print axioms B17SlopeTests.sum_six_mul_choose_three_arm1_Ioc

#print axioms B17SlopeTests.sum_add_choose_eq_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_le_pow_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_choose_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_mul_eq_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_mul_sub_eq_arm2_Ioc

#print axioms B17SlopeTests.sum_range_choose_mul_eq_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_mul_pow_le_arm2_Ioc

#print axioms B17SlopeTests.sum_two_mul_choose_two_arm2_Ioc

#print axioms B17SlopeTests.sum_six_mul_choose_three_arm2_Ioc

#print axioms B17SlopeTests.sum_add_choose_eq_either_Ioc

#print axioms B17SlopeTests.sum_choose_le_pow_either_Ioc

#print axioms B17SlopeTests.card_le_sum_choose_either_Ioc

#print axioms B17SlopeTests.sum_choose_mul_eq_either_Ioc

#print axioms B17SlopeTests.sum_choose_mul_sub_eq_either_Ioc

#print axioms B17SlopeTests.sum_range_choose_mul_eq_either_Ioc

#print axioms B17SlopeTests.sum_choose_mul_pow_le_either_Ioc

#print axioms B17SlopeTests.sum_two_mul_choose_two_either_Ioc

#print axioms B17SlopeTests.sum_six_mul_choose_three_either_Ioc

#print axioms B17SlopeTests.sum_add_choose_eq_both_Ioc

#print axioms B17SlopeTests.sum_choose_le_pow_both_Ioc

#print axioms B17SlopeTests.card_le_sum_choose_both_Ioc

#print axioms B17SlopeTests.sum_choose_mul_eq_both_Ioc

#print axioms B17SlopeTests.sum_choose_mul_sub_eq_both_Ioc

#print axioms B17SlopeTests.sum_range_choose_mul_eq_both_Ioc

#print axioms B17SlopeTests.sum_choose_mul_pow_le_both_Ioc

#print axioms B17SlopeTests.sum_two_mul_choose_two_both_Ioc

#print axioms B17SlopeTests.sum_six_mul_choose_three_both_Ioc

#print axioms B17SlopeTests.sum_add_choose_eq_neither_Ioc

#print axioms B17SlopeTests.sum_choose_le_pow_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_choose_neither_Ioc

#print axioms B17SlopeTests.sum_choose_mul_eq_neither_Ioc

#print axioms B17SlopeTests.sum_choose_mul_sub_eq_neither_Ioc

#print axioms B17SlopeTests.sum_range_choose_mul_eq_neither_Ioc

#print axioms B17SlopeTests.sum_choose_mul_pow_le_neither_Ioc

#print axioms B17SlopeTests.sum_two_mul_choose_two_neither_Ioc

#print axioms B17SlopeTests.sum_six_mul_choose_three_neither_Ioc

#print axioms B17SlopeTests.sum_add_choose_eq_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_le_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_choose_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_mul_eq_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_mul_sub_eq_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_range_choose_mul_eq_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_mul_pow_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_two_mul_choose_two_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_six_mul_choose_three_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_add_choose_eq_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_le_pow_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_choose_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_mul_eq_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_mul_sub_eq_arm1Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_mul_eq_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_mul_pow_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_two_mul_choose_two_arm1Only_Ioc

#print axioms B17SlopeTests.sum_six_mul_choose_three_arm1Only_Ioc

#print axioms B17SlopeTests.sum_add_choose_eq_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_le_pow_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_choose_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_mul_eq_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_mul_sub_eq_arm2Only_Ioc

#print axioms B17SlopeTests.sum_range_choose_mul_eq_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_mul_pow_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_two_mul_choose_two_arm2Only_Ioc

#print axioms B17SlopeTests.sum_six_mul_choose_three_arm2Only_Ioc
