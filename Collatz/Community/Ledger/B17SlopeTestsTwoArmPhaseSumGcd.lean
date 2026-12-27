import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumDivision

/-!
# B17 slope tests: gcd and lcm sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci and division/modulus algebra of arbitrary
nonnegative weights over each arm phase in a horizon window.
Here are the gcd/lcm identities: the gcd sum between the
cardinality and cardinality times the modulus, commutativity,
shift invariance, scaling, the gcd-times-lcm product, lcm
domination by the product, the coprime case, and the diagonal.
Weights `f g` and modulus `c` are arbitrary; this is not
another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: a gcd sum is at most cardinality times the
modulus over a phase. -/
theorem sum_gcd_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.gcd (f L) c) ≤
      (Finset.filter p (Finset.Ioc J K)).card * c := by
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro L _
  exact Nat.gcd_le_right _ hc

/-- Generic: cardinality is at most a gcd sum over a
phase. -/
theorem card_le_sum_gcd_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.gcd (f L) c := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro L _
  exact Nat.gcd_pos_of_pos_right _ hc

/-- Generic: gcd sums commute over a phase. -/
theorem sum_gcd_comm_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.gcd (f L) c) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.gcd c (f L) := by
  apply Finset.sum_congr rfl
  intro L _
  exact Nat.gcd_comm _ _

/-- Generic: gcd sums are shift invariant over a phase. -/
theorem sum_gcd_add_self_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.gcd (f L + g L) (g L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.gcd (f L) (g L) := by
  apply Finset.sum_congr rfl
  intro L _
  exact Nat.gcd_add_self_left (g L) (f L)

/-- Generic: gcd sums scale over a phase. -/
theorem sum_gcd_mul_left_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.gcd (c * f L) (c * g L)) =
      c * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.gcd (f L) (g L) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  exact Nat.gcd_mul_left _ _ _

/-- Generic: gcd times lcm summed over a phase is the
product sum. -/
theorem sum_gcd_mul_lcm_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.gcd (f L) c * Nat.lcm (f L) c) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * c := by
  apply Finset.sum_congr rfl
  intro L _
  exact Nat.gcd_mul_lcm _ _

/-- Generic: an lcm sum is dominated by the product sum
over a phase. -/
theorem sum_lcm_le_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.lcm (f L) c) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * c := by
  apply Finset.sum_le_sum
  intro L _
  by_cases hf : f L = 0
  · rw [hf]; simp
  · by_cases hc : c = 0
    · rw [hc]; simp
    · exact Nat.lcm_le_mul (Nat.pos_of_ne_zero hf)
        (Nat.pos_of_ne_zero hc)

/-- Generic: a coprime gcd sum recovers the cardinality
over a phase. -/
theorem sum_gcd_eq_card_of_coprime_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.gcd (f L) c) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro L hL
  exact (h L hL).gcd_eq_one

/-- Generic: the diagonal gcd sum is the weight sum over
a phase. -/
theorem sum_gcd_self_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.gcd (f L) (f L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  apply Finset.sum_congr rfl
  intro L _
  exact Nat.gcd_self _


/-- sum_gcd_le_card_mul_arm1_Ioc. -/
theorem sum_gcd_le_card_mul_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_gcd_le_card_mul_filter_Ioc hc

/-- card_le_sum_gcd_arm1_Ioc. -/
theorem card_le_sum_gcd_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c :=
  card_le_sum_gcd_filter_Ioc hc

/-- sum_gcd_comm_arm1_Ioc. -/
theorem sum_gcd_comm_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.gcd c (f L) :=
  sum_gcd_comm_filter_Ioc

/-- sum_gcd_add_self_arm1_Ioc. -/
theorem sum_gcd_add_self_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L + g L) (g L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_add_self_filter_Ioc

/-- sum_gcd_mul_left_arm1_Ioc. -/
theorem sum_gcd_mul_left_arm1_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.gcd (c * f L) (c * g L)) = c * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_mul_left_filter_Ioc

/-- sum_gcd_mul_lcm_arm1_Ioc. -/
theorem sum_gcd_mul_lcm_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c * Nat.lcm (f L) c) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_gcd_mul_lcm_filter_Ioc

/-- sum_lcm_le_arm1_Ioc. -/
theorem sum_lcm_le_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.lcm (f L) c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_lcm_le_filter_Ioc

/-- sum_gcd_eq_card_of_coprime_arm1_Ioc. -/
theorem sum_gcd_eq_card_of_coprime_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_gcd_eq_card_of_coprime_filter_Ioc h

/-- sum_gcd_self_arm1_Ioc. -/
theorem sum_gcd_self_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_gcd_self_filter_Ioc

/-- sum_gcd_le_card_mul_arm2_Ioc. -/
theorem sum_gcd_le_card_mul_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_gcd_le_card_mul_filter_Ioc hc

/-- card_le_sum_gcd_arm2_Ioc. -/
theorem card_le_sum_gcd_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c :=
  card_le_sum_gcd_filter_Ioc hc

/-- sum_gcd_comm_arm2_Ioc. -/
theorem sum_gcd_comm_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.gcd c (f L) :=
  sum_gcd_comm_filter_Ioc

/-- sum_gcd_add_self_arm2_Ioc. -/
theorem sum_gcd_add_self_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L + g L) (g L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_add_self_filter_Ioc

/-- sum_gcd_mul_left_arm2_Ioc. -/
theorem sum_gcd_mul_left_arm2_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.gcd (c * f L) (c * g L)) = c * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_mul_left_filter_Ioc

/-- sum_gcd_mul_lcm_arm2_Ioc. -/
theorem sum_gcd_mul_lcm_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c * Nat.lcm (f L) c) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_gcd_mul_lcm_filter_Ioc

/-- sum_lcm_le_arm2_Ioc. -/
theorem sum_lcm_le_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.lcm (f L) c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_lcm_le_filter_Ioc

/-- sum_gcd_eq_card_of_coprime_arm2_Ioc. -/
theorem sum_gcd_eq_card_of_coprime_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_gcd_eq_card_of_coprime_filter_Ioc h

/-- sum_gcd_self_arm2_Ioc. -/
theorem sum_gcd_self_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_gcd_self_filter_Ioc

/-- sum_gcd_le_card_mul_either_Ioc. -/
theorem sum_gcd_le_card_mul_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_gcd_le_card_mul_filter_Ioc hc

/-- card_le_sum_gcd_either_Ioc. -/
theorem card_le_sum_gcd_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c :=
  card_le_sum_gcd_filter_Ioc hc

/-- sum_gcd_comm_either_Ioc. -/
theorem sum_gcd_comm_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd c (f L) :=
  sum_gcd_comm_filter_Ioc

/-- sum_gcd_add_self_either_Ioc. -/
theorem sum_gcd_add_self_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L + g L) (g L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_add_self_filter_Ioc

/-- sum_gcd_mul_left_either_Ioc. -/
theorem sum_gcd_mul_left_either_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (c * f L) (c * g L)) = c * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_mul_left_filter_Ioc

/-- sum_gcd_mul_lcm_either_Ioc. -/
theorem sum_gcd_mul_lcm_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c * Nat.lcm (f L) c) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_gcd_mul_lcm_filter_Ioc

/-- sum_lcm_le_either_Ioc. -/
theorem sum_lcm_le_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.lcm (f L) c) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_lcm_le_filter_Ioc

/-- sum_gcd_eq_card_of_coprime_either_Ioc. -/
theorem sum_gcd_eq_card_of_coprime_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_gcd_eq_card_of_coprime_filter_Ioc h

/-- sum_gcd_self_either_Ioc. -/
theorem sum_gcd_self_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (f L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_gcd_self_filter_Ioc

/-- sum_gcd_le_card_mul_both_Ioc. -/
theorem sum_gcd_le_card_mul_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_gcd_le_card_mul_filter_Ioc hc

/-- card_le_sum_gcd_both_Ioc. -/
theorem card_le_sum_gcd_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c :=
  card_le_sum_gcd_filter_Ioc hc

/-- sum_gcd_comm_both_Ioc. -/
theorem sum_gcd_comm_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.gcd c (f L) :=
  sum_gcd_comm_filter_Ioc

/-- sum_gcd_add_self_both_Ioc. -/
theorem sum_gcd_add_self_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L + g L) (g L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_add_self_filter_Ioc

/-- sum_gcd_mul_left_both_Ioc. -/
theorem sum_gcd_mul_left_both_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.gcd (c * f L) (c * g L)) = c * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_mul_left_filter_Ioc

/-- sum_gcd_mul_lcm_both_Ioc. -/
theorem sum_gcd_mul_lcm_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c * Nat.lcm (f L) c) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_gcd_mul_lcm_filter_Ioc

/-- sum_lcm_le_both_Ioc. -/
theorem sum_lcm_le_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.lcm (f L) c) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_lcm_le_filter_Ioc

/-- sum_gcd_eq_card_of_coprime_both_Ioc. -/
theorem sum_gcd_eq_card_of_coprime_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_gcd_eq_card_of_coprime_filter_Ioc h

/-- sum_gcd_self_both_Ioc. -/
theorem sum_gcd_self_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (f L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_gcd_self_filter_Ioc

/-- sum_gcd_le_card_mul_neither_Ioc. -/
theorem sum_gcd_le_card_mul_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_gcd_le_card_mul_filter_Ioc hc

/-- card_le_sum_gcd_neither_Ioc. -/
theorem card_le_sum_gcd_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c :=
  card_le_sum_gcd_filter_Ioc hc

/-- sum_gcd_comm_neither_Ioc. -/
theorem sum_gcd_comm_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd c (f L) :=
  sum_gcd_comm_filter_Ioc

/-- sum_gcd_add_self_neither_Ioc. -/
theorem sum_gcd_add_self_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L + g L) (g L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_add_self_filter_Ioc

/-- sum_gcd_mul_left_neither_Ioc. -/
theorem sum_gcd_mul_left_neither_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (c * f L) (c * g L)) = c * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_mul_left_filter_Ioc

/-- sum_gcd_mul_lcm_neither_Ioc. -/
theorem sum_gcd_mul_lcm_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c * Nat.lcm (f L) c) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_gcd_mul_lcm_filter_Ioc

/-- sum_lcm_le_neither_Ioc. -/
theorem sum_lcm_le_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.lcm (f L) c) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_lcm_le_filter_Ioc

/-- sum_gcd_eq_card_of_coprime_neither_Ioc. -/
theorem sum_gcd_eq_card_of_coprime_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_gcd_eq_card_of_coprime_filter_Ioc h

/-- sum_gcd_self_neither_Ioc. -/
theorem sum_gcd_self_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (f L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_gcd_self_filter_Ioc

/-- sum_gcd_le_card_mul_exactlyOne_Ioc. -/
theorem sum_gcd_le_card_mul_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_gcd_le_card_mul_filter_Ioc hc

/-- card_le_sum_gcd_exactlyOne_Ioc. -/
theorem card_le_sum_gcd_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c :=
  card_le_sum_gcd_filter_Ioc hc

/-- sum_gcd_comm_exactlyOne_Ioc. -/
theorem sum_gcd_comm_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.gcd c (f L) :=
  sum_gcd_comm_filter_Ioc

/-- sum_gcd_add_self_exactlyOne_Ioc. -/
theorem sum_gcd_add_self_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L + g L) (g L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_add_self_filter_Ioc

/-- sum_gcd_mul_left_exactlyOne_Ioc. -/
theorem sum_gcd_mul_left_exactlyOne_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.gcd (c * f L) (c * g L)) = c * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_mul_left_filter_Ioc

/-- sum_gcd_mul_lcm_exactlyOne_Ioc. -/
theorem sum_gcd_mul_lcm_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c * Nat.lcm (f L) c) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_gcd_mul_lcm_filter_Ioc

/-- sum_lcm_le_exactlyOne_Ioc. -/
theorem sum_lcm_le_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.lcm (f L) c) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_lcm_le_filter_Ioc

/-- sum_gcd_eq_card_of_coprime_exactlyOne_Ioc. -/
theorem sum_gcd_eq_card_of_coprime_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_gcd_eq_card_of_coprime_filter_Ioc h

/-- sum_gcd_self_exactlyOne_Ioc. -/
theorem sum_gcd_self_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (f L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_gcd_self_filter_Ioc

/-- sum_gcd_le_card_mul_arm1Only_Ioc. -/
theorem sum_gcd_le_card_mul_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_gcd_le_card_mul_filter_Ioc hc

/-- card_le_sum_gcd_arm1Only_Ioc. -/
theorem card_le_sum_gcd_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c :=
  card_le_sum_gcd_filter_Ioc hc

/-- sum_gcd_comm_arm1Only_Ioc. -/
theorem sum_gcd_comm_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd c (f L) :=
  sum_gcd_comm_filter_Ioc

/-- sum_gcd_add_self_arm1Only_Ioc. -/
theorem sum_gcd_add_self_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L + g L) (g L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_add_self_filter_Ioc

/-- sum_gcd_mul_left_arm1Only_Ioc. -/
theorem sum_gcd_mul_left_arm1Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (c * f L) (c * g L)) = c * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_mul_left_filter_Ioc

/-- sum_gcd_mul_lcm_arm1Only_Ioc. -/
theorem sum_gcd_mul_lcm_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c * Nat.lcm (f L) c) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_gcd_mul_lcm_filter_Ioc

/-- sum_lcm_le_arm1Only_Ioc. -/
theorem sum_lcm_le_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.lcm (f L) c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_lcm_le_filter_Ioc

/-- sum_gcd_eq_card_of_coprime_arm1Only_Ioc. -/
theorem sum_gcd_eq_card_of_coprime_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_gcd_eq_card_of_coprime_filter_Ioc h

/-- sum_gcd_self_arm1Only_Ioc. -/
theorem sum_gcd_self_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_gcd_self_filter_Ioc

/-- sum_gcd_le_card_mul_arm2Only_Ioc. -/
theorem sum_gcd_le_card_mul_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_gcd_le_card_mul_filter_Ioc hc

/-- card_le_sum_gcd_arm2Only_Ioc. -/
theorem card_le_sum_gcd_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c :=
  card_le_sum_gcd_filter_Ioc hc

/-- sum_gcd_comm_arm2Only_Ioc. -/
theorem sum_gcd_comm_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd c (f L) :=
  sum_gcd_comm_filter_Ioc

/-- sum_gcd_add_self_arm2Only_Ioc. -/
theorem sum_gcd_add_self_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L + g L) (g L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_add_self_filter_Ioc

/-- sum_gcd_mul_left_arm2Only_Ioc. -/
theorem sum_gcd_mul_left_arm2Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (c * f L) (c * g L)) = c * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (g L) :=
  sum_gcd_mul_left_filter_Ioc

/-- sum_gcd_mul_lcm_arm2Only_Ioc. -/
theorem sum_gcd_mul_lcm_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c * Nat.lcm (f L) c) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_gcd_mul_lcm_filter_Ioc

/-- sum_lcm_le_arm2Only_Ioc. -/
theorem sum_lcm_le_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.lcm (f L) c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * c :=
  sum_lcm_le_filter_Ioc

/-- sum_gcd_eq_card_of_coprime_arm2Only_Ioc. -/
theorem sum_gcd_eq_card_of_coprime_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) c) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_gcd_eq_card_of_coprime_filter_Ioc h

/-- sum_gcd_self_arm2Only_Ioc. -/
theorem sum_gcd_self_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.gcd (f L) (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_gcd_self_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_gcd_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_gcd_filter_Ioc

#print axioms B17SlopeTests.sum_gcd_comm_filter_Ioc

#print axioms B17SlopeTests.sum_gcd_add_self_filter_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_left_filter_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_lcm_filter_Ioc

#print axioms B17SlopeTests.sum_lcm_le_filter_Ioc

#print axioms B17SlopeTests.sum_gcd_eq_card_of_coprime_filter_Ioc

#print axioms B17SlopeTests.sum_gcd_self_filter_Ioc

#print axioms B17SlopeTests.sum_gcd_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_gcd_arm1_Ioc

#print axioms B17SlopeTests.sum_gcd_comm_arm1_Ioc

#print axioms B17SlopeTests.sum_gcd_add_self_arm1_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_left_arm1_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_lcm_arm1_Ioc

#print axioms B17SlopeTests.sum_lcm_le_arm1_Ioc

#print axioms B17SlopeTests.sum_gcd_eq_card_of_coprime_arm1_Ioc

#print axioms B17SlopeTests.sum_gcd_self_arm1_Ioc

#print axioms B17SlopeTests.sum_gcd_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_gcd_arm2_Ioc

#print axioms B17SlopeTests.sum_gcd_comm_arm2_Ioc

#print axioms B17SlopeTests.sum_gcd_add_self_arm2_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_left_arm2_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_lcm_arm2_Ioc

#print axioms B17SlopeTests.sum_lcm_le_arm2_Ioc

#print axioms B17SlopeTests.sum_gcd_eq_card_of_coprime_arm2_Ioc

#print axioms B17SlopeTests.sum_gcd_self_arm2_Ioc

#print axioms B17SlopeTests.sum_gcd_le_card_mul_either_Ioc

#print axioms B17SlopeTests.card_le_sum_gcd_either_Ioc

#print axioms B17SlopeTests.sum_gcd_comm_either_Ioc

#print axioms B17SlopeTests.sum_gcd_add_self_either_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_left_either_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_lcm_either_Ioc

#print axioms B17SlopeTests.sum_lcm_le_either_Ioc

#print axioms B17SlopeTests.sum_gcd_eq_card_of_coprime_either_Ioc

#print axioms B17SlopeTests.sum_gcd_self_either_Ioc

#print axioms B17SlopeTests.sum_gcd_le_card_mul_both_Ioc

#print axioms B17SlopeTests.card_le_sum_gcd_both_Ioc

#print axioms B17SlopeTests.sum_gcd_comm_both_Ioc

#print axioms B17SlopeTests.sum_gcd_add_self_both_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_left_both_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_lcm_both_Ioc

#print axioms B17SlopeTests.sum_lcm_le_both_Ioc

#print axioms B17SlopeTests.sum_gcd_eq_card_of_coprime_both_Ioc

#print axioms B17SlopeTests.sum_gcd_self_both_Ioc

#print axioms B17SlopeTests.sum_gcd_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_gcd_neither_Ioc

#print axioms B17SlopeTests.sum_gcd_comm_neither_Ioc

#print axioms B17SlopeTests.sum_gcd_add_self_neither_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_left_neither_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_lcm_neither_Ioc

#print axioms B17SlopeTests.sum_lcm_le_neither_Ioc

#print axioms B17SlopeTests.sum_gcd_eq_card_of_coprime_neither_Ioc

#print axioms B17SlopeTests.sum_gcd_self_neither_Ioc

#print axioms B17SlopeTests.sum_gcd_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_gcd_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_gcd_comm_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_gcd_add_self_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_left_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_lcm_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_lcm_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_gcd_eq_card_of_coprime_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_gcd_self_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_gcd_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_gcd_arm1Only_Ioc

#print axioms B17SlopeTests.sum_gcd_comm_arm1Only_Ioc

#print axioms B17SlopeTests.sum_gcd_add_self_arm1Only_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_left_arm1Only_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_lcm_arm1Only_Ioc

#print axioms B17SlopeTests.sum_lcm_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_gcd_eq_card_of_coprime_arm1Only_Ioc

#print axioms B17SlopeTests.sum_gcd_self_arm1Only_Ioc

#print axioms B17SlopeTests.sum_gcd_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_gcd_arm2Only_Ioc

#print axioms B17SlopeTests.sum_gcd_comm_arm2Only_Ioc

#print axioms B17SlopeTests.sum_gcd_add_self_arm2Only_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_left_arm2Only_Ioc

#print axioms B17SlopeTests.sum_gcd_mul_lcm_arm2Only_Ioc

#print axioms B17SlopeTests.sum_lcm_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_gcd_eq_card_of_coprime_arm2Only_Ioc

#print axioms B17SlopeTests.sum_gcd_self_arm2Only_Ioc
