import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumProduct

/-!
# B17 slope tests: variance and shift identities for phase sums

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp and product bounds of arbitrary nonnegative
weights over each arm phase in a horizon window.  Here are the
exact shift / variance algebra identities for arbitrary weights
`f g : ℕ → ℕ` and a constant `c`: shifting a weight by `c`
inside a square, squaring a sum of two weights, the truncated
squared difference identity
`(f-g)^2 + (g-f)^2 + 2fg = f^2 + g^2`, shifting one factor of
a product, the complement sum under a pointwise bound, and the
max/min decompositions of a weight.  This is not another fixed
moment: both weights and the shift are arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: shifting a weight by a constant inside a square. -/
theorem sum_add_const_sq_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L + c) ^ 2) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L ^ 2) +
        2 * c * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L +
        (Finset.filter p (Finset.Ioc J K)).card * c ^ 2 := by
  have h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L + c) ^ 2 = f L ^ 2 + (2 * c) * f L + c ^ 2 :=
    fun L _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, Nat.cast_id]

/-- Generic: squaring a sum of two weights. -/
theorem sum_add_sq_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L + g L) ^ 2) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L ^ 2) +
        2 * (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * g L) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L ^ 2 := by
  have h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L + g L) ^ 2 = f L ^ 2 + 2 * (f L * g L) + g L ^ 2 :=
    fun L _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Generic: truncated squared difference identity. -/
theorem sum_sub_sq_add_two_mul_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ((f L - g L) ^ 2 + (g L - f L) ^ 2)) +
      2 * (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * g L) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L ^ 2) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L ^ 2 := by
  have key : ∀ a b : ℕ,
      ((a - b) ^ 2 + (b - a) ^ 2) + 2 * (a * b) = a ^ 2 + b ^ 2 := by
    intro a b
    rcases le_total a b with h | h
    · obtain ⟨d, rfl⟩ := Nat.le.dest h
      simp [Nat.sub_eq_zero_of_le (Nat.le_add_right a d)]
      ring
    · obtain ⟨d, rfl⟩ := Nat.le.dest h
      simp [Nat.sub_eq_zero_of_le (Nat.le_add_right b d)]
      ring
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          ((f L - g L) ^ 2 + (g L - f L) ^ 2)) +
        2 * (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * g L)
      = ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (((f L - g L) ^ 2 + (g L - f L) ^ 2) +
            2 * (f L * g L)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (f L ^ 2 + g L ^ 2) :=
        Finset.sum_congr rfl (fun L _ => key (f L) (g L))
    _ = (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L ^ 2) +
          ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L ^ 2 :=
        Finset.sum_add_distrib

/-- Generic: shifting one factor of a product weight. -/
theorem sum_mul_add_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * (g L + c)) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * g L) +
        c * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  have h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L * (g L + c) = f L * g L + c * f L :=
    fun L _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- Generic: complement sum under a pointwise bound. -/
theorem sum_const_sub_add_sum_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ c) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (c - f L)) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L =
      (Finset.filter p (Finset.Ioc J K)).card * c := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (c - f L)) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L
      = ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          ((c - f L) + f L) :=
        (Finset.sum_add_distrib).symm
    _ = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), c :=
        Finset.sum_congr rfl
          (fun L hL => Nat.sub_add_cancel (h L hL))
    _ = (Finset.filter p (Finset.Ioc J K)).card * c := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- Generic: excess over `g` plus `g` is the pointwise max. -/
theorem sum_sub_add_sum_eq_sum_max_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L - g L)) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), max (f L) (g L) := by
  have key : ∀ a b : ℕ, (a - b) + b = max a b := by
    intro a b
    rcases le_total a b with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, max_eq_right h]
    · rw [Nat.sub_add_cancel h, max_eq_left h]
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L - g L)) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L
      = ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          ((f L - g L) + g L) :=
        (Finset.sum_add_distrib).symm
    _ = ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          max (f L) (g L) :=
        Finset.sum_congr rfl (fun L _ => key (f L) (g L))

/-- Generic: pointwise min plus excess over `g` is `f`. -/
theorem sum_min_add_sum_sub_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), min (f L) (g L)) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L - g L) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  have key : ∀ a b : ℕ, min a b + (a - b) = a := by
    intro a b
    rcases le_total a b with h | h
    · rw [min_eq_left h, Nat.sub_eq_zero_of_le h, Nat.add_zero]
    · rw [min_eq_right h, Nat.add_sub_cancel' h]
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), min (f L) (g L)) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L - g L)
      = ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (min (f L) (g L) + (f L - g L)) :=
        (Finset.sum_add_distrib).symm
    _ = ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
        Finset.sum_congr rfl (fun L _ => key (f L) (g L))

/-- Generic: both excesses plus twice the min is `f + g`. -/
theorem sum_sub_add_sum_sub_add_two_mul_sum_min_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L - g L)) +
        (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (g L - f L)) +
        2 * (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          min (f L) (g L)) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L := by
  have key : ∀ a b : ℕ,
      ((a - b) + (b - a)) + 2 * min a b = a + b := by
    intro a b
    rcases le_total a b with h | h
    · obtain ⟨d, rfl⟩ := Nat.le.dest h
      simp [Nat.sub_eq_zero_of_le (Nat.le_add_right a d),
        min_eq_left (Nat.le_add_right a d)]
      ring
    · obtain ⟨d, rfl⟩ := Nat.le.dest h
      simp [Nat.sub_eq_zero_of_le (Nat.le_add_right b d),
        min_eq_right (Nat.le_add_right b d)]
      ring
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L - g L)) +
        (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (g L - f L)) +
        2 * (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          min (f L) (g L))
      = ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (((f L - g L) + (g L - f L)) + 2 * min (f L) (g L)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
    _ = ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L + g L) :=
        Finset.sum_congr rfl (fun L _ => key (f L) (g L))
    _ = (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) +
          ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L :=
        Finset.sum_add_distrib


/-- sum_add_const_sq_arm1_Ioc. -/
theorem sum_add_const_sq_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + c) ^ 2) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * c * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L + (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * c ^ 2 :=
  sum_add_const_sq_filter_Ioc

/-- sum_add_sq_arm1_Ioc. -/
theorem sum_add_sq_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + g L) ^ 2) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * g L) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_add_sq_filter_Ioc

/-- sum_sub_sq_add_two_mul_arm1_Ioc. -/
theorem sum_sub_sq_add_two_mul_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ((f L - g L) ^ 2 + (g L - f L) ^ 2)) + 2 * (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * g L) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_sub_sq_add_two_mul_filter_Ioc

/-- sum_mul_add_const_arm1_Ioc. -/
theorem sum_mul_add_const_arm1_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * (g L + c)) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * g L) + c * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_add_const_filter_Ioc

/-- sum_const_sub_add_sum_arm1_Ioc. -/
theorem sum_const_sub_add_sum_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (c - f L)) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_const_sub_add_sum_filter_Ioc h

/-- sum_sub_add_sum_eq_sum_max_arm1_Ioc. -/
theorem sum_sub_add_sum_eq_sum_max_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L - g L)) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), max (f L) (g L) :=
  sum_sub_add_sum_eq_sum_max_filter_Ioc

/-- sum_min_add_sum_sub_arm1_Ioc. -/
theorem sum_min_add_sum_sub_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L - g L) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_min_add_sum_sub_filter_Ioc

/-- sum_sub_add_sum_sub_add_two_mul_sum_min_arm1_Ioc. -/
theorem sum_sub_add_sum_sub_add_two_mul_sum_min_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (g L - f L)) + 2 * (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L :=
  sum_sub_add_sum_sub_add_two_mul_sum_min_filter_Ioc

/-- sum_add_const_sq_arm2_Ioc. -/
theorem sum_add_const_sq_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + c) ^ 2) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * c * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L + (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * c ^ 2 :=
  sum_add_const_sq_filter_Ioc

/-- sum_add_sq_arm2_Ioc. -/
theorem sum_add_sq_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + g L) ^ 2) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * g L) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_add_sq_filter_Ioc

/-- sum_sub_sq_add_two_mul_arm2_Ioc. -/
theorem sum_sub_sq_add_two_mul_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ((f L - g L) ^ 2 + (g L - f L) ^ 2)) + 2 * (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * g L) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_sub_sq_add_two_mul_filter_Ioc

/-- sum_mul_add_const_arm2_Ioc. -/
theorem sum_mul_add_const_arm2_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * (g L + c)) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * g L) + c * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_add_const_filter_Ioc

/-- sum_const_sub_add_sum_arm2_Ioc. -/
theorem sum_const_sub_add_sum_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (c - f L)) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_const_sub_add_sum_filter_Ioc h

/-- sum_sub_add_sum_eq_sum_max_arm2_Ioc. -/
theorem sum_sub_add_sum_eq_sum_max_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L - g L)) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), max (f L) (g L) :=
  sum_sub_add_sum_eq_sum_max_filter_Ioc

/-- sum_min_add_sum_sub_arm2_Ioc. -/
theorem sum_min_add_sum_sub_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L - g L) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_min_add_sum_sub_filter_Ioc

/-- sum_sub_add_sum_sub_add_two_mul_sum_min_arm2_Ioc. -/
theorem sum_sub_add_sum_sub_add_two_mul_sum_min_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (g L - f L)) + 2 * (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L :=
  sum_sub_add_sum_sub_add_two_mul_sum_min_filter_Ioc

/-- sum_add_const_sq_either_Ioc. -/
theorem sum_add_const_sq_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + c) ^ 2) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * c * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L + (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * c ^ 2 :=
  sum_add_const_sq_filter_Ioc

/-- sum_add_sq_either_Ioc. -/
theorem sum_add_sq_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + g L) ^ 2) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * g L) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_add_sq_filter_Ioc

/-- sum_sub_sq_add_two_mul_either_Ioc. -/
theorem sum_sub_sq_add_two_mul_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ((f L - g L) ^ 2 + (g L - f L) ^ 2)) + 2 * (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * g L) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_sub_sq_add_two_mul_filter_Ioc

/-- sum_mul_add_const_either_Ioc. -/
theorem sum_mul_add_const_either_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * (g L + c)) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * g L) + c * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_add_const_filter_Ioc

/-- sum_const_sub_add_sum_either_Ioc. -/
theorem sum_const_sub_add_sum_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (c - f L)) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_const_sub_add_sum_filter_Ioc h

/-- sum_sub_add_sum_eq_sum_max_either_Ioc. -/
theorem sum_sub_add_sum_eq_sum_max_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), max (f L) (g L) :=
  sum_sub_add_sum_eq_sum_max_filter_Ioc

/-- sum_min_add_sum_sub_either_Ioc. -/
theorem sum_min_add_sum_sub_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L - g L) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_min_add_sum_sub_filter_Ioc

/-- sum_sub_add_sum_sub_add_two_mul_sum_min_either_Ioc. -/
theorem sum_sub_add_sum_sub_add_two_mul_sum_min_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (g L - f L)) + 2 * (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L :=
  sum_sub_add_sum_sub_add_two_mul_sum_min_filter_Ioc

/-- sum_add_const_sq_both_Ioc. -/
theorem sum_add_const_sq_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + c) ^ 2) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * c * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L + (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * c ^ 2 :=
  sum_add_const_sq_filter_Ioc

/-- sum_add_sq_both_Ioc. -/
theorem sum_add_sq_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + g L) ^ 2) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * g L) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_add_sq_filter_Ioc

/-- sum_sub_sq_add_two_mul_both_Ioc. -/
theorem sum_sub_sq_add_two_mul_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ((f L - g L) ^ 2 + (g L - f L) ^ 2)) + 2 * (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * g L) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_sub_sq_add_two_mul_filter_Ioc

/-- sum_mul_add_const_both_Ioc. -/
theorem sum_mul_add_const_both_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * (g L + c)) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * g L) + c * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_add_const_filter_Ioc

/-- sum_const_sub_add_sum_both_Ioc. -/
theorem sum_const_sub_add_sum_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (c - f L)) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_const_sub_add_sum_filter_Ioc h

/-- sum_sub_add_sum_eq_sum_max_both_Ioc. -/
theorem sum_sub_add_sum_eq_sum_max_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), max (f L) (g L) :=
  sum_sub_add_sum_eq_sum_max_filter_Ioc

/-- sum_min_add_sum_sub_both_Ioc. -/
theorem sum_min_add_sum_sub_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L - g L) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_min_add_sum_sub_filter_Ioc

/-- sum_sub_add_sum_sub_add_two_mul_sum_min_both_Ioc. -/
theorem sum_sub_add_sum_sub_add_two_mul_sum_min_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (g L - f L)) + 2 * (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L :=
  sum_sub_add_sum_sub_add_two_mul_sum_min_filter_Ioc

/-- sum_add_const_sq_neither_Ioc. -/
theorem sum_add_const_sq_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + c) ^ 2) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * c * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L + (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * c ^ 2 :=
  sum_add_const_sq_filter_Ioc

/-- sum_add_sq_neither_Ioc. -/
theorem sum_add_sq_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + g L) ^ 2) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * g L) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_add_sq_filter_Ioc

/-- sum_sub_sq_add_two_mul_neither_Ioc. -/
theorem sum_sub_sq_add_two_mul_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ((f L - g L) ^ 2 + (g L - f L) ^ 2)) + 2 * (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * g L) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_sub_sq_add_two_mul_filter_Ioc

/-- sum_mul_add_const_neither_Ioc. -/
theorem sum_mul_add_const_neither_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * (g L + c)) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * g L) + c * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_add_const_filter_Ioc

/-- sum_const_sub_add_sum_neither_Ioc. -/
theorem sum_const_sub_add_sum_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (c - f L)) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_const_sub_add_sum_filter_Ioc h

/-- sum_sub_add_sum_eq_sum_max_neither_Ioc. -/
theorem sum_sub_add_sum_eq_sum_max_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), max (f L) (g L) :=
  sum_sub_add_sum_eq_sum_max_filter_Ioc

/-- sum_min_add_sum_sub_neither_Ioc. -/
theorem sum_min_add_sum_sub_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L - g L) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_min_add_sum_sub_filter_Ioc

/-- sum_sub_add_sum_sub_add_two_mul_sum_min_neither_Ioc. -/
theorem sum_sub_add_sum_sub_add_two_mul_sum_min_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (g L - f L)) + 2 * (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L :=
  sum_sub_add_sum_sub_add_two_mul_sum_min_filter_Ioc

/-- sum_add_const_sq_exactlyOne_Ioc. -/
theorem sum_add_const_sq_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + c) ^ 2) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * c * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L + (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * c ^ 2 :=
  sum_add_const_sq_filter_Ioc

/-- sum_add_sq_exactlyOne_Ioc. -/
theorem sum_add_sq_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + g L) ^ 2) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * g L) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_add_sq_filter_Ioc

/-- sum_sub_sq_add_two_mul_exactlyOne_Ioc. -/
theorem sum_sub_sq_add_two_mul_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ((f L - g L) ^ 2 + (g L - f L) ^ 2)) + 2 * (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * g L) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_sub_sq_add_two_mul_filter_Ioc

/-- sum_mul_add_const_exactlyOne_Ioc. -/
theorem sum_mul_add_const_exactlyOne_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * (g L + c)) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * g L) + c * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_add_const_filter_Ioc

/-- sum_const_sub_add_sum_exactlyOne_Ioc. -/
theorem sum_const_sub_add_sum_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (c - f L)) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_const_sub_add_sum_filter_Ioc h

/-- sum_sub_add_sum_eq_sum_max_exactlyOne_Ioc. -/
theorem sum_sub_add_sum_eq_sum_max_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), max (f L) (g L) :=
  sum_sub_add_sum_eq_sum_max_filter_Ioc

/-- sum_min_add_sum_sub_exactlyOne_Ioc. -/
theorem sum_min_add_sum_sub_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L - g L) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_min_add_sum_sub_filter_Ioc

/-- sum_sub_add_sum_sub_add_two_mul_sum_min_exactlyOne_Ioc. -/
theorem sum_sub_add_sum_sub_add_two_mul_sum_min_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (g L - f L)) + 2 * (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L :=
  sum_sub_add_sum_sub_add_two_mul_sum_min_filter_Ioc

/-- sum_add_const_sq_arm1Only_Ioc. -/
theorem sum_add_const_sq_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + c) ^ 2) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * c * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L + (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * c ^ 2 :=
  sum_add_const_sq_filter_Ioc

/-- sum_add_sq_arm1Only_Ioc. -/
theorem sum_add_sq_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + g L) ^ 2) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_add_sq_filter_Ioc

/-- sum_sub_sq_add_two_mul_arm1Only_Ioc. -/
theorem sum_sub_sq_add_two_mul_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ((f L - g L) ^ 2 + (g L - f L) ^ 2)) + 2 * (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_sub_sq_add_two_mul_filter_Ioc

/-- sum_mul_add_const_arm1Only_Ioc. -/
theorem sum_mul_add_const_arm1Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * (g L + c)) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) + c * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_add_const_filter_Ioc

/-- sum_const_sub_add_sum_arm1Only_Ioc. -/
theorem sum_const_sub_add_sum_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (c - f L)) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_const_sub_add_sum_filter_Ioc h

/-- sum_sub_add_sum_eq_sum_max_arm1Only_Ioc. -/
theorem sum_sub_add_sum_eq_sum_max_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), max (f L) (g L) :=
  sum_sub_add_sum_eq_sum_max_filter_Ioc

/-- sum_min_add_sum_sub_arm1Only_Ioc. -/
theorem sum_min_add_sum_sub_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L - g L) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_min_add_sum_sub_filter_Ioc

/-- sum_sub_add_sum_sub_add_two_mul_sum_min_arm1Only_Ioc. -/
theorem sum_sub_add_sum_sub_add_two_mul_sum_min_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (g L - f L)) + 2 * (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L :=
  sum_sub_add_sum_sub_add_two_mul_sum_min_filter_Ioc

/-- sum_add_const_sq_arm2Only_Ioc. -/
theorem sum_add_const_sq_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + c) ^ 2) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * c * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L + (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * c ^ 2 :=
  sum_add_const_sq_filter_Ioc

/-- sum_add_sq_arm2Only_Ioc. -/
theorem sum_add_sq_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + g L) ^ 2) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + 2 * (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_add_sq_filter_Ioc

/-- sum_sub_sq_add_two_mul_arm2Only_Ioc. -/
theorem sum_sub_sq_add_two_mul_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ((f L - g L) ^ 2 + (g L - f L) ^ 2)) + 2 * (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_sub_sq_add_two_mul_filter_Ioc

/-- sum_mul_add_const_arm2Only_Ioc. -/
theorem sum_mul_add_const_arm2Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * (g L + c)) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) + c * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_add_const_filter_Ioc

/-- sum_const_sub_add_sum_arm2Only_Ioc. -/
theorem sum_const_sub_add_sum_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (c - f L)) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_const_sub_add_sum_filter_Ioc h

/-- sum_sub_add_sum_eq_sum_max_arm2Only_Ioc. -/
theorem sum_sub_add_sum_eq_sum_max_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), max (f L) (g L) :=
  sum_sub_add_sum_eq_sum_max_filter_Ioc

/-- sum_min_add_sum_sub_arm2Only_Ioc. -/
theorem sum_min_add_sum_sub_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L - g L) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_min_add_sum_sub_filter_Ioc

/-- sum_sub_add_sum_sub_add_two_mul_sum_min_arm2Only_Ioc. -/
theorem sum_sub_add_sum_sub_add_two_mul_sum_min_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (g L - f L)) + 2 * (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L :=
  sum_sub_add_sum_sub_add_two_mul_sum_min_filter_Ioc

#print axioms sum_add_const_sq_filter_Ioc
#print axioms sum_add_sq_filter_Ioc
#print axioms sum_sub_sq_add_two_mul_filter_Ioc
#print axioms sum_mul_add_const_filter_Ioc
#print axioms sum_const_sub_add_sum_filter_Ioc
#print axioms sum_sub_add_sum_eq_sum_max_filter_Ioc
#print axioms sum_min_add_sum_sub_filter_Ioc
#print axioms sum_sub_add_sum_sub_add_two_mul_sum_min_filter_Ioc
#print axioms sum_sub_sq_add_two_mul_both_Ioc

end B17SlopeTests
