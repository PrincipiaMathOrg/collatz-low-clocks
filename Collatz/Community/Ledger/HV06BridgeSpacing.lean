import Mathlib
import Collatz.Community.Ledger.BranchEditTransport

/-!
# HV06: spacing across two matched runs and fixed bridges

Supporting result for EXISTING native task lean-8fcabe630761, in the existing
Last Exit route. This file does not introduce a route or a new proof target.

Fixed affine bridges and two matched runs give the exact product divisibility
3^(j+u+v) | (2^s 3^v - 2^t 3^u)(z-z'). The modulus/gcd reduction gives a
positive integer lattice and a sharp finite interval count. Actual common
word certificates derive the input congruences and the fixed output difference.
Unequal odd counts improve the ternary divisor to 3^(j+max(u,v)).

These statements count distinct bridge-entrance labels. They do not claim a
bound for all original-source multiplicities or settle the full HV06 paired
mass problem, its equal-slope subcase, or either original Collatz obligation.
-/

set_option maxHeartbeats 2000000

/-! Component: BridgeArithmetic -/

/-! # Exact arithmetic for two matched runs across an unequal-slope bridge

The additive bridge constants agree between the two copies. Equality of the
output differences lets us factor the difference of the two incoming matched
differences without any positivity or nonvanishing assumptions.
-/

namespace CollatzConjecture.HV06BridgeSpacing

/-- Subtract both copies of each bridge equation and cancel the common output
difference. This is the exact identity underlying the ternary spacing bound. -/
theorem bridge_difference_identity
    {x y x' y' z w z' w' c d : ℤ} {s t u v : ℕ}
    (hz : (2 : ℤ) ^ s * z = 3 ^ u * x + c)
    (hw : (2 : ℤ) ^ t * w = 3 ^ v * y + d)
    (hz' : (2 : ℤ) ^ s * z' = 3 ^ u * x' + c)
    (hw' : (2 : ℤ) ^ t * w' = 3 ^ v * y' + d)
    (hgap : w - z = w' - z') :
    ((2 : ℤ) ^ s * 3 ^ v - 2 ^ t * 3 ^ u) * (z - z') =
      3 ^ (u + v) * ((x - y) - (x' - y')) := by
  have hdz : (2 : ℤ) ^ s * (z - z') = 3 ^ u * (x - x') := by
    linear_combination hz - hz'
  have hdw : (2 : ℤ) ^ t * (w - w') = 3 ^ v * (y - y') := by
    linear_combination hw - hw'
  have hsame : w - w' = z - z' := by linarith
  rw [hsame] at hdw
  calc
    _ = (3 : ℤ) ^ v * (2 ^ s * (z - z')) -
        3 ^ u * (2 ^ t * (z - z')) := by ring
    _ = (3 : ℤ) ^ v * (3 ^ u * (x - x')) -
        3 ^ u * (3 ^ v * (y - y')) := by rw [hdz, hdw]
    _ = _ := by rw [pow_add]; ring

/-- Incoming agreement to `j` ternary digits in both configurations forces
the stated extra divisibility of their common-output spacing. -/
theorem bridge_spacing_dvd
    {x y x' y' z w z' w' c d : ℤ} {j s t u v : ℕ}
    (hA : (3 : ℤ) ^ j ∣ x - y)
    (hA' : (3 : ℤ) ^ j ∣ x' - y')
    (hz : (2 : ℤ) ^ s * z = 3 ^ u * x + c)
    (hw : (2 : ℤ) ^ t * w = 3 ^ v * y + d)
    (hz' : (2 : ℤ) ^ s * z' = 3 ^ u * x' + c)
    (hw' : (2 : ℤ) ^ t * w' = 3 ^ v * y' + d)
    (hgap : w - z = w' - z') :
    (3 : ℤ) ^ (j + u + v) ∣
      (2 ^ s * 3 ^ v - 2 ^ t * 3 ^ u) * (z - z') := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hA'
  refine ⟨a - b, ?_⟩
  calc
    _ = (3 : ℤ) ^ (u + v) * ((x - y) - (x' - y')) :=
      bridge_difference_identity hz hw hz' hw' hgap
    _ = (3 : ℤ) ^ (u + v) * (3 ^ j * (a - b)) := by rw [ha, hb]; ring
    _ = _ := by simp only [pow_add]; ring

end CollatzConjecture.HV06BridgeSpacing

/-! Component: BridgeLattice -/

/-! # The exact lattice forced by a product congruence

The coefficient may vanish or have either sign.  A positive modulus still
gives a positive reduced lattice step; a vanishing coefficient gives step one.
The finite counting statements concern signed integer sets and introduce no
orbit-density or mass assumption.
-/

namespace CollatzConjecture.HV06BridgeSpacing

/-- The exact spacing left after removing the common divisor of a modulus
and a signed coefficient. -/
def latticeStep (M : ℕ) (A : ℤ) : ℕ := M / Nat.gcd M A.natAbs

theorem latticeStep_pos {M : ℕ} (hM : 0 < M) (A : ℤ) :
    0 < latticeStep M A :=
  Nat.div_gcd_pos_of_pos_left _ hM

/-- A nonzero coefficient can reduce the modulus by at most its absolute
size. This estimate also holds at modulus zero. -/
theorem modulus_le_latticeStep_mul_natAbs (M : ℕ) {A : ℤ} (hA : A ≠ 0) :
    M ≤ latticeStep M A * A.natAbs := by
  calc
    M = latticeStep M A * Nat.gcd M A.natAbs :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left M A.natAbs)).symm
    _ ≤ latticeStep M A * A.natAbs :=
      Nat.mul_le_mul_left _ (Nat.gcd_le_right M (Int.natAbs_pos.mpr hA))

/-- This cancellation is valid for every coefficient, including zero. -/
theorem dvd_mul_iff_latticeStep_dvd {M : ℕ} (hM : 0 < M) (A d : ℤ) :
    (M : ℤ) ∣ A * d ↔ (latticeStep M A : ℤ) ∣ d := by
  have hg : 0 < Nat.gcd M A.natAbs := Nat.gcd_pos_of_pos_left _ hM
  have hnat : M ∣ A.natAbs * d.natAbs ↔ latticeStep M A ∣ d.natAbs := by
    calc
      M ∣ A.natAbs * d.natAbs ↔ M ∣ Nat.gcd M A.natAbs * d.natAbs :=
        Nat.dvd_gcd_mul_iff_dvd_mul.symm
      _ ↔ Nat.gcd M A.natAbs * (M / Nat.gcd M A.natAbs) ∣
          Nat.gcd M A.natAbs * d.natAbs := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left M A.natAbs)]
      _ ↔ latticeStep M A ∣ d.natAbs := Nat.mul_dvd_mul_iff_left hg
  simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] using hnat

/-- The same exact reduction with the quotient written out. -/
theorem dvd_mul_iff_div_gcd_dvd {M : ℕ} (hM : 0 < M) (A d : ℤ) :
    (M : ℤ) ∣ A * d ↔ ((M / Nat.gcd M A.natAbs : ℕ) : ℤ) ∣ d :=
  dvd_mul_iff_latticeStep_dvd hM A d

@[simp] theorem latticeStep_zero {M : ℕ} (hM : 0 < M) :
    latticeStep M 0 = 1 := by
  simp only [latticeStep, Int.natAbs_zero, Nat.gcd_zero_right]
  exact Nat.div_self hM

@[simp] theorem latticeStep_one (A : ℤ) : latticeStep 1 A = 1 := by
  simp [latticeStep]

/-- Distinct points in one integer lattice are separated by its step. -/
theorem step_le_natAbs_of_dvd_sub {m : ℕ} {z z' : ℤ}
    (hdiv : (m : ℤ) ∣ z - z') (hne : z ≠ z') :
    m ≤ (z - z').natAbs := by
  simpa only [Int.natAbs_natCast] using
    Int.natAbs_le_of_dvd_ne_zero hdiv (sub_ne_zero.mpr hne)

theorem step_le_abs_of_dvd_sub {m : ℕ} {z z' : ℤ}
    (hdiv : (m : ℤ) ∣ z - z') (hne : z ≠ z') :
    (m : ℤ) ≤ |z - z'| := by
  have hZ : (m : ℤ) ≤ ((z - z').natAbs : ℤ) :=
    Int.ofNat_le.mpr (step_le_natAbs_of_dvd_sub hdiv hne)
  simpa only [Int.natCast_natAbs] using hZ

/-- Product congruence immediately gives the sharp reduced spacing. -/
theorem latticeStep_le_abs_sub {M : ℕ} (hM : 0 < M) (A : ℤ)
    {z z' : ℤ} (hdiv : (M : ℤ) ∣ A * (z - z')) (hne : z ≠ z') :
    (latticeStep M A : ℤ) ≤ |z - z'| :=
  step_le_abs_of_dvd_sub ((dvd_mul_iff_latticeStep_dvd hM A _).mp hdiv) hne

/-- A finite signed integer set contained in one residue class and of
diameter at most `W` has at most `W / m + 1` elements. -/
theorem card_le_div_add_one_of_dvd_differences
    (s : Finset ℤ) {m W : ℕ} (hm : 0 < m)
    (hdiv : ∀ z ∈ s, ∀ z' ∈ s, (m : ℤ) ∣ z - z')
    (hdiam : ∀ z ∈ s, ∀ z' ∈ s, (z - z').natAbs ≤ W) :
    s.card ≤ W / m + 1 := by
  classical
  obtain hs | hs := s.eq_empty_or_nonempty
  · simp [hs]
  let z0 : ℤ := s.min' hs
  have hz0 : z0 ∈ s := Finset.min'_mem _ _
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  let q : ℤ → ℤ := fun z => (z - z0) / (m : ℤ)
  have hmap : Set.MapsTo q s (Finset.Icc (0 : ℤ) ((W / m : ℕ) : ℤ)) := by
    intro z hz
    have hlow : 0 ≤ z - z0 := sub_nonneg.mpr (Finset.min'_le _ _ hz)
    have hupp : z - z0 ≤ (W : ℤ) :=
      Int.le_natAbs.trans (by exact_mod_cast hdiam z hz z0 hz0)
    apply Finset.mem_Icc.mpr
    constructor
    · exact Int.ediv_nonneg hlow hmZ.le
    · simpa only [Int.natCast_ediv] using Int.ediv_le_ediv hmZ hupp
  have hinj : Set.InjOn q s := by
    intro z hz z' hz' hq
    have hzq := Int.ediv_mul_cancel (hdiv z hz z0 hz0)
    have hz'q := Int.ediv_mul_cancel (hdiv z' hz' z0 hz0)
    change q z * (m : ℤ) = z - z0 at hzq
    change q z' * (m : ℤ) = z' - z0 at hz'q
    rw [hq] at hzq
    linarith
  have hc := Finset.card_le_card_of_injOn q hmap hinj
  simpa only [Int.card_Icc, sub_zero, Int.toNat_natCast_add_one] using hc

/-- Specialization of the finite count to the exact reduced lattice of a
coefficient congruence. -/
theorem card_le_div_latticeStep_add_one
    (s : Finset ℤ) {M W : ℕ} (hM : 0 < M) (A : ℤ)
    (hdiv : ∀ z ∈ s, ∀ z' ∈ s, (M : ℤ) ∣ A * (z - z'))
    (hdiam : ∀ z ∈ s, ∀ z' ∈ s, (z - z').natAbs ≤ W) :
    s.card ≤ W / latticeStep M A + 1 := by
  apply card_le_div_add_one_of_dvd_differences s (latticeStep_pos hM A) _ hdiam
  intro z hz z' hz'
  exact (dvd_mul_iff_latticeStep_dvd hM A _).mp (hdiv z hz z' hz')

end CollatzConjecture.HV06BridgeSpacing

/-! Component: BridgeCoefficient -/

/-! # Nonvanishing of unequal clock/odd-count bridge coefficients -/

namespace CollatzConjecture.HV06BridgeSpacing

private theorem factorization_two (a b : ℕ) :
    (2 ^ a * 3 ^ b : ℕ).factorization 2 = a := by
  rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.factorization_pow,
    Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 3)]

private theorem factorization_three (a b : ℕ) :
    (2 ^ a * 3 ^ b : ℕ).factorization 3 = b := by
  rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.factorization_pow,
    Nat.prime_three.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2)]

/-- Equality of the bridge slopes forces equality of both clock and odd
count, by the distinct prime factors two and three. -/
theorem bridge_coefficient_eq_zero_iff (s t u v : ℕ) :
    ((2 : ℤ) ^ s * 3 ^ v - 2 ^ t * 3 ^ u = 0) ↔ s = t ∧ u = v := by
  constructor
  · intro h
    have heq : (2 : ℤ) ^ s * 3 ^ v = 2 ^ t * 3 ^ u := sub_eq_zero.mp h
    have hnat : (2 ^ s * 3 ^ v : ℕ) = 2 ^ t * 3 ^ u := by exact_mod_cast heq
    have htwo := congrArg (fun n : ℕ => n.factorization 2) hnat
    have hthree := congrArg (fun n : ℕ => n.factorization 3) hnat
    rw [factorization_two, factorization_two] at htwo
    rw [factorization_three, factorization_three] at hthree
    exact ⟨htwo, hthree.symm⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Distinct `(clock, odd-count)` pairs give a nonzero bridge coefficient;
the nonvanishing is a conclusion, not an additional arithmetic premise. -/
theorem bridge_coefficient_ne_zero_of_pairs_ne {s t u v : ℕ}
    (hne : (s, u) ≠ (t, v)) :
    (2 : ℤ) ^ s * 3 ^ v - 2 ^ t * 3 ^ u ≠ 0 := by
  intro h
  obtain ⟨rfl, rfl⟩ := (bridge_coefficient_eq_zero_iff s t u v).mp h
  exact hne rfl

private theorem bridge_spacing_of_counts_lt {j s t u v : ℕ} {δ : ℤ}
    (huv : u < v)
    (hdiv : (3 : ℤ) ^ (j + u + v) ∣
      (2 ^ s * 3 ^ v - 2 ^ t * 3 ^ u) * δ) :
    (3 : ℤ) ^ (j + v) ∣ δ := by
  let R : ℤ := 2 ^ s * 3 ^ (v - u) - 2 ^ t
  have hpower : (3 : ℤ) ^ v = 3 ^ u * 3 ^ (v - u) := by
    rw [← pow_add, Nat.add_sub_of_le huv.le]
  have hcoef : (2 : ℤ) ^ s * 3 ^ v - 2 ^ t * 3 ^ u = 3 ^ u * R := by
    rw [hpower]
    dsimp [R]
    ring
  have hmul : (3 : ℤ) ^ (j + v) ∣ R * δ := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero u (by norm_num : (3 : ℤ) ≠ 0))).mp
    rw [hcoef] at hdiv
    convert hdiv using 1 <;> (try simp only [pow_add]) <;> ring
  have hunit : IsCoprime (3 : ℤ) ((2 : ℤ) ^ t) :=
    (show IsCoprime (3 : ℤ) 2 from by decide).pow_right
  have hthree : (3 : ℤ) ∣ (2 : ℤ) ^ s * 3 ^ (v - u) :=
    dvd_mul_of_dvd_right (dvd_pow_self (3 : ℤ) (by omega)) _
  obtain ⟨q, hq⟩ := hthree
  have hcop : IsCoprime (3 : ℤ) R := by
    dsimp [R]
    rw [hq, sub_eq_add_neg]
    exact hunit.neg_right.mul_add_left_right q
  exact (hcop.pow_left (m := j + v)).dvd_of_dvd_mul_left hmul

/-- Unequal odd counts give exact prime-three cancellation of the bridge
coefficient's common factor. No equal-count valuation estimate is needed. -/
theorem three_pow_dvd_spacing_of_unequal_counts {j s t u v : ℕ} {δ : ℤ}
    (hne : u ≠ v)
    (hdiv : (3 : ℤ) ^ (j + u + v) ∣
      (2 ^ s * 3 ^ v - 2 ^ t * 3 ^ u) * δ) :
    (3 : ℤ) ^ (j + max u v) ∣ δ := by
  rcases lt_or_gt_of_ne hne with huv | hvu
  · simpa only [max_eq_right huv.le] using bridge_spacing_of_counts_lt huv hdiv
  · have hdiv' : (3 : ℤ) ^ (j + v + u) ∣
        (2 ^ t * 3 ^ u - 2 ^ s * 3 ^ v) * δ := by
      convert (dvd_neg.mpr hdiv) using 1 <;> (try simp only [pow_add]) <;> ring
    simpa only [max_eq_left hvu.le] using bridge_spacing_of_counts_lt hvu hdiv'

end CollatzConjecture.HV06BridgeSpacing

/-! Component: BridgeEndpoints -/

namespace CollatzConjecture.HV06BridgeSpacing

/-- The exact positive lattice step at the entrance to the second matched run. -/
def bridgeIndex (j s t u v : ℕ) : ℕ :=
  latticeStep (3 ^ (j + u + v)) ((2 : ℤ) ^ s * 3 ^ v - 2 ^ t * 3 ^ u)

theorem bridgeIndex_pos (j s t u v : ℕ) : 0 < bridgeIndex j s t u v :=
  latticeStep_pos (by positivity) _

/-- The full original bridge hypotheses imply the exact reduced congruence. -/
theorem bridge_index_dvd
    {x y x' y' z w z' w' c d : ℤ} {j s t u v : ℕ}
    (hA : (3 : ℤ) ^ j ∣ x - y)
    (hA' : (3 : ℤ) ^ j ∣ x' - y')
    (hz : (2 : ℤ) ^ s * z = 3 ^ u * x + c)
    (hw : (2 : ℤ) ^ t * w = 3 ^ v * y + d)
    (hz' : (2 : ℤ) ^ s * z' = 3 ^ u * x' + c)
    (hw' : (2 : ℤ) ^ t * w' = 3 ^ v * y' + d)
    (hgap : w - z = w' - z') :
    (bridgeIndex j s t u v : ℤ) ∣ z - z' := by
  apply (dvd_mul_iff_latticeStep_dvd (by positivity : 0 < (3 : ℕ) ^ (j + u + v)) _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    bridge_spacing_dvd hA hA' hz hw hz' hw' hgap

theorem bridge_index_le_abs
    {x y x' y' z w z' w' c d : ℤ} {j s t u v : ℕ}
    (hA : (3 : ℤ) ^ j ∣ x - y)
    (hA' : (3 : ℤ) ^ j ∣ x' - y')
    (hz : (2 : ℤ) ^ s * z = 3 ^ u * x + c)
    (hw : (2 : ℤ) ^ t * w = 3 ^ v * y + d)
    (hz' : (2 : ℤ) ^ s * z' = 3 ^ u * x' + c)
    (hw' : (2 : ℤ) ^ t * w' = 3 ^ v * y' + d)
    (hgap : w - z = w' - z') (hne : z ≠ z') :
    (bridgeIndex j s t u v : ℤ) ≤ |z - z'| :=
  step_le_abs_of_dvd_sub (bridge_index_dvd hA hA' hz hw hz' hw' hgap) hne

/-- Only the endpoint states of the two bridges are counted here. Prefix
word histories or original physical sources can have further multiplicity. -/
def CompatibleEndpoint (j s t u v : ℕ) (c d δ z : ℤ) : Prop :=
  ∃ x y w : ℤ, (3 : ℤ) ^ j ∣ x - y ∧
    (2 : ℤ) ^ s * z = 3 ^ u * x + c ∧
    (2 : ℤ) ^ t * w = 3 ^ v * y + d ∧ w - z = δ

theorem compatible_endpoints_difference_dvd
    {j s t u v : ℕ} {c d δ z z' : ℤ}
    (hz : CompatibleEndpoint j s t u v c d δ z)
    (hz' : CompatibleEndpoint j s t u v c d δ z') :
    (bridgeIndex j s t u v : ℤ) ∣ z - z' := by
  obtain ⟨x, y, w, hA, hx, hy, hgap⟩ := hz
  obtain ⟨x', y', w', hA', hx', hy', hgap'⟩ := hz'
  exact bridge_index_dvd hA hA' hx hy hx' hy' (hgap.trans hgap'.symm)

/-- Fixed bridge words and fixed outgoing difference leave at most this
many distinct second-run entrances in any signed interval of width W. -/
theorem card_compatible_endpoints_le (S : Finset ℤ)
    {j s t u v W : ℕ} {c d δ : ℤ}
    (hS : ∀ z ∈ S, CompatibleEndpoint j s t u v c d δ z)
    (hdiam : ∀ z ∈ S, ∀ z' ∈ S, (z - z').natAbs ≤ W) :
    S.card ≤ W / bridgeIndex j s t u v + 1 := by
  exact card_le_div_add_one_of_dvd_differences S (bridgeIndex_pos j s t u v)
    (fun z hz z' hz' => compatible_endpoints_difference_dvd (hS z hz) (hS z' hz')) hdiam

theorem card_compatible_endpoints_le_one (S : Finset ℤ)
    {j s t u v W : ℕ} {c d δ : ℤ}
    (hS : ∀ z ∈ S, CompatibleEndpoint j s t u v c d δ z)
    (hdiam : ∀ z ∈ S, ∀ z' ∈ S, (z - z').natAbs ≤ W)
    (hshort : W < bridgeIndex j s t u v) : S.card ≤ 1 := by
  simpa only [Nat.div_eq_of_lt hshort, zero_add] using
    card_compatible_endpoints_le S hS hdiam

theorem bridgeIndex_of_equal_slopes (j s u : ℕ) : bridgeIndex j s s u u = 1 := by
  simp only [bridgeIndex, sub_self]
  exact latticeStep_zero (by positivity)

theorem bridgeIndex_mul_coefficient_bound (j s t u v : ℕ)
    (hcoeff : (2 : ℤ) ^ s * 3 ^ v - 2 ^ t * 3 ^ u ≠ 0) :
    (3 : ℕ) ^ (j + u + v) ≤ bridgeIndex j s t u v *
      ((2 : ℤ) ^ s * 3 ^ v - 2 ^ t * 3 ^ u).natAbs :=
  modulus_le_latticeStep_mul_natAbs _ hcoeff

end CollatzConjecture.HV06BridgeSpacing

/-! Component: ActualBridgeWords -/

/-! # Actual integer words in the two-run bridge congruence

Within each realization both arms use the same matched word A and the same
matched word B. The words A and B may change between realizations; only the
number of odd inputs of A and the slope of B must remain fixed. The intervening
words U and V, including their additive numerators, are fixed.

No population, first-hit, injectivity, or independent-residue assertion is
made. Positive exponents recover the exact actual shortcut paths.
-/

namespace CollatzConjecture.HV06BridgeSpacing

open Function

/-- A cleared affine identity, with integer subtraction available at its endpoints. -/
theorem affineWord_integer_equation {W : List ℕ} {x y : ℕ}
    (h : AffineWord W x y) :
    (2 : ℤ) ^ W.sum * (y : ℤ) =
      3 ^ W.length * (x : ℤ) + (wordNumerator W : ℤ) := by
  exact_mod_cast affineWord_formula h

/-- Subtracting the same word on the two arms cancels its entire numerator. -/
theorem paired_affineWord_difference {W : List ℕ} {z w p q : ℕ}
    (hz : AffineWord W z p) (hw : AffineWord W w q) :
    (2 : ℤ) ^ W.sum * ((q : ℤ) - p) =
      3 ^ W.length * ((w : ℤ) - z) := by
  have hleft := affineWord_integer_equation hz
  have hright := affineWord_integer_equation hw
  linear_combination hright - hleft

/-- Fixed paired outputs and equal final slopes fix the paired input
difference, even when the final common words have different numerators. -/
theorem paired_input_difference_eq_of_slope {B B' : List ℕ}
    {z w z' w' p q : ℕ}
    (hz : AffineWord B z p) (hw : AffineWord B w q)
    (hz' : AffineWord B' z' p) (hw' : AffineWord B' w' q)
    (hslope : (2 : ℤ) ^ B.sum * 3 ^ B'.length =
      2 ^ B'.sum * 3 ^ B.length) :
    (w : ℤ) - z = (w' : ℤ) - z' := by
  have hB := paired_affineWord_difference hz hw
  have hB' := paired_affineWord_difference hz' hw'
  have hcancel : ((3 : ℤ) ^ B.length * 3 ^ B'.length) *
      (((w : ℤ) - z) - ((w' : ℤ) - z')) = 0 := by
    linear_combination -(3 : ℤ) ^ B'.length * hB +
      (3 : ℤ) ^ B.length * hB' + ((q : ℤ) - p) * hslope
  have hnonzero : ((3 : ℤ) ^ B.length * 3 ^ B'.length) ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hnonzero)

/-- The fixed-shape version used when the script skeleton fixes both the
shortcut clock and the odd-input count of B. -/
theorem paired_input_difference_eq_of_shape {B B' : List ℕ}
    {z w z' w' p q : ℕ}
    (hz : AffineWord B z p) (hw : AffineWord B w q)
    (hz' : AffineWord B' z' p) (hw' : AffineWord B' w' q)
    (hclock : B.sum = B'.sum) (hodds : B.length = B'.length) :
    (w : ℤ) - z = (w' : ℤ) - z' := by
  apply paired_input_difference_eq_of_slope hz hw hz' hw'
  rw [hclock, hodds]

/-- Two integer arms with matched words A and B, and fixed intervening
words U and V. All six affine certificates describe actual integer states. -/
structure PairedWordTrace (A U V B : List ℕ) (p q : ℕ) where
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  leftA : AffineWord A a x
  rightA : AffineWord A b y
  leftBridge : AffineWord U x z
  rightBridge : AffineWord V y w
  leftB : AffineWord B z p
  rightB : AffineWord B w q

/-- The signed integer coefficient that distinguishes the two bridge slopes. -/
def wordBridgeCoefficient (U V : List ℕ) : ℤ :=
  (2 : ℤ) ^ U.sum * 3 ^ V.length - 2 ^ V.sum * 3 ^ U.length

/-- The actual common A word supplies the ternary input to the arithmetic
spacing lemma; no residue-frequency premise is supplied. -/
theorem PairedWordTrace.common_run_divisibility {A U V B : List ℕ} {p q : ℕ}
    (r : PairedWordTrace A U V B p q) :
    (3 : ℤ) ^ A.length ∣ (r.x : ℤ) - r.y :=
  FullAlignmentDepth.affineWord_same_word_difference_dvd r.leftA r.rightA

/-- Actual shared words imply the complete two-run bridge divisibility. -/
theorem bridge_spacing_dvd_of_actual_words {A A' U V B B' : List ℕ} {p q : ℕ}
    (r : PairedWordTrace A U V B p q)
    (r' : PairedWordTrace A' U V B' p q)
    (hA : A'.length = A.length)
    (hB : (2 : ℤ) ^ B.sum * 3 ^ B'.length =
      2 ^ B'.sum * 3 ^ B.length) :
    (3 : ℤ) ^ (A.length + U.length + V.length) ∣
      wordBridgeCoefficient U V * ((r.z : ℤ) - r'.z) := by
  have hA' : (3 : ℤ) ^ A.length ∣ (r'.x : ℤ) - r'.y := by
    simpa only [hA] using r'.common_run_divisibility
  exact bridge_spacing_dvd r.common_run_divisibility hA'
    (affineWord_integer_equation r.leftBridge)
    (affineWord_integer_equation r.rightBridge)
    (affineWord_integer_equation r'.leftBridge)
    (affineWord_integer_equation r'.rightBridge)
    (paired_input_difference_eq_of_slope r.leftB r.rightB r'.leftB r'.rightB hB)

/-- The script-skeleton form fixes both the clock and odd count of B. -/
theorem bridge_spacing_dvd_of_actual_words_of_shape
    {A A' U V B B' : List ℕ} {p q : ℕ}
    (r : PairedWordTrace A U V B p q)
    (r' : PairedWordTrace A' U V B' p q)
    (hA : A'.length = A.length)
    (hclock : B.sum = B'.sum) (hodds : B.length = B'.length) :
    (3 : ℤ) ^ (A.length + U.length + V.length) ∣
      wordBridgeCoefficient U V * ((r.z : ℤ) - r'.z) := by
  apply bridge_spacing_dvd_of_actual_words r r' hA
  rw [hclock, hodds]

/-- The same actual-word consumer with the exact reduced lattice step. -/
theorem bridge_lattice_dvd_of_actual_words {A A' U V B B' : List ℕ} {p q : ℕ}
    (r : PairedWordTrace A U V B p q)
    (r' : PairedWordTrace A' U V B' p q)
    (hA : A'.length = A.length)
    (hB : (2 : ℤ) ^ B.sum * 3 ^ B'.length =
      2 ^ B'.sum * 3 ^ B.length) :
    (latticeStep (3 ^ (A.length + U.length + V.length))
      (wordBridgeCoefficient U V) : ℤ) ∣ (r.z : ℤ) - r'.z := by
  apply (dvd_mul_iff_latticeStep_dvd (by positivity)
    (wordBridgeCoefficient U V) ((r.z : ℤ) - r'.z)).mp
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    bridge_spacing_dvd_of_actual_words r r' hA hB

/-- Distinct actual bridge outputs are separated by the reduced lattice. -/
theorem bridge_lattice_spacing_of_actual_words {A A' U V B B' : List ℕ} {p q : ℕ}
    (r : PairedWordTrace A U V B p q)
    (r' : PairedWordTrace A' U V B' p q)
    (hA : A'.length = A.length)
    (hB : (2 : ℤ) ^ B.sum * 3 ^ B'.length =
      2 ^ B'.sum * 3 ^ B.length) (hne : r.z ≠ r'.z) :
    (latticeStep (3 ^ (A.length + U.length + V.length))
      (wordBridgeCoefficient U V) : ℤ) ≤ |(r.z : ℤ) - r'.z| := by
  exact step_le_abs_of_dvd_sub (bridge_lattice_dvd_of_actual_words r r' hA hB)
    (by exact_mod_cast hne)

/-- Positive odd-division exponents certify the exact actual shortcut clocks
of every piece of the paired trace. This uses the accepted trajectory bridge. -/
theorem PairedWordTrace.actual_shortcut_clocks {A U V B : List ℕ} {p q : ℕ}
    (r : PairedWordTrace A U V B p q)
    (hA : ∀ e ∈ A, 0 < e) (hU : ∀ e ∈ U, 0 < e)
    (hV : ∀ e ∈ V, 0 < e) (hB : ∀ e ∈ B, 0 < e) :
    shortcutStep^[A.sum] r.a = r.x ∧ shortcutStep^[A.sum] r.b = r.y ∧
    shortcutStep^[U.sum] r.x = r.z ∧ shortcutStep^[V.sum] r.y = r.w ∧
    shortcutStep^[B.sum] r.z = p ∧ shortcutStep^[B.sum] r.w = q := by
  exact ⟨InitialSiblingMerger.shortcut_of_affineWord r.leftA hA,
    InitialSiblingMerger.shortcut_of_affineWord r.rightA hA,
    InitialSiblingMerger.shortcut_of_affineWord r.leftBridge hU,
    InitialSiblingMerger.shortcut_of_affineWord r.rightBridge hV,
    InitialSiblingMerger.shortcut_of_affineWord r.leftB hB,
    InitialSiblingMerger.shortcut_of_affineWord r.rightB hB⟩

end CollatzConjecture.HV06BridgeSpacing

/-! Component: ActualBridgeCounting -/

namespace CollatzConjecture.HV06BridgeSpacing

/-- For a finite family of actual paired word certificates, the distinct
second-run entrances satisfy the exact lattice count. The matched words A
and B may vary with the family member. Only their stated skeleton data are
fixed. This counts entrance labels, not original-source multiplicities. -/
theorem card_actual_bridge_entrances_le {ι : Type*}
    (F : Finset ι) (A B : ι → List ℕ) (U V : List ℕ) (p q : ℕ)
    (r : ∀ i, PairedWordTrace (A i) U V (B i) p q)
    (j h k W : ℕ)
    (hA : ∀ i ∈ F, (A i).length = j)
    (hBclock : ∀ i ∈ F, (B i).sum = h)
    (hBodds : ∀ i ∈ F, (B i).length = k)
    (hdiam : ∀ i ∈ F, ∀ i' ∈ F,
      ((r i).z - (r i').z : ℤ).natAbs ≤ W) :
    (F.image (fun i => ((r i).z : ℤ))).card ≤
      W / bridgeIndex j U.sum V.sum U.length V.length + 1 := by
  classical
  apply card_le_div_add_one_of_dvd_differences _
    (bridgeIndex_pos j U.sum V.sum U.length V.length)
  · intro z hz z' hz'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hz'
    have hlen : (A i').length = (A i).length := (hA i' hi').trans (hA i hi).symm
    have hslope : (2 : ℤ) ^ (B i).sum * 3 ^ (B i').length =
        2 ^ (B i').sum * 3 ^ (B i).length := by
      rw [hBclock i hi, hBclock i' hi', hBodds i hi, hBodds i' hi']
    have hdvd := bridge_lattice_dvd_of_actual_words (r i) (r i') hlen hslope
    simpa only [hA i hi, bridgeIndex, wordBridgeCoefficient] using hdvd
  · intro z hz z' hz'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hz'
    exact hdiam i hi i' hi'

/-- A window shorter than the derived lattice step contains at most one
distinct bridge entrance, irrespective of the number of prefix histories. -/
theorem card_actual_bridge_entrances_le_one {ι : Type*}
    (F : Finset ι) (A B : ι → List ℕ) (U V : List ℕ) (p q : ℕ)
    (r : ∀ i, PairedWordTrace (A i) U V (B i) p q)
    (j h k W : ℕ)
    (hA : ∀ i ∈ F, (A i).length = j)
    (hBclock : ∀ i ∈ F, (B i).sum = h)
    (hBodds : ∀ i ∈ F, (B i).length = k)
    (hdiam : ∀ i ∈ F, ∀ i' ∈ F,
      ((r i).z - (r i').z : ℤ).natAbs ≤ W)
    (hshort : W < bridgeIndex j U.sum V.sum U.length V.length) :
    (F.image (fun i => ((r i).z : ℤ))).card ≤ 1 := by
  simpa only [Nat.div_eq_of_lt hshort, zero_add] using
    card_actual_bridge_entrances_le F A B U V p q r j h k W hA hBclock hBodds hdiam

end CollatzConjecture.HV06BridgeSpacing

/-! Component: SharpBridgeSpacing -/

namespace CollatzConjecture.HV06BridgeSpacing

theorem wordBridgeCoefficient_eq_zero_iff (U V : List ℕ) :
    wordBridgeCoefficient U V = 0 ↔ U.sum = V.sum ∧ U.length = V.length :=
  bridge_coefficient_eq_zero_iff _ _ _ _

theorem wordBridgeCoefficient_ne_zero_of_pairs_ne {U V : List ℕ}
    (hne : (U.sum, U.length) ≠ (V.sum, V.length)) : wordBridgeCoefficient U V ≠ 0 :=
  bridge_coefficient_ne_zero_of_pairs_ne hne

/-- The quantitative denominator bound requires no separate coefficient
nonvanishing premise when the two bridge clock/count pairs differ. -/
theorem word_bridge_index_mul_bound (j : ℕ) {U V : List ℕ}
    (hne : (U.sum, U.length) ≠ (V.sum, V.length)) :
    (3 : ℕ) ^ (j + U.length + V.length) ≤
      bridgeIndex j U.sum V.sum U.length V.length * (wordBridgeCoefficient U V).natAbs :=
  modulus_le_latticeStep_mul_natAbs _ (wordBridgeCoefficient_ne_zero_of_pairs_ne hne)

/-- Unequal bridge odd counts give the sharper exact ternary congruence
directly from the actual shared-word certificates. -/
theorem sharp_ternary_spacing_of_actual_words
    {A A' U V B B' : List ℕ} {p q : ℕ}
    (r : PairedWordTrace A U V B p q)
    (r' : PairedWordTrace A' U V B' p q)
    (hA : A'.length = A.length)
    (hB : (2 : ℤ) ^ B.sum * 3 ^ B'.length =
      2 ^ B'.sum * 3 ^ B.length) (hne : U.length ≠ V.length) :
    (3 : ℤ) ^ (A.length + max U.length V.length) ∣ (r.z : ℤ) - r'.z := by
  exact three_pow_dvd_spacing_of_unequal_counts hne
    (bridge_spacing_dvd_of_actual_words r r' hA hB)

theorem compatible_endpoints_sharp_difference_dvd
    {j s t u v : ℕ} {c d δ z z' : ℤ} (hne : u ≠ v)
    (hz : CompatibleEndpoint j s t u v c d δ z)
    (hz' : CompatibleEndpoint j s t u v c d δ z') :
    (3 : ℤ) ^ (j + max u v) ∣ z - z' := by
  obtain ⟨x, y, w, hA, hx, hy, hgap⟩ := hz
  obtain ⟨x', y', w', hA', hx', hy', hgap'⟩ := hz'
  exact three_pow_dvd_spacing_of_unequal_counts hne
    (bridge_spacing_dvd hA hA' hx hy hx' hy' (hgap.trans hgap'.symm))

/-- The stronger unequal-count lattice yields a finite interval count
independent of the sizes of the bridge clock exponents. -/
theorem card_compatible_endpoints_le_unequal_counts (S : Finset ℤ)
    {j s t u v W : ℕ} {c d δ : ℤ} (hne : u ≠ v)
    (hS : ∀ z ∈ S, CompatibleEndpoint j s t u v c d δ z)
    (hdiam : ∀ z ∈ S, ∀ z' ∈ S, (z - z').natAbs ≤ W) :
    S.card ≤ W / 3 ^ (j + max u v) + 1 := by
  apply card_le_div_add_one_of_dvd_differences S (by positivity) _ hdiam
  intro z hz z' hz'
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    compatible_endpoints_sharp_difference_dvd hne (hS z hz) (hS z' hz')

end CollatzConjecture.HV06BridgeSpacing
