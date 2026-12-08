import Collatz.Community.Ledger.CycleBlockLatticeEnergy

/-!
# Odd boundary spacing and arbitrary variable tails in cycle words

Supporting work on the existing Cycle Arithmetic / explore-fourier part.
Reuses the accepted CycleBlockLatticeEnergy and CyclicIntegerEnergy unchanged.

Let w concatenate g blocks u ++ t_j, with positive common prefix u,
positive tails t_j of equal length r and equal sum T. Put q=|u|+r,
p=sum(u)+T, A=2^p, B=3^q, b=den(cycleRoot w).
For a positive-denominator ROTATION-PRIMITIVE actual word, equal block totals
force all normalized boundary heights to zero. The cleared boundary phases
are therefore DISTINCT ODD integers. Applying the accepted integer-affine
energy theorem to their half-shifts proves

  4 * [(A-B)^2*g*(g^2-1) + 12*A*B*(4*g-6)]
    <= 12*b^2 * sum_j (N(u++t_j) - mean N)^2.

The actual-word geometry, forcing and oddness are DERIVED in this file.
The generic energy improvement holds for arbitrary r and g>=2.
For r=5, positive-tail numerator ranges automatically give a contradictory
variance upper bound whenever g>=5 and b=1. For r=6 the same holds for g>=8.
Thus these entire actual families have nonintegral roots and no closed
natural-valued affine trajectory, with full-word primitivity retained.
There is NO prime restriction, seam-height model, height/base-size budget,
or caller-supplied energy upper bound.

Primitivity is essential; repeated copies of a shorter unknown cycle cannot
be excluded by distinct-state packing. The Nat no_affine_cycle wrappers
derive positive denominator and multiplier contraction from closure.

Connection to Collatz: these actual-family exclusions support the UNPROVED
extension to all nontrivial positive integral cycle words. Such coverage
would imply IntegralCycleWordExclusion and then noNontrivialCycle through
the existing CycleBridge. Arbitrary varying block costs/profiles, longer
uncontrolled tails, and both central obligations remain open. This is an
automatic family consumer and parity refinement of the existing energy
theorem, not a proof of the general Fourier gap or a novelty-priority claim.
-/


/-! Component: FourTailDefs. -/
namespace CollatzConjecture.VariableTail

def block {g : ℕ} (u : List ℕ) (tails : Fin g → List ℕ) (j : Fin g) : List ℕ :=
  u ++ tails j

def word {g : ℕ} (u : List ℕ) (tails : Fin g → List ℕ) : List ℕ :=
  (List.ofFn (block u tails)).flatten

def Fits {g : ℕ} (tails : Fin g → List ℕ) (r T : ℕ) : Prop :=
  ∀ j, (tails j).length = r ∧ (tails j).sum = T ∧ ∀ a ∈ tails j, 0 < a

def forcing {g : ℕ} (u : List ℕ) (tails : Fin g → List ℕ) (j : Fin g) : ℕ :=
  wordNumerator (block u tails j)

noncomputable def realForcing {g : ℕ} (u : List ℕ) (tails : Fin g → List ℕ)
    (j : Fin g) : ℝ := (forcing u tails j : ℝ)

end CollatzConjecture.VariableTail


/-! Component: FourTailVariance. -/
namespace CollatzConjecture.VariableTail

open Finset

/-- Popoviciu's finite range bound, without division by the cardinality.
It also holds for the empty index type. -/
theorem range_energy_le {g : ℕ} (F : Fin g → ℝ) (L U : ℝ)
    (hlo : ∀ i, L ≤ F i) (hhi : ∀ i, F i ≤ U) :
    (g : ℝ) * (∑ i, (F i) ^ 2) - (∑ i, F i) ^ 2 ≤
      (g : ℝ) ^ 2 * (U - L) ^ 2 / 4 := by
  have hp : ∀ i, (F i) ^ 2 ≤ (L + U) * F i - L * U := by
    intro i
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hlo i)) (sub_nonneg.mpr (hhi i))]
  have hs : (∑ i, (F i) ^ 2) ≤ (L + U) * (∑ i, F i) - (g : ℝ) * L * U := by
    calc
      _ ≤ ∑ i, ((L + U) * F i - L * U) := sum_le_sum (fun i _ => hp i)
      _ = _ := by rw [sum_sub_distrib, ← mul_sum]; simp; ring
  have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) g)
  nlinarith only [hm, sq_nonneg (2 * (∑ i, F i) - (g : ℝ) * (L + U))]

/-- The centered sum of squares is the determinant-form energy divided
by the number of entries. -/
theorem centered_energy_identity {g : ℕ} (hg : 0 < g) (F : Fin g → ℝ) :
    (g : ℝ) * (∑ i, (F i - (∑ j, F j) / (g : ℝ)) ^ 2) =
      (g : ℝ) * (∑ i, (F i) ^ 2) - (∑ i, F i) ^ 2 := by
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have he : (∑ i, (F i - (∑ j, F j) / (g : ℝ)) ^ 2) =
      (∑ i, (F i) ^ 2) - 2 * ((∑ j, F j) / (g : ℝ)) * (∑ i, F i) +
        (g : ℝ) * ((∑ j, F j) / (g : ℝ)) ^ 2 := by
    calc
      _ = ∑ i, ((F i) ^ 2 - 2 * ((∑ j, F j) / (g : ℝ)) * F i +
          ((∑ j, F j) / (g : ℝ)) ^ 2) := by
        apply sum_congr rfl
        intros
        ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]; simp
  rw [he]
  field_simp [hg0]
  ring

theorem centered_variance_le {g : ℕ} (hg : 0 < g) (F : Fin g → ℝ) (L U : ℝ)
    (hlo : ∀ i, L ≤ F i) (hhi : ∀ i, F i ≤ U) :
    (∑ i, (F i - (∑ j, F j) / (g : ℝ)) ^ 2) ≤
      (g : ℝ) * (U - L) ^ 2 / 4 := by
  have hgR : 0 < (g : ℝ) := by exact_mod_cast hg
  have h := range_energy_le F L U hlo hhi
  rw [← centered_energy_identity hg F] at h
  apply (mul_le_mul_iff_right₀ hgR).mp
  convert h using 1
  ring

/-- A uniform lower bound for the scalar appearing in the accepted
integer-cycle energy floor. -/
theorem energy_floor_ge_twenty_one (g : ℕ) (hg : 5 ≤ g) (A B : ℝ)
    (hB : 0 < B) (hAB : B < A) :
    21 * (g : ℝ) * A ^ 2 ≤
      (A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
        12 * A * B * (4 * (g : ℝ) - 6) := by
  have hgR : (5 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) ≤ g := by linarith
  have hA : 0 < A := lt_trans hB hAB
  have hcore : 21 * A ^ 2 ≤ 24 * (A - B) ^ 2 + (168 / 5 : ℝ) * A * B := by
    nlinarith only [sq_nonneg (10 * B - 3 * A), sq_nonneg A]
  have hcoreg := mul_le_mul_of_nonneg_left hcore hg0
  have hgg : 0 ≤ (g : ℝ) * ((g : ℝ) ^ 2 - 25) * (A - B) ^ 2 := by
    exact mul_nonneg (mul_nonneg hg0 (by nlinarith)) (sq_nonneg _)
  have htail : 0 ≤ (72 / 5 : ℝ) * A * B * ((g : ℝ) - 5) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hgR)
  nlinarith only [hcoreg, hgg, htail]

theorem energy_floor_gt_four_tail (g : ℕ) (hg : 5 ≤ g) (A B : ℝ)
    (hB : 0 < B) (hAB : B < A) :
    (1083 / 64 : ℝ) * (g : ℝ) * A ^ 2 <
      (A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
        12 * A * B * (4 * (g : ℝ) - 6) := by
  have h := energy_floor_ge_twenty_one g hg A B hB hAB
  have hA : 0 < A := lt_trans hB hAB
  have hpos : 0 < (g : ℝ) * A ^ 2 := by
    exact mul_pos (by exact_mod_cast (show 0 < g by omega)) (sq_pos_of_pos hA)
  nlinarith only [h, hpos]

theorem energy_floor_scaled_gt_four_tail (g : ℕ) (hg : 5 ≤ g) (A B : ℝ)
    (hB : 0 < B) (hAB : B < A) :
    1083 * (g : ℝ) * A ^ 2 <
      64 * ((A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
        12 * A * B * (4 * (g : ℝ) - 6)) := by
  nlinarith only [energy_floor_gt_four_tail g hg A B hB hAB]

/-- Eight blocks admit the stronger scalar bound needed for six tails. -/
theorem energy_floor_ge_131_fourths (g : ℕ) (hg : 8 ≤ g) (A B : ℝ)
    (hB : 0 < B) (hAB : B < A) :
    (131 / 4 : ℝ) * (g : ℝ) * A ^ 2 ≤
      (A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
        12 * A * B * (4 * (g : ℝ) - 6) := by
  have hgR : (8 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) ≤ g := by linarith
  have hA : 0 < A := lt_trans hB hAB
  have hcore : (131 / 4 : ℝ) * A ^ 2 ≤ 63 * (A - B) ^ 2 + 39 * A * B := by
    nlinarith only [sq_nonneg (42 * B - 29 * A), sq_nonneg A]
  have hcoreg := mul_le_mul_of_nonneg_left hcore hg0
  have hgg : 0 ≤ (g : ℝ) * ((g : ℝ) ^ 2 - 64) * (A - B) ^ 2 := by
    exact mul_nonneg (mul_nonneg hg0 (by nlinarith)) (sq_nonneg _)
  have htail : 0 ≤ 9 * A * B * ((g : ℝ) - 8) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hgR)
  nlinarith only [hcoreg, hgg, htail]

theorem four_energy_floor_gt_five_tail (g : ℕ) (hg : 5 ≤ g) (A B : ℝ)
    (hB : 0 < B) (hAB : B < A) :
    (12675 / 256 : ℝ) * (g : ℝ) * A ^ 2 <
      4 * ((A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
        12 * A * B * (4 * (g : ℝ) - 6)) := by
  have h := energy_floor_ge_twenty_one g hg A B hB hAB
  have hA : 0 < A := lt_trans hB hAB
  have hpos : 0 < (g : ℝ) * A ^ 2 := by
    exact mul_pos (by exact_mod_cast (show 0 < g by omega)) (sq_pos_of_pos hA)
  nlinarith only [h, hpos]

theorem four_energy_floor_gt_six_tail (g : ℕ) (hg : 8 ≤ g) (A B : ℝ)
    (hB : 0 < B) (hAB : B < A) :
    (133563 / 1024 : ℝ) * (g : ℝ) * A ^ 2 <
      4 * ((A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
        12 * A * B * (4 * (g : ℝ) - 6)) := by
  have h := energy_floor_ge_131_fourths g hg A B hB hAB
  have hA : 0 < A := lt_trans hB hAB
  have hpos : 0 < (g : ℝ) * A ^ 2 := by
    exact mul_pos (by exact_mod_cast (show 0 < g by omega)) (sq_pos_of_pos hA)
  nlinarith only [h, hpos]

theorem four_energy_floor_scaled_gt_five_tail (g : ℕ) (hg : 5 ≤ g) (A B : ℝ)
    (hB : 0 < B) (hAB : B < A) :
    12675 * (g : ℝ) * A ^ 2 <
      1024 * ((A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
        12 * A * B * (4 * (g : ℝ) - 6)) := by
  nlinarith only [four_energy_floor_gt_five_tail g hg A B hB hAB]

theorem four_energy_floor_scaled_gt_six_tail (g : ℕ) (hg : 8 ≤ g) (A B : ℝ)
    (hB : 0 < B) (hAB : B < A) :
    133563 * (g : ℝ) * A ^ 2 <
      4096 * ((A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
        12 * A * B * (4 * (g : ℝ) - 6)) := by
  nlinarith only [four_energy_floor_gt_six_tail g hg A B hB hAB]

end CollatzConjecture.VariableTail


/-! Component: FourTailRangeEnergy. -/
namespace CollatzConjecture.VariableTail

/-- An integer interval of width `K * 2 ^ (p-s)` supplies a centered energy
bound in the normalization used by the cycle energy floor. -/
theorem nat_interval_centered_bound {g : ℕ} (hg : 0 < g) (F : Fin g → ℕ)
    (C K p s : ℕ) (hsp : s ≤ p) (hlo : ∀ j, C ≤ F j)
    (hhi : ∀ j, F j ≤ C + K * 2 ^ (p - s)) :
    12 * CyclicIntegerEnergy.centered (fun j => (F j : ℝ)) ≤
      (3 * (K : ℝ) ^ 2 / (2 : ℝ) ^ (2 * s)) * (g : ℝ) * ((2 : ℝ) ^ p) ^ 2 := by
  have hloR : ∀ j, (C : ℝ) ≤ (F j : ℝ) := by
    intro j
    exact_mod_cast hlo j
  have hhiR : ∀ j, (F j : ℝ) ≤ (C : ℝ) + (K : ℝ) * (2 : ℝ) ^ (p - s) := by
    intro j
    exact_mod_cast hhi j
  have hb := centered_variance_le hg (fun j => (F j : ℝ))
    (C : ℝ) ((C : ℝ) + (K : ℝ) * (2 : ℝ) ^ (p - s)) hloR hhiR
  have hv : CyclicIntegerEnergy.centered (fun j => (F j : ℝ)) ≤
      (g : ℝ) * ((K : ℝ) * (2 : ℝ) ^ (p - s)) ^ 2 / 4 := by
    simpa only [CyclicIntegerEnergy.centered, CyclicIntegerEnergy.mean,
      Fintype.card_fin, add_sub_cancel_left] using hb
  have hp : (2 : ℝ) ^ p = (2 : ℝ) ^ s * (2 : ℝ) ^ (p - s) := by
    rw [← pow_add]
    congr 1
    omega
  have hs : (2 : ℝ) ^ (2 * s) = ((2 : ℝ) ^ s) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  calc
    _ ≤ 12 * ((g : ℝ) * ((K : ℝ) * (2 : ℝ) ^ (p - s)) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _ := by
      rw [hp, hs]
      field_simp
      ring

end CollatzConjecture.VariableTail


/-! Component: FourTailOddEnergy. -/
/-!+# Odd-lattice amplification of the cyclic integer energy bound

Distinct odd natural states become distinct integers after subtracting one
and dividing by two. Translation disappears from the centered energy, and
the remaining factor of two squares to four.
-/

namespace CollatzConjecture.VariableTail

open CyclicIntegerEnergy Finset
open scoped BigOperators

theorem mean_add_const {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≠ 0) (f : ι → ℝ) (c : ℝ) :
    mean (fun i => f i + c) = mean f + c := by
  unfold mean
  rw [sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul, Finset.card_univ]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hι
  field_simp

theorem centered_add_const {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≠ 0) (f : ι → ℝ) (c : ℝ) :
    centered (fun i => f i + c) = centered f := by
  unfold centered
  rw [mean_add_const hι]
  apply sum_congr rfl
  intro i _
  ring

/-- The full integer cyclic affine energy floor gains a factor of four for
injective odd natural states. No spectral vanishing or cycle premise is used. -/
theorem odd_integer_affine_energy (g : ℕ) (hg : 2 ≤ g) (x : Fin g → ℕ)
    (hinj : Function.Injective x) (hodd : ∀ j, Odd (x j))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    4 * ((A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
      12 * A * B * (4 * (g : ℝ) - 6)) ≤
        12 * CyclicIntegerEnergy.centered
          (fun j : Fin g => A * (x (finRotate g j) : ℝ) - B * (x j : ℝ)) := by
  let z : Fin g → ℤ := fun j => (x j / 2 : ℕ)
  have hx (j : Fin g) : x j = 2 * (x j / 2) + 1 := by
    have ho := Nat.odd_iff.mp (hodd j)
    have hd := Nat.mod_add_div (x j) 2
    omega
  have hz : Function.Injective z := by
    intro i j he
    apply hinj
    have he' : x i / 2 = x j / 2 := by
      change ((x i / 2 : ℕ) : ℤ) = ((x j / 2 : ℕ) : ℤ) at he
      exact_mod_cast he
    rw [hx i, hx j, he']
  have hxR (j : Fin g) : (x j : ℝ) = 2 * (z j : ℝ) + 1 := by
    change (x j : ℝ) = 2 * ((x j / 2 : ℕ) : ℝ) + 1
    exact_mod_cast hx j
  have hfloor := CyclicIntegerEnergy.integer_affine_energy hg z hz A B hA hB
  have he :
      (fun j : Fin g => A * (x (finRotate g j) : ℝ) - B * (x j : ℝ)) =
      (fun j : Fin g =>
        2 * (A * (z (finRotate g j) : ℝ) - B * (z j : ℝ)) + (A - B)) := by
    funext j
    rw [hxR (finRotate g j), hxR j]
    ring
  have henergy :
      centered (fun j : Fin g => A * (x (finRotate g j) : ℝ) - B * (x j : ℝ)) =
      4 * centered (fun j : Fin g => A * (z (finRotate g j) : ℝ) - B * (z j : ℝ)) := by
    rw [he, centered_add_const (by simpa only [Fintype.card_fin] using
      (show g ≠ 0 by omega)), CyclicIntegerEnergy.centered_smul]
    norm_num
  calc
    4 * ((A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
        12 * A * B * (4 * (g : ℝ) - 6)) ≤
      4 * (12 * centered
        (fun j : Fin g => A * (z (finRotate g j) : ℝ) - B * (z j : ℝ))) :=
      mul_le_mul_of_nonneg_left hfloor (by norm_num)
    _ = 12 * centered
        (fun j : Fin g => A * (x (finRotate g j) : ℝ) - B * (x j : ℝ)) := by
      rw [henergy]
      ring

#print axioms centered_add_const
#print axioms odd_integer_affine_energy

end CollatzConjecture.VariableTail


/-! Component: FourTailNumerator. -/
namespace CollatzConjecture.VariableTail

theorem tail_four_sum_ge_four (t : List ℕ) (hlen : t.length = 4)
    (hpos : ∀ x ∈ t, 0 < x) : 4 ≤ t.sum := by
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hlen
  have ha := hpos a (by simp)
  have hb := hpos b (by simp)
  have hc := hpos c (by simp)
  have hd := hpos d (by simp)
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

/-- The final exponent does not enter the affine numerator. -/
theorem tail_four_numerator_formula (a b c d : ℕ) :
    wordNumerator [a, b, c, d] =
      27 + 9 * 2 ^ a + 3 * 2 ^ (a + b) + 2 ^ (a + b + c) := by
  norm_num [wordNumerator, pow_add]
  ring

/-- The numerator range is controlled solely by the common tail sum.
The coefficient nineteen is attained when the final three exponents are one. -/
theorem tail_four_numerator_range (t : List ℕ) (hlen : t.length = 4)
    (hpos : ∀ x ∈ t, 0 < x) :
    27 ≤ wordNumerator t ∧ wordNumerator t ≤ 27 + 19 * 2 ^ (t.sum - 3) := by
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hlen
  have ha := hpos a (by simp)
  have hb := hpos b (by simp)
  have hc := hpos c (by simp)
  have hd := hpos d (by simp)
  have hsum : [a, b, c, d].sum = a + b + c + d := by simp [Nat.add_assoc]
  rw [hsum, tail_four_numerator_formula]
  let L := a + b + c + d - 3
  have hA : a ≤ L := by dsimp [L]; omega
  have hAB : a + b ≤ L + 1 := by dsimp [L]; omega
  have hABC : a + b + c ≤ L + 2 := by dsimp [L]; omega
  have hpA : 2 ^ a ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hA
  have hpAB : 2 ^ (a + b) ≤ 2 * 2 ^ L := by
    calc
      _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) hAB
      _ = _ := by rw [pow_add]; ring
  have hpABC : 2 ^ (a + b + c) ≤ 4 * 2 ^ L := by
    calc
      _ ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by decide) hABC
      _ = _ := by rw [pow_add]; ring
  change 27 ≤ 27 + 9 * 2 ^ a + 3 * 2 ^ (a + b) + 2 ^ (a + b + c) ∧
    27 + 9 * 2 ^ a + 3 * 2 ^ (a + b) + 2 ^ (a + b + c) ≤ 27 + 19 * 2 ^ L
  constructor
  · exact ((Nat.le_add_right 27 (9 * 2 ^ a)).trans
      (Nat.le_add_right _ (3 * 2 ^ (a + b)))).trans
        (Nat.le_add_right _ (2 ^ (a + b + c)))
  · omega

/-- Appending a four-entry tail transports the same interval through the
actual common prefix, by the accepted affine-numerator append formula. -/
theorem block_four_numerator_range (u t : List ℕ) (hlen : t.length = 4)
    (hpos : ∀ x ∈ t, 0 < x) :
    3 ^ 4 * wordNumerator u + 2 ^ u.sum * 27 ≤ wordNumerator (u ++ t) ∧
      wordNumerator (u ++ t) ≤
        (3 ^ 4 * wordNumerator u + 2 ^ u.sum * 27) + 19 * 2 ^ (u.sum + t.sum - 3) := by
  have ht := tail_four_sum_ge_four t hlen hpos
  obtain ⟨hlo, hhi⟩ := tail_four_numerator_range t hlen hpos
  have hp : 2 ^ u.sum * 2 ^ (t.sum - 3) = 2 ^ (u.sum + t.sum - 3) := by
    rw [← pow_add]
    congr 1
    omega
  rw [wordNumerator_append, hlen]
  constructor
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hlo) _
  · calc
      _ ≤ 3 ^ 4 * wordNumerator u + 2 ^ u.sum * (27 + 19 * 2 ^ (t.sum - 3)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hhi) _
      _ = _ := by rw [← hp]; ring

/-- Positive entries bound a tail's length by its sum. -/
theorem tail_length_le_sum (t : List ℕ) :
    (∀ x ∈ t, 0 < x) → t.length ≤ t.sum := by
  induction t with
  | nil => intro _; simp
  | cons a t ih =>
    intro hpos
    have ha := hpos a (by simp)
    have hs := ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- One additional tail entry changes the range coefficients from `(C,K)`
to `(3^m,C+2K)`, without a supplied bound on the first exponent. -/
theorem prepend_tail_numerator_bound (a : ℕ) (t : List ℕ) (m C K : ℕ)
    (hm : 0 < m) (hlen : t.length = m) (hs : m ≤ t.sum)
    (hupper : wordNumerator t ≤ C + K * 2 ^ (t.sum - (m - 1))) :
    wordNumerator (a :: t) ≤ 3 ^ m + (C + 2 * K) * 2 ^ ((a :: t).sum - m) := by
  let E := 2 ^ (a + t.sum - m)
  have ha : a ≤ a + t.sum - m := by omega
  have hpA : 2 ^ a ≤ E := Nat.pow_le_pow_right (by decide) ha
  have hp : 2 ^ a * 2 ^ (t.sum - (m - 1)) = 2 * E := by
    have he : a + (t.sum - (m - 1)) = (a + t.sum - m) + 1 := by omega
    rw [← pow_add, he, pow_succ]
    dsimp [E]
    ring
  rw [List.sum_cons]
  change wordNumerator (a :: t) ≤ 3 ^ m + (C + 2 * K) * E
  calc
    _ = 3 ^ m + 2 ^ a * wordNumerator t := by rw [wordNumerator, hlen]
    _ ≤ 3 ^ m + 2 ^ a * (C + K * 2 ^ (t.sum - (m - 1))) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hupper) _
    _ = 3 ^ m + C * 2 ^ a + K * (2 ^ a * 2 ^ (t.sum - (m - 1))) := by ring
    _ = 3 ^ m + C * 2 ^ a + K * (2 * E) := by rw [hp]
    _ ≤ 3 ^ m + C * E + K * (2 * E) :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left C hpA) _) _
    _ = _ := by ring

theorem tail_five_numerator_range (t : List ℕ) (hlen : t.length = 5)
    (hpos : ∀ x ∈ t, 0 < x) :
    81 ≤ wordNumerator t ∧ wordNumerator t ≤ 81 + 65 * 2 ^ (t.sum - 4) := by
  cases t with
  | nil => simp at hlen
  | cons a t =>
    have hlen' : t.length = 4 := by simpa using hlen
    have hpos' : ∀ x ∈ t, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
    have hs : 4 ≤ t.sum := tail_four_sum_ge_four t hlen' hpos'
    have hu := prepend_tail_numerator_bound a t 4 27 19 (by decide) hlen' hs
      (tail_four_numerator_range t hlen' hpos').2
    have hlo : 81 ≤ wordNumerator (a :: t) := by
      rw [wordNumerator, hlen']
      exact Nat.le_add_right _ _
    refine ⟨hlo, ?_⟩
    norm_num at hu
    exact hu

theorem tail_six_numerator_range (t : List ℕ) (hlen : t.length = 6)
    (hpos : ∀ x ∈ t, 0 < x) :
    243 ≤ wordNumerator t ∧ wordNumerator t ≤ 243 + 211 * 2 ^ (t.sum - 5) := by
  cases t with
  | nil => simp at hlen
  | cons a t =>
    have hlen' : t.length = 5 := by simpa using hlen
    have hpos' : ∀ x ∈ t, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
    have hs : 5 ≤ t.sum := by simpa only [hlen'] using tail_length_le_sum t hpos'
    have hu := prepend_tail_numerator_bound a t 5 81 65 (by decide) hlen' hs
      (tail_five_numerator_range t hlen' hpos').2
    have hlo : 243 ≤ wordNumerator (a :: t) := by
      rw [wordNumerator, hlen']
      exact Nat.le_add_right _ _
    refine ⟨hlo, ?_⟩
    norm_num at hu
    exact hu

/-- The accepted append identity transports any proved tail interval to
the actual common-prefix block. -/
theorem block_tail_numerator_range (u t : List ℕ) (m C K : ℕ)
    (hlen : t.length = m) (hs : m - 1 ≤ t.sum)
    (hrange : C ≤ wordNumerator t ∧
      wordNumerator t ≤ C + K * 2 ^ (t.sum - (m - 1))) :
    3 ^ m * wordNumerator u + 2 ^ u.sum * C ≤ wordNumerator (u ++ t) ∧
      wordNumerator (u ++ t) ≤
        (3 ^ m * wordNumerator u + 2 ^ u.sum * C) +
          K * 2 ^ (u.sum + t.sum - (m - 1)) := by
  have hp : 2 ^ u.sum * 2 ^ (t.sum - (m - 1)) = 2 ^ (u.sum + t.sum - (m - 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [wordNumerator_append, hlen]
  constructor
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hrange.1) _
  · calc
      _ ≤ 3 ^ m * wordNumerator u + 2 ^ u.sum * (C + K * 2 ^ (t.sum - (m - 1))) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hrange.2) _
      _ = _ := by rw [← hp]; ring

theorem block_five_numerator_range (u t : List ℕ) (hlen : t.length = 5)
    (hpos : ∀ x ∈ t, 0 < x) :
    3 ^ 5 * wordNumerator u + 2 ^ u.sum * 81 ≤ wordNumerator (u ++ t) ∧
      wordNumerator (u ++ t) ≤
        (3 ^ 5 * wordNumerator u + 2 ^ u.sum * 81) + 65 * 2 ^ (u.sum + t.sum - 4) := by
  have hs := tail_length_le_sum t hpos
  exact block_tail_numerator_range u t 5 81 65 hlen (by omega)
    (tail_five_numerator_range t hlen hpos)

theorem block_six_numerator_range (u t : List ℕ) (hlen : t.length = 6)
    (hpos : ∀ x ∈ t, 0 < x) :
    3 ^ 6 * wordNumerator u + 2 ^ u.sum * 243 ≤ wordNumerator (u ++ t) ∧
      wordNumerator (u ++ t) ≤
        (3 ^ 6 * wordNumerator u + 2 ^ u.sum * 243) + 211 * 2 ^ (u.sum + t.sum - 5) := by
  have hs := tail_length_le_sum t hpos
  exact block_tail_numerator_range u t 6 243 211 hlen (by omega)
    (tail_six_numerator_range t hlen hpos)

end CollatzConjecture.VariableTail


/-! Component: FourTailActualBlock. -/
namespace CollatzConjecture.VariableTail

open Finset BinaryAlphabet BinaryRounded ActualBlockProfiles CycleBlockLatticeEnergy
open Fin.CommRing
open scoped BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem map_ofFn_const {α β : Type*} {g : ℕ} (v : Fin g → α) (f : α → β)
    (c : β) (hc : ∀ j, f (v j)=c) :
    (List.ofFn v).map f = List.replicate g c := by
  rw [List.map_ofFn]
  calc
    _ = List.ofFn (fun _ : Fin g => c) := by
      congr 1
      funext j
      exact hc j
    _ = _ := List.ofFn_const g c

private theorem flatten_ofFn_length {g q : ℕ} (v : Fin g → List ℕ)
    (hq : ∀ j, (v j).length=q) :
    (List.ofFn v).flatten.length=g*q := by
  rw [List.length_flatten, map_ofFn_const v List.length q hq, List.sum_replicate]
  rfl

private theorem flatten_ofFn_sum {g p : ℕ} (v : Fin g → List ℕ)
    (hp : ∀ j, (v j).sum=p) :
    (List.ofFn v).flatten.sum=g*p := by
  rw [List.sum_flatten, map_ofFn_const v List.sum p hp, List.sum_replicate]
  rfl

private theorem cut_length_sum {g q : ℕ} (v : Fin g → List ℕ)
    (hq : ∀ j, (v j).length=q) (j : ℕ) (hj : j≤g) :
    (((List.ofFn v).map List.length).take j).sum=j*q := by
  rw [map_ofFn_const v List.length q hq, List.take_replicate,
    Nat.min_eq_left hj, List.sum_replicate]
  rfl

private theorem flatten_ofFn_take_sum {g q p : ℕ} (v : Fin g → List ℕ)
    (hq : ∀ j, (v j).length=q) (hp : ∀ j, (v j).sum=p)
    (j : ℕ) (hj : j≤g) :
    ((List.ofFn v).flatten.take (j*q)).sum=j*p := by
  rw [← cut_length_sum v hq j hj, List.take_sum_flatten,
    List.sum_flatten, List.map_take, map_ofFn_const v List.sum p hp,
    List.take_replicate, Nat.min_eq_left hj, List.sum_replicate]
  rfl

private theorem flatten_ofFn_rotate_take {g q : ℕ} (v : Fin g → List ℕ)
    (hq : ∀ j, (v j).length=q) (j : Fin g) :
    (((List.ofFn v).flatten).rotate (j.val*q)).take q=v j := by
  have hslice := List.drop_take_succ_flatten_eq_getElem (List.ofFn v) j.val
    (by simp)
  rw [cut_length_sum v hq (j.val+1) (by omega),
    cut_length_sum v hq j.val j.isLt.le] at hslice
  have hdrop : ((List.ofFn v).flatten.drop (j.val*q)).take q=v j := by
    rw [List.take_drop, show j.val*q+q=(j.val+1)*q by ring]
    simpa only [List.getElem_ofFn] using hslice
  have hnext : (j.val+1)*q≤g*q := Nat.mul_le_mul_right q (by omega)
  have hcut : j.val*q+q≤g*q := by nlinarith
  have hjq : j.val*q≤(List.ofFn v).flatten.length := by
    rw [flatten_ofFn_length v hq]
    nlinarith
  have hremain : q≤((List.ofFn v).flatten.drop (j.val*q)).length := by
    rw [List.length_drop, flatten_ofFn_length v hq]
    omega
  rw [List.rotate_eq_drop_append_take hjq, List.take_append_of_le_length hremain]
  exact hdrop

theorem block_length {g r T : ℕ} (u : List ℕ) (tails : Fin g → List ℕ)
    (hf : Fits tails r T) (j : Fin g) : (block u tails j).length=u.length+r := by
  simp only [block, List.length_append, (hf j).1]

theorem block_sum {g r T : ℕ} (u : List ℕ) (tails : Fin g → List ℕ)
    (hf : Fits tails r T) (j : Fin g) : (block u tails j).sum=u.sum+T := by
  simp only [block, List.sum_append, (hf j).2.1]

theorem word_length {g r T : ℕ} (u : List ℕ) (tails : Fin g → List ℕ)
    (hf : Fits tails r T) : (word u tails).length=g*(u.length+r) :=
  flatten_ofFn_length (block u tails) (block_length u tails hf)

theorem word_sum {g r T : ℕ} (u : List ℕ) (tails : Fin g → List ℕ)
    (hf : Fits tails r T) : (word u tails).sum=g*(u.sum+T) :=
  flatten_ofFn_sum (block u tails) (block_sum u tails hf)

theorem word_pos {g r T : ℕ} (u : List ℕ) (tails : Fin g → List ℕ)
    (hu : ∀ a∈u, 0<a) (hf : Fits tails r T) : ∀ a∈word u tails, 0<a := by
  intro a ha
  obtain ⟨v, hv, hav⟩ := List.mem_flatten.mp ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
  rcases List.mem_append.mp hav with ha | ha
  · exact hu a ha
  · exact (hf j).2.2 a ha

theorem word_rotate_take {g r T : ℕ} (u : List ℕ) (tails : Fin g → List ℕ)
    (hf : Fits tails r T) (j : Fin g) :
    ((word u tails).rotate (j.val*(u.length+r))).take (u.length+r)=block u tails j :=
  flatten_ofFn_rotate_take (block u tails) (block_length u tails hf) j

private theorem prefixCost_cons (w : List ℕ) (i : Fin w.length) (n : ℕ) :
    prefixCost w i (n+1)=phaseExponent w i+prefixCost w (finRotate w.length i) n := by
  have hphase (t : ℕ) : phase w i (t+1)=phase w (finRotate w.length i) t := by
    simpa only [Nat.add_comm, phase, pow_one] using phase_add w i 1 t
  unfold prefixCost
  rw [sum_range_succ']
  simp only [phase_zero, hphase]
  omega

private theorem profileWord_sum (w : List ℕ) (n : ℕ) (i : Fin w.length) :
    (profileWord (finRotate w.length : Fin w.length → Fin w.length)
      (phaseExponent w) n i).sum=prefixCost w i n := by
  induction n generalizing i with
  | zero => simp [profileWord, prefixCost]
  | succ n ih => rw [profileWord, List.sum_cons, ih, prefixCost_cons]

theorem prefixCost_eq_take_sum (w : List ℕ) (i : Fin w.length) (n : ℕ)
    (hn : n≤w.length) : prefixCost w i n=((w.rotate i.val).take n).sum := by
  rw [← MatchingBlocks.profileWord_phaseExponent w n hn i]
  exact (profileWord_sum w n i).symm

theorem prefixCost_blocks {g r T : ℕ} (u : List ℕ) (tails : Fin g → List ℕ)
    (hf : Fits tails r T) (hw : 0<(word u tails).length) (j : ℕ) (hj : j≤g) :
    prefixCost (word u tails) ⟨0,hw⟩ (j*(u.length+r))=j*(u.sum+T) := by
  have hn : j*(u.length+r)≤(word u tails).length := by
    rw [word_length u tails hf]
    exact Nat.mul_le_mul_right _ hj
  rw [prefixCost_eq_take_sum _ _ _ hn]
  change (((word u tails).rotate 0).take (j*(u.length+r))).sum=j*(u.sum+T)
  rw [List.rotate_zero]
  exact flatten_ofFn_take_sum (block u tails) (block_length u tails hf)
    (block_sum u tails hf) j hj

theorem blockOffsets_zero {g r T : ℕ} [NeZero g] (u : List ℕ)
    (tails : Fin g → List ℕ) (hf : Fits tails r T)
    (hw : 0<(word u tails).length) (j : Fin g) :
    blockOffsets (word u tails) ⟨0,hw⟩ (u.length+r) (u.sum+T) g j=0 := by
  unfold blockOffsets
  rw [prefixCost_blocks u tails hf hw j.val j.isLt.le]
  simp

theorem initial_height_zero {g r T : ℕ} [NeZero g] (u : List ℕ)
    (tails : Fin g → List ℕ) (hf : Fits tails r T)
    (hw : 0<(word u tails).length) (j : Fin g) :
    height (word u tails)
      (blockStarts (word u tails) ⟨0,hw⟩ (u.length+r) g)
      (blockOffsets (word u tails) ⟨0,hw⟩ (u.length+r) (u.sum+T) g) j 0=0 := by
  have hc (j : Fin g) : cost (word u tails)
      (blockStarts (word u tails) ⟨0,hw⟩ (u.length+r) g)
      (blockOffsets (word u tails) ⟨0,hw⟩ (u.length+r) (u.sum+T) g) j 0=0 := by
    simp only [cost, blockOffsets_zero u tails hf hw, prefixCost,
      range_zero, sum_empty, Nat.cast_zero, add_zero]
  have hb : baseline (word u tails)
      (blockStarts (word u tails) ⟨0,hw⟩ (u.length+r) g)
      (blockOffsets (word u tails) ⟨0,hw⟩ (u.length+r) (u.sum+T) g) 0=0 := by
    unfold baseline
    simp only [hc]
    simp
  unfold height
  rw [hc, hb]
  rfl

theorem liftedState_start {g r T : ℕ} [NeZero g] (u : List ℕ)
    (tails : Fin g → List ℕ) (hf : Fits tails r T)
    (hw : 0<(word u tails).length) (j : Fin g) :
    liftedState (word u tails) ⟨0,hw⟩ (u.length+r) (u.sum+T) g j 0 =
      phaseHeight (word u tails)
        (blockStarts (word u tails) ⟨0,hw⟩ (u.length+r) g j) := by
  unfold liftedState
  rw [initial_height_zero u tails hf hw, pow_zero, one_mul, phase_zero]

theorem blockStarts_val {g r T : ℕ} [NeZero g] (u : List ℕ)
    (tails : Fin g → List ℕ) (hf : Fits tails r T)
    (hw : 0<(word u tails).length) (j : Fin g) :
    (blockStarts (word u tails) ⟨0,hw⟩ (u.length+r) g j).val=j.val*(u.length+r) := by
  let : NeZero (word u tails).length := ⟨hw.ne'⟩
  have hq : 0<u.length+r := by
    have hlen := word_length u tails hf
    by_contra! h
    have hq0 : u.length+r=0 := by omega
    rw [hq0, Nat.mul_zero] at hlen
    omega
  have hj : j.val*(u.length+r)<(word u tails).length := by
    rw [word_length u tails hf]
    exact Nat.mul_lt_mul_of_pos_right j.isLt hq
  unfold blockStarts
  rw [phase_eq_add]
  simp only [Fin.val_add, Fin.val_natCast]
  simp [Nat.mod_eq_of_lt hj]

theorem intercept_eq_forcing {g r T : ℕ} [NeZero g] (u : List ℕ)
    (tails : Fin g → List ℕ) (hu : ∀ a∈u,0<a) (hf : Fits tails r T)
    (hd : 0<cycleDenominator (word u tails))
    (hw : 0<(word u tails).length) (j : Fin g) :
    intercept (word u tails) ⟨0,hw⟩ (u.length+r) (u.sum+T) g j=forcing u tails j := by
  let w := word u tails
  let q := u.length+r
  let p := u.sum+T
  let i : Fin w.length := ⟨0,hw⟩
  have hk : w.length=g*q := word_length u tails hf
  have hs : w.sum=g*p := word_sum u tails hf
  have ha : ∀ a∈w,0<a := word_pos u tails hu hf
  have hq : q≤w.length := by
    rw [hk]
    have hg : 1≤g := NeZero.one_le
    simpa using Nat.mul_le_mul_right q hg
  have hpref : ((w.rotate (blockStarts w i q g j).val).take q)=block u tails j := by
    rw [blockStarts_val u tails hf hw j]
    exact word_rotate_take u tails hf j
  have hpath := scaledWord_profileWord (finRotate w.length : Fin w.length → Fin w.length)
    (phaseExponent w) (phaseHeight w) (cycleRoot w).den (phaseHeight_edge w hd) q
    (blockStarts w i q g j)
  rw [MatchingBlocks.profileWord_phaseExponent w q hq, hpref] at hpath
  have heq := scaledWord_formula hpath
  have hend : (fun k : Fin w.length => finRotate w.length k)^[q]
      (blockStarts w i q g j)=blockStarts w i q g (finRotate g j) := by
    simpa only [phase, Equiv.Perm.coe_pow] using block_phase_twist w i q g hk j
  rw [hend, block_sum u tails hf j, block_length u tails hf j] at heq
  have hreal :
      (2:ℝ)^p*(liftedState w i q p g (finRotate g j) 0:ℝ) =
        (3:ℝ)^q*(liftedState w i q p g j 0:ℝ)+
          ((cycleRoot w).den:ℝ)*(forcing u tails j:ℝ) := by
    simpa only [liftedState_start u tails hf hw, forcing, i, w, q, p] using
      (show (2:ℝ)^(u.sum+T)*(phaseHeight w (blockStarts w i q g (finRotate g j)):ℝ) =
        (3:ℝ)^(u.length+r)*(phaseHeight w (blockStarts w i q g j):ℝ)+
          ((cycleRoot w).den:ℝ)*(wordNumerator (block u tails j):ℝ) by exact_mod_cast heq)
  have hinter := actual_intercept_equation w i q p g hd ha hk hs j
  have hb : (0:ℝ)<(cycleRoot w).den := by exact_mod_cast (cycleRoot w).den_pos
  have hc : ((cycleRoot w).den:ℝ)*(intercept w i q p g j:ℝ) =
      ((cycleRoot w).den:ℝ)*(forcing u tails j:ℝ) := by linarith only [hreal,hinter]
  have he : (intercept w i q p g j:ℝ)=(forcing u tails j:ℝ) :=
    mul_left_cancel₀ hb.ne' hc
  exact_mod_cast he




/-- Actual common-prefix equal-clock blocks satisfy the odd-lattice energy
floor. Every state and forcing coefficient comes from the flattened word. -/
theorem actual_block_energy {g r T : ℕ} [NeZero g] (u : List ℕ)
    (tails : Fin g → List ℕ) (hu : ∀ a∈u,0<a) (hf : Fits tails r T)
    (hg : 2≤g) (hd : 0<cycleDenominator (word u tails))
    (hp : PrimitiveRotations (word u tails)) :
    4*(((2:ℝ)^(u.sum+T)-(3:ℝ)^(u.length+r))^2*(g:ℝ)*((g:ℝ)^2-1)+
      12*(2:ℝ)^(u.sum+T)*(3:ℝ)^(u.length+r)*(4*(g:ℝ)-6)) ≤
      12*((cycleRoot (word u tails)).den:ℝ)^2*
        CyclicIntegerEnergy.centered (realForcing u tails) := by
  let w := word u tails
  let q := u.length+r
  let p := u.sum+T
  have hw : 0<w.length := by
    by_contra! h
    have he : w=[] := List.length_eq_zero_iff.mp (by omega)
    have hdw : 0<cycleDenominator w := hd
    simp [he, cycleDenominator] at hdw
  let i : Fin w.length := ⟨0,hw⟩
  have hk : w.length=g*q := word_length u tails hf
  have hs : w.sum=g*p := word_sum u tails hf
  have ha : ∀ a∈w,0<a := word_pos u tails hu hf
  have hq : 0<q := by
    by_contra! h
    have hq0 : q=0 := by omega
    rw [hq0, Nat.mul_zero] at hk
    omega
  let x : Fin g → ℕ := fun j => liftedState w i q p g j 0
  have hxi : Function.Injective x :=
    liftedState_injective w i q p g hd ha hp hk hq
  have hxo : ∀ j, Odd (x j) := by
    intro j
    dsimp only [x]
    rw [liftedState_start u tails hf hw j]
    exact phaseHeight_odd w hd ha _
  have hb := odd_integer_affine_energy g hg x hxi hxo
    ((2:ℝ)^p) ((3:ℝ)^q) (by positivity) (by positivity)
  have hfun : (fun j : Fin g =>
      (2:ℝ)^p*(x (finRotate g j):ℝ)-(3:ℝ)^q*(x j:ℝ)) =
      (fun j => ((cycleRoot w).den:ℝ)*realForcing u tails j) := by
    funext j
    have he := actual_intercept_equation w i q p g hd ha hk hs j
    rw [intercept_eq_forcing u tails hu hf hd hw j] at he
    exact he.symm
  rw [hfun, CyclicIntegerEnergy.centered_smul] at hb
  simpa only [w, q, p, mul_assoc] using hb

/-- Integral specialization of the actual odd-lattice block bound. -/
theorem integral_block_energy {g r T : ℕ} [NeZero g] (u : List ℕ)
    (tails : Fin g → List ℕ) (hu : ∀ a∈u,0<a) (hf : Fits tails r T)
    (hg : 2≤g) (hd : 0<cycleDenominator (word u tails))
    (hp : PrimitiveRotations (word u tails)) (hi : (cycleRoot (word u tails)).den=1) :
    4*(((2:ℝ)^(u.sum+T)-(3:ℝ)^(u.length+r))^2*(g:ℝ)*((g:ℝ)^2-1)+
      12*(2:ℝ)^(u.sum+T)*(3:ℝ)^(u.length+r)*(4*(g:ℝ)-6)) ≤
      12*CyclicIntegerEnergy.centered (realForcing u tails) := by
  simpa only [hi, Nat.cast_one, one_pow, mul_one] using
    actual_block_energy u tails hu hf hg hd hp

#print axioms intercept_eq_forcing
#print axioms actual_block_energy
#print axioms integral_block_energy


end CollatzConjecture.VariableTail


/-! Component: FourTailMain. -/
namespace CollatzConjecture.VariableTail

open BinaryAlphabet

variable {g T : ℕ} [NeZero g]

theorem fits_sum_ge_length {r : ℕ} {tails : Fin g → List ℕ}
    (hf : Fits tails r T) : r ≤ T := by
  let j : Fin g := ⟨0, NeZero.pos g⟩
  have h := tail_length_le_sum (tails j) (hf j).2.2
  simpa only [(hf j).1, (hf j).2.1] using h

theorem forcing_five_variance_bound (u : List ℕ) (tails : Fin g → List ℕ)
    (hf : Fits tails 5 T) :
    12 * CyclicIntegerEnergy.centered (realForcing u tails) ≤
      (12675 / 256 : ℝ) * (g : ℝ) * ((2 : ℝ) ^ (u.sum + T)) ^ 2 := by
  let C := 3 ^ 5 * wordNumerator u + 2 ^ u.sum * 81
  have hlo (j : Fin g) : C ≤ forcing u tails j :=
    (block_five_numerator_range u (tails j) (hf j).1 (hf j).2.2).1
  have hhi (j : Fin g) : forcing u tails j ≤ C + 65 * 2 ^ (u.sum + T - 4) := by
    have h := (block_five_numerator_range u (tails j) (hf j).1 (hf j).2.2).2
    simpa only [(hf j).2.1, forcing, block, C] using h
  have hT := fits_sum_ge_length hf
  have h := nat_interval_centered_bound (NeZero.pos g) (forcing u tails)
    C 65 (u.sum + T) 4 (by omega) hlo hhi
  norm_num at h
  change 12 * CyclicIntegerEnergy.centered (fun j : Fin g => (forcing u tails j : ℝ)) ≤ _
  exact h

theorem forcing_six_variance_bound (u : List ℕ) (tails : Fin g → List ℕ)
    (hf : Fits tails 6 T) :
    12 * CyclicIntegerEnergy.centered (realForcing u tails) ≤
      (133563 / 1024 : ℝ) * (g : ℝ) * ((2 : ℝ) ^ (u.sum + T)) ^ 2 := by
  let C := 3 ^ 6 * wordNumerator u + 2 ^ u.sum * 243
  have hlo (j : Fin g) : C ≤ forcing u tails j :=
    (block_six_numerator_range u (tails j) (hf j).1 (hf j).2.2).1
  have hhi (j : Fin g) : forcing u tails j ≤ C + 211 * 2 ^ (u.sum + T - 5) := by
    have h := (block_six_numerator_range u (tails j) (hf j).1 (hf j).2.2).2
    simpa only [(hf j).2.1, forcing, block, C] using h
  have hT := fits_sum_ge_length hf
  have h := nat_interval_centered_bound (NeZero.pos g) (forcing u tails)
    C 211 (u.sum + T) 5 (by omega) hlo hhi
  norm_num at h
  change 12 * CyclicIntegerEnergy.centered (fun j : Fin g => (forcing u tails j : ℝ)) ≤ _
  exact h

omit [NeZero g] in
theorem block_shape_of_denominator_pos {r : ℕ} (u : List ℕ)
    (tails : Fin g → List ℕ) (hf : Fits tails r T)
    (hd : 0 < cycleDenominator (word u tails)) :
    3 ^ (u.length + r) < 2 ^ (u.sum + T) := by
  have hNat : (3 : ℕ) ^ (word u tails).length < 2 ^ (word u tails).sum := by
    exact_mod_cast sub_pos.mp hd
  rw [word_length u tails hf, word_sum u tails hf] at hNat
  have hpow : (3 ^ (u.length + r)) ^ g < (2 ^ (u.sum + T)) ^ g := by
    simpa only [← pow_mul, Nat.mul_comm (u.length + r) g,
      Nat.mul_comm (u.sum + T) g] using hNat
  by_contra! h
  exact (not_le_of_gt hpow) (Nat.pow_le_pow_left h g)

/-- Uniform exclusion with five arbitrary positive final exponents per
block. Only their length and total are fixed. No spectral upper estimate,
prime block count, height bound or length budget is supplied. -/
theorem no_integral_root_five (u : List ℕ) (tails : Fin g → List ℕ)
    (hu : ∀ a ∈ u, 0 < a) (hf : Fits tails 5 T) (hg : 5 ≤ g)
    (hd : 0 < cycleDenominator (word u tails))
    (hp : PrimitiveRotations (word u tails)) :
    (cycleRoot (word u tails)).den ≠ 1 := by
  intro hi
  have hgap := block_shape_of_denominator_pos u tails hf hd
  have hgapR : (3 : ℝ) ^ (u.length + 5) < 2 ^ (u.sum + T) := by exact_mod_cast hgap
  have hfloor := integral_block_energy u tails hu hf (by omega) hd hp hi
  have hupper := forcing_five_variance_bound u tails hf
  have hstrict := four_energy_floor_gt_five_tail g hg
    ((2 : ℝ) ^ (u.sum + T)) ((3 : ℝ) ^ (u.length + 5)) (by positivity) hgapR
  exact (not_lt_of_ge (hfloor.trans hupper)) hstrict

/-- Uniform exclusion with six arbitrary positive final exponents per
block, for every block count at least eight, including composite counts. -/
theorem no_integral_root_six (u : List ℕ) (tails : Fin g → List ℕ)
    (hu : ∀ a ∈ u, 0 < a) (hf : Fits tails 6 T) (hg : 8 ≤ g)
    (hd : 0 < cycleDenominator (word u tails))
    (hp : PrimitiveRotations (word u tails)) :
    (cycleRoot (word u tails)).den ≠ 1 := by
  intro hi
  have hgap := block_shape_of_denominator_pos u tails hf hd
  have hgapR : (3 : ℝ) ^ (u.length + 6) < 2 ^ (u.sum + T) := by exact_mod_cast hgap
  have hfloor := integral_block_energy u tails hu hf (by omega) hd hp hi
  have hupper := forcing_six_variance_bound u tails hf
  have hstrict := four_energy_floor_gt_six_tail g hg
    ((2 : ℝ) ^ (u.sum + T)) ((3 : ℝ) ^ (u.length + 6)) (by positivity) hgapR
  exact (not_lt_of_ge (hfloor.trans hupper)) hstrict

theorem no_affine_cycle_five (u : List ℕ) (tails : Fin g → List ℕ)
    (hu : ∀ a ∈ u, 0 < a) (hf : Fits tails 5 T) (hg : 5 ≤ g)
    (hp : PrimitiveRotations (word u tails)) (x : ℕ) :
    ¬ AffineWord (word u tails) x x := by
  intro hclosed
  have hw : word u tails ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [word_length u tails hf]
    exact Nat.mul_pos (NeZero.pos g) (by omega)
  have hd := cycleDenominator_pos_of_affineWord hw hclosed
  apply no_integral_root_five u tails hu hf hg hd hp
  rw [cycleRoot_of_affineWord hw hclosed]
  simp

theorem no_affine_cycle_six (u : List ℕ) (tails : Fin g → List ℕ)
    (hu : ∀ a ∈ u, 0 < a) (hf : Fits tails 6 T) (hg : 8 ≤ g)
    (hp : PrimitiveRotations (word u tails)) (x : ℕ) :
    ¬ AffineWord (word u tails) x x := by
  intro hclosed
  have hw : word u tails ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [word_length u tails hf]
    exact Nat.mul_pos (NeZero.pos g) (by omega)
  have hd := cycleDenominator_pos_of_affineWord hw hclosed
  apply no_integral_root_six u tails hu hf hg hd hp
  rw [cycleRoot_of_affineWord hw hclosed]
  simp

#print axioms no_integral_root_five
#print axioms no_integral_root_six
#print axioms no_affine_cycle_five
#print axioms no_affine_cycle_six

end CollatzConjecture.VariableTail


/-! Component: FourTailControls. -/
namespace CollatzConjecture.VariableTail

open BinaryAlphabet

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def controlPrefix : List ℕ := [1, 2]

def controlTails : Fin 8 → List ℕ := ![
  [5, 1, 1, 1, 1, 1],
  [1, 5, 1, 1, 1, 1],
  [1, 1, 5, 1, 1, 1],
  [1, 1, 1, 5, 1, 1],
  [1, 1, 1, 1, 5, 1],
  [1, 1, 1, 1, 1, 5],
  [2, 2, 2, 2, 1, 1],
  [1, 2, 1, 2, 3, 1]]

def controlWord : List ℕ := word controlPrefix controlTails

theorem control_prefix_positive : ∀ a ∈ controlPrefix, 0 < a := by decide

theorem control_fits : Fits controlTails 6 10 := by
  unfold Fits
  decide

theorem control_word_length : controlWord.length = 64 := by
  simpa [controlWord, controlPrefix] using word_length controlPrefix controlTails control_fits

theorem control_word_sum : controlWord.sum = 104 := by
  simpa [controlWord, controlPrefix] using word_sum controlPrefix controlTails control_fits

theorem control_word_positive : ∀ a ∈ controlWord, 0 < a :=
  word_pos controlPrefix controlTails control_prefix_positive control_fits

/-- The actual 64-entry control word has distinct cyclic rotations. -/
theorem control_primitive : PrimitiveRotations controlWord := by
  unfold PrimitiveRotations Function.Injective
  decide +kernel

/-- Its contracting multiplier is checked from the eight-entry block
inequality `3^8 < 2^13`, rather than supplied as an assumption. -/
theorem control_denominator_positive : 0 < cycleDenominator controlWord := by
  have hp : ((3 : ℕ) ^ 8) ^ 8 < ((2 : ℕ) ^ 13) ^ 8 :=
    Nat.pow_lt_pow_left (by decide) (by decide)
  have hp' : (3 : ℕ) ^ 64 < 2 ^ 104 := by
    simpa only [← pow_mul] using hp
  unfold cycleDenominator
  rw [control_word_sum, control_word_length]
  apply sub_pos.mpr
  exact_mod_cast hp'

/-- A concrete composite-block application with all positivity, equal-tail
data and actual primitivity obligations discharged. -/
theorem control_no_affine_cycle (x : ℕ) : ¬ AffineWord controlWord x x :=
  no_affine_cycle_six controlPrefix controlTails control_prefix_positive control_fits
    (by decide) control_primitive x

theorem control_no_integral_root : (cycleRoot controlWord).den ≠ 1 :=
  no_integral_root_six controlPrefix controlTails control_prefix_positive control_fits
    (by decide) control_denominator_positive control_primitive

end CollatzConjecture.VariableTail
