import Collatz.Community.Ledger.VariableTailCycleExclusion
import Collatz.Community.Ledger.CycleTernaryLatticeEnergy

/-!
# Joint odd/ternary-unit energy excludes arbitrary seven-tail cycles

Supporting work for the existing Cycle Arithmetic / explore-gcd-period
part. Imports the accepted parity, ternary and actual-word normalizations
unchanged. Actual equal-total block boundary states are distinct odd
integers prime to three. Their half-shifts remain prime to three, giving
four times the ternary energy floor. The positive seven-tail numerator
range then contradicts that floor for every block count at least fifteen.

All positivity, primitive-word, residue, affine and upper-energy hypotheses
are explicit or derived from the actual word. No spectral estimate or
outside theorem is assumed. Primitivity remains essential.

Connection to Collatz: this proves the stated family case supporting
cycleRoot_eq_one_of_integral_long_word / IntegralCycleWordExclusion.
Universal remaining-word coverage is still unproved. These equal-total
blocks give no information at gcd(length,sum)=1. Neither central Collatz
obligation is claimed closed, and no literature-novelty claim is made.
-/

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

/-! Component: JointEnergy -/

/-! # Joint odd and ternary-unit packing for actual block-cycle states

An odd integer `x` prime to three has the form `2*z+3`, where the integer
`z` is also prime to three. Applying the accepted ternary-unit energy bound
to this coordinate gives the joint improvement. The actual block theorem
derives every integer-state, oddness, distinctness and residue hypothesis
from the positive primitive word and its accepted normalization.
-/

namespace CollatzConjecture.JointUnitEnergy

open CyclicIntegerEnergy Finset
open scoped BigOperators

/-- Combining odd spacing with avoidance of multiples of three gives
four times the ternary-unit affine energy floor. The half-shift is allowed
to be negative, so the state `x=1` is retained without an extra hypothesis. -/
theorem odd_unit_integer_affine_energy (g : ℕ) (hg : 2 ≤ g) (x : Fin g → ℕ)
    (hinj : Function.Injective x) (hodd : ∀ j, Odd (x j))
    (hunit : ∀ j, ¬ (3 : ℕ) ∣ x j)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    4 * ((A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
      12 * A * B * (9 * (g : ℝ) - 20)) ≤
      12 * centered (fun j : Fin g =>
        A * (x (finRotate g j) : ℝ) - B * (x j : ℝ)) := by
  let z : Fin g → ℤ := fun j => ((x j / 2 : ℕ) : ℤ) - 1
  have hxNat (j : Fin g) : x j = 2 * (x j / 2) + 1 := by
    have ho := Nat.odd_iff.mp (hodd j)
    have hd := Nat.mod_add_div (x j) 2
    omega
  have hxInt (j : Fin g) : (x j : ℤ) = 2 * z j + 3 := by
    have hh := congrArg (fun n : ℕ => (n : ℤ)) (hxNat j)
    push_cast at hh
    dsimp [z]
    linarith only [hh]
  have hz : Function.Injective z := by
    intro i j he
    apply hinj
    have hcast : (x i : ℤ) = (x j : ℤ) := by rw [hxInt i, hxInt j, he]
    exact_mod_cast hcast
  have hzu : ∀ j, z j % 3 ≠ 0 := by
    intro j hj
    have hdiv : (3 : ℤ) ∣ z j := Int.dvd_of_emod_eq_zero hj
    apply hunit j
    have hxdiv : (3 : ℤ) ∣ (x j : ℤ) := by
      rw [hxInt j]
      exact dvd_add (dvd_mul_of_dvd_right hdiv 2) (dvd_refl 3)
    exact_mod_cast hxdiv
  have hxReal (j : Fin g) : (x j : ℝ) = 2 * (z j : ℝ) + 3 := by
    have hh := congrArg (fun n : ℤ => (n : ℝ)) (hxInt j)
    push_cast at hh
    exact hh
  have hfloor := CycleTernaryLatticeEnergy.unit_affine_energy hg z hz hzu A B hA hB
  have he :
      (fun j : Fin g => A * (x (finRotate g j) : ℝ) - B * (x j : ℝ)) =
      (fun j : Fin g =>
        2 * (A * (z (finRotate g j) : ℝ) - B * (z j : ℝ)) + 3 * (A - B)) := by
    funext j
    rw [hxReal (finRotate g j), hxReal j]
    ring
  have henergy :
      centered (fun j : Fin g => A * (x (finRotate g j) : ℝ) - B * (x j : ℝ)) =
      4 * centered (fun j : Fin g => A * (z (finRotate g j) : ℝ) - B * (z j : ℝ)) := by
    rw [he, VariableTail.centered_add_const (by simpa only [Fintype.card_fin] using
      (show g ≠ 0 by omega)), centered_smul]
    norm_num
  calc
    4 * ((A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
        12 * A * B * (9 * (g : ℝ) - 20)) ≤
        4 * (12 * centered
          (fun j : Fin g => A * (z (finRotate g j) : ℝ) - B * (z j : ℝ))) :=
      mul_le_mul_of_nonneg_left hfloor (by norm_num)
    _ = 12 * centered
        (fun j : Fin g => A * (x (finRotate g j) : ℝ) - B * (x j : ℝ)) := by
      rw [henergy]
      ring

open BinaryAlphabet BinaryRounded ActualBlockProfiles CycleBlockLatticeEnergy VariableTail

/-- Actual equal-total block starts have zero normalized heights. Their
cleared states are distinct odd ternary units, with actual forcing derived
from the block word. No energy or residue condition is an extra premise. -/
theorem actual_block_energy {g r T : ℕ} [NeZero g] (u : List ℕ)
    (tails : Fin g → List ℕ) (hu : ∀ a ∈ u, 0 < a) (hf : Fits tails r T)
    (hg : 2 ≤ g) (hd : 0 < cycleDenominator (word u tails))
    (hp : PrimitiveRotations (word u tails)) :
    4 * (((2 : ℝ) ^ (u.sum + T) - (3 : ℝ) ^ (u.length + r)) ^ 2 *
        (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
      12 * (2 : ℝ) ^ (u.sum + T) * (3 : ℝ) ^ (u.length + r) * (9 * (g : ℝ) - 20)) ≤
      12 * ((cycleRoot (word u tails)).den : ℝ) ^ 2 * centered (realForcing u tails) := by
  let w := word u tails
  let q := u.length + r
  let p := u.sum + T
  have hw : 0 < w.length := by
    by_contra! h
    have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    have hdw : 0 < cycleDenominator w := hd
    simp [he, cycleDenominator] at hdw
  let i : Fin w.length := ⟨0, hw⟩
  have hk : w.length = g * q := word_length u tails hf
  have hs : w.sum = g * p := word_sum u tails hf
  have ha : ∀ a ∈ w, 0 < a := word_pos u tails hu hf
  have hq : 0 < q := by
    by_contra! h
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.mul_zero] at hk
    omega
  let x : Fin g → ℕ := fun j => liftedState w i q p g j 0
  have hxi : Function.Injective x := liftedState_injective w i q p g hd ha hp hk hq
  have hxo : ∀ j, Odd (x j) := by
    intro j
    dsimp only [x]
    rw [liftedState_start u tails hf hw j]
    exact phaseHeight_odd w hd ha _
  have hxu : ∀ j, ¬ (3 : ℕ) ∣ x j :=
    fun j => CycleTernaryLatticeEnergy.liftedState_unit_three w i q p g hd j 0
  have hb := odd_unit_integer_affine_energy g hg x hxi hxo hxu
    ((2 : ℝ) ^ p) ((3 : ℝ) ^ q) (by positivity) (by positivity)
  have hfun : (fun j : Fin g =>
      (2 : ℝ) ^ p * (x (finRotate g j) : ℝ) - (3 : ℝ) ^ q * (x j : ℝ)) =
      (fun j => ((cycleRoot w).den : ℝ) * realForcing u tails j) := by
    funext j
    have he := actual_intercept_equation w i q p g hd ha hk hs j
    rw [intercept_eq_forcing u tails hu hf hd hw j] at he
    exact he.symm
  rw [hfun, centered_smul] at hb
  simpa only [w, q, p, mul_assoc] using hb

/-- Integral-root specialization, retaining the actual-word hypotheses. -/
theorem integral_block_energy {g r T : ℕ} [NeZero g] (u : List ℕ)
    (tails : Fin g → List ℕ) (hu : ∀ a ∈ u, 0 < a) (hf : Fits tails r T)
    (hg : 2 ≤ g) (hd : 0 < cycleDenominator (word u tails))
    (hp : PrimitiveRotations (word u tails)) (hi : (cycleRoot (word u tails)).den = 1) :
    4 * (((2 : ℝ) ^ (u.sum + T) - (3 : ℝ) ^ (u.length + r)) ^ 2 *
        (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
      12 * (2 : ℝ) ^ (u.sum + T) * (3 : ℝ) ^ (u.length + r) * (9 * (g : ℝ) - 20)) ≤
      12 * centered (realForcing u tails) := by
  simpa only [hi, Nat.cast_one, one_pow, mul_one] using
    JointUnitEnergy.actual_block_energy u tails hu hf hg hd hp

end CollatzConjecture.JointUnitEnergy

/-! Component: SevenTailBounds -/

/-! # Seven-tail forcing bounds and the joint-lattice scalar comparison

The forcing interval is derived from positive tail entries and the accepted
six-tail numerator bound. No range estimate is an input to the final variance
theorem. The scalar comparison uses the ternary-unit energy polynomial.
-/

namespace CollatzConjecture.VariableTail

open scoped BigOperators

/-- One more positive entry extends the accepted six-tail interval. -/
theorem tail_seven_numerator_range (t : List ℕ) (hlen : t.length = 7)
    (hpos : ∀ x ∈ t, 0 < x) :
    729 ≤ wordNumerator t ∧
      wordNumerator t ≤ 729 + 665 * 2 ^ (t.sum - 6) := by
  cases t with
  | nil => simp at hlen
  | cons a t =>
    have hlen' : t.length = 6 := by simpa using hlen
    have hpos' : ∀ x ∈ t, 0 < x :=
      fun x hx => hpos x (List.mem_cons_of_mem a hx)
    have hs : 6 ≤ t.sum := by
      simpa only [hlen'] using tail_length_le_sum t hpos'
    have hu := prepend_tail_numerator_bound a t 6 243 211 (by decide) hlen' hs
      (tail_six_numerator_range t hlen' hpos').2
    have hlo : 729 ≤ wordNumerator (a :: t) := by
      rw [wordNumerator, hlen']
      exact Nat.le_add_right _ _
    refine ⟨hlo, ?_⟩
    norm_num at hu
    exact hu

/-- The actual common prefix transports the seven-tail interval. -/
theorem block_seven_numerator_range (u t : List ℕ) (hlen : t.length = 7)
    (hpos : ∀ x ∈ t, 0 < x) :
    3 ^ 7 * wordNumerator u + 2 ^ u.sum * 729 ≤ wordNumerator (u ++ t) ∧
      wordNumerator (u ++ t) ≤
        (3 ^ 7 * wordNumerator u + 2 ^ u.sum * 729) +
          665 * 2 ^ (u.sum + t.sum - 6) := by
  have hs := tail_length_le_sum t hpos
  exact block_tail_numerator_range u t 7 729 665 hlen (by omega)
    (tail_seven_numerator_range t hlen hpos)

/-- A seven-entry positive tail gives an unconditional actual forcing
variance bound at fixed length and total clock. -/
theorem forcing_seven_variance_bound {g T : ℕ} [NeZero g]
    (u : List ℕ) (tails : Fin g → List ℕ) (hf : Fits tails 7 T) :
    12 * CyclicIntegerEnergy.centered (realForcing u tails) ≤
      (1326675 / 4096 : ℝ) * (g : ℝ) * ((2 : ℝ) ^ (u.sum + T)) ^ 2 := by
  let C := 3 ^ 7 * wordNumerator u + 2 ^ u.sum * 729
  have hlo (j : Fin g) : C ≤ forcing u tails j :=
    (block_seven_numerator_range u (tails j) (hf j).1 (hf j).2.2).1
  have hhi (j : Fin g) : forcing u tails j ≤ C + 665 * 2 ^ (u.sum + T - 6) := by
    have h := (block_seven_numerator_range u (tails j) (hf j).1 (hf j).2.2).2
    simpa only [(hf j).2.1, forcing, block, C] using h
  have hT := fits_sum_ge_length hf
  have h := nat_interval_centered_bound (NeZero.pos g) (forcing u tails)
    C 665 (u.sum + T) 6 (by omega) hlo hhi
  norm_num at h
  change 12 * CyclicIntegerEnergy.centered
    (fun j : Fin g => (forcing u tails j : ℝ)) ≤ _
  exact h

end CollatzConjecture.VariableTail

namespace CollatzConjecture.JointUnitEnergy

/-- The scalar core of the fifteen-block joint-lattice bound. -/
theorem joint_energy_core_identity (A B : ℝ) :
    56 * (224 * (A - B) ^ 2 + 92 * A * B - 82 * A ^ 2) =
      (112 * B - 89 * A) ^ 2 + 31 * A ^ 2 := by
  ring

/-- The ternary-unit energy polynomial dominates `82*g*A^2` for every
block count at least fifteen. -/
theorem energy_floor_ge_eighty_two (g : ℕ) (hg : 15 ≤ g) (A B : ℝ)
    (hB : 0 < B) (hAB : B < A) :
    82 * (g : ℝ) * A ^ 2 ≤
      (A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
        12 * A * B * (9 * (g : ℝ) - 20) := by
  have hgR : (15 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) ≤ g := by linarith
  have hA : 0 < A := lt_trans hB hAB
  have hcore : 82 * A ^ 2 ≤ 224 * (A - B) ^ 2 + 92 * A * B := by
    have hid := joint_energy_core_identity A B
    nlinarith only [hid, sq_nonneg (112 * B - 89 * A), sq_nonneg A]
  have hcoreg := mul_le_mul_of_nonneg_left hcore hg0
  have hgg : 0 ≤ (g : ℝ) * ((g : ℝ) ^ 2 - 225) * (A - B) ^ 2 :=
    mul_nonneg (mul_nonneg hg0 (by nlinarith)) (sq_nonneg _)
  have htail : 0 ≤ 16 * A * B * ((g : ℝ) - 15) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hgR)
  nlinarith only [hcoreg, hgg, htail]

/-- Four times the joint-lattice lower polynomial strictly exceeds the
seven-tail forcing-variance upper coefficient. -/
theorem four_energy_floor_gt_seven_tail (g : ℕ) (hg : 15 ≤ g) (A B : ℝ)
    (hB : 0 < B) (hAB : B < A) :
    (1326675 / 4096 : ℝ) * (g : ℝ) * A ^ 2 <
      4 * ((A - B) ^ 2 * (g : ℝ) * ((g : ℝ) ^ 2 - 1) +
        12 * A * B * (9 * (g : ℝ) - 20)) := by
  have hfloor := energy_floor_ge_eighty_two g hg A B hB hAB
  have hA : 0 < A := lt_trans hB hAB
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hscale : 0 < (g : ℝ) * A ^ 2 := mul_pos hgR (sq_pos_of_pos hA)
  nlinarith only [hfloor, hscale]

end CollatzConjecture.JointUnitEnergy

/-! Component: SevenTailExclusion -/

namespace CollatzConjecture.JointUnitEnergy

open BinaryAlphabet VariableTail

variable {g T : ℕ} [NeZero g]

/-- An arbitrary positive seven-entry tail at each equal-total block is
incompatible with an integral primitive cycle as soon as there are fifteen
blocks. Every variance bound and residue condition is derived internally. -/
theorem no_integral_root_seven (u : List ℕ) (tails : Fin g → List ℕ)
    (hu : ∀ a ∈ u, 0 < a) (hf : Fits tails 7 T) (hg : 15 ≤ g)
    (hd : 0 < cycleDenominator (word u tails))
    (hp : PrimitiveRotations (word u tails)) :
    (cycleRoot (word u tails)).den ≠ 1 := by
  intro hi
  have hgap := block_shape_of_denominator_pos u tails hf hd
  have hgapR : (3 : ℝ) ^ (u.length + 7) < 2 ^ (u.sum + T) := by
    exact_mod_cast hgap
  have hfloor := JointUnitEnergy.integral_block_energy u tails hu hf (by omega) hd hp hi
  have hupper := forcing_seven_variance_bound u tails hf
  have hstrict := four_energy_floor_gt_seven_tail g hg
    ((2 : ℝ) ^ (u.sum + T)) ((3 : ℝ) ^ (u.length + 7)) (by positivity) hgapR
  exact (not_lt_of_ge (hfloor.trans hupper)) hstrict

/-- The natural closed-trajectory consumer supplies its own positive
cycle denominator. No contraction or energy hypothesis is required. -/
theorem no_affine_cycle_seven (u : List ℕ) (tails : Fin g → List ℕ)
    (hu : ∀ a ∈ u, 0 < a) (hf : Fits tails 7 T) (hg : 15 ≤ g)
    (hp : PrimitiveRotations (word u tails)) (x : ℕ) :
    ¬ AffineWord (word u tails) x x := by
  intro hclosed
  have hw : word u tails ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [word_length u tails hf]
    exact Nat.mul_pos (NeZero.pos g) (by omega)
  have hd := cycleDenominator_pos_of_affineWord hw hclosed
  apply no_integral_root_seven u tails hu hf hg hd hp
  rw [cycleRoot_of_affineWord hw hclosed]
  simp

end CollatzConjecture.JointUnitEnergy
