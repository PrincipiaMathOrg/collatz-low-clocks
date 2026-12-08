import Collatz.Ledger.FiniteTernaryTrace
import Collatz.Ledger.MixedDescent
import Erdos1135.ND.PositiveDensity.CommonZFullReverseKernel

/-!
# The finite Syracuse density on positive integer predecessors

A legal residue label is realized by a unique positive odd predecessor at
the specified exponent. Summing over that label once per exponent gives
the recurrence for the scaled finite density on positive integers.
-/

namespace CollatzConjecture

open Function Erdos1135.Tao Erdos1135.ND.PositiveDensity

/-- A divisibility-certified reverse step is an actual odd input followed
by the prescribed halvings. -/
theorem odd_predecessor_of_reverse_divisibility {z : ℕ} (hz : 0 < z) (e : ℕ+)
    (hlegal : 3 ∣ 2 ^ (e : ℕ) * z - 1) :
    let u := ndSyracuseFullReversePredecessor z e
    Odd u ∧ 3 * u + 1 = 2 ^ (e : ℕ) * z ∧ collatzStep^[(e : ℕ) + 1] u = z := by
  let u := ndSyracuseFullReversePredecessor z e
  have hpos : 0 < 2 ^ (e : ℕ) * z := by positivity
  have hmul : 3 * u = 2 ^ (e : ℕ) * z - 1 := Nat.mul_div_cancel' hlegal
  have haff : 3 * u + 1 = 2 ^ (e : ℕ) * z := by omega
  have heven : Even (2 ^ (e : ℕ) * z) := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero e.2.ne'
    refine ⟨2 ^ i * z, ?_⟩
    calc
      2 ^ (e : ℕ) * z = 2 ^ (i + 1) * z := congrArg (fun k : ℕ => (2 : ℕ) ^ k * z) hi
      _ = 2 ^ i * z + 2 ^ i * z := by rw [pow_succ]; ring
  have hu : Odd u := by
    rw [Nat.odd_iff]
    have hmod := Nat.even_iff.mp heven
    omega
  exact ⟨hu, haff, iterate_collatzStep_of_odd_affine (Nat.not_even_iff_odd.mpr hu) haff⟩

private theorem syracStep_natCast_eq_of_affine {q u z : ℕ} {e : ℕ+}
    (haff : 3 * u + 1 = 2 ^ (e : ℕ) * z) :
    syracStep q (u : ZMod (3 ^ q)) e = (z : ZMod (3 ^ (q + 1))) := by
  let y : ZMod (3 ^ q) := u
  have hy : y.val ≡ u [MOD 3 ^ q] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.natCast_zmod_val y)
  have hmod : 3 * y.val + 1 ≡ 3 * u + 1 [MOD 3 ^ (q + 1)] := by
    simpa only [pow_succ'] using ((Nat.ModEq.mul_left' 3 hy).add (Nat.ModEq.refl 1))
  rw [haff] at hmod
  have hcast : ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (q + 1))) =
      ((2 ^ (e : ℕ) * z : ℕ) : ZMod (3 ^ (q + 1))) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have hcast' : (3 : ZMod (3 ^ (q + 1))) * (y.val : ZMod (3 ^ (q + 1))) + 1 =
      (2 : ZMod (3 ^ (q + 1))) ^ (e : ℕ) * (z : ZMod (3 ^ (q + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcast
  change (((2 : ZMod (3 ^ (q + 1))) ^ (e : ℕ))⁻¹) *
    ((3 : ZMod (3 ^ (q + 1))) * (y.val : ZMod (3 ^ (q + 1))) + 1) = _
  rw [hcast', ← mul_assoc, taoZModThreePow_inv_two_pow_mul, one_mul]

/-- For a fixed exponent, a legal reverse branch contributes precisely the
single label of its positive integer predecessor. -/
theorem syracStep_eq_natCast_iff_reversePredecessor {q z : ℕ} (hz : 0 < z)
    (y : ZMod (3 ^ q)) (e : ℕ+) :
    syracStep q y e = (z : ZMod (3 ^ (q + 1))) ↔
      3 ∣ 2 ^ (e : ℕ) * z - 1 ∧ y = (ndSyracuseFullReversePredecessor z e : ZMod (3 ^ q)) := by
  constructor
  · intro hstep
    exact ⟨three_dvd_ndSyracuseFullReverseNumerator q z y e hstep,
      (ndSyracuseFullReversePredecessor_residue q z y e hstep).symm⟩
  · rintro ⟨hlegal, rfl⟩
    exact syracStep_natCast_eq_of_affine (odd_predecessor_of_reverse_divisibility hz e hlegal).2.1

/-- A legal label at an odd target lifts to the positive odd parent with
that exact Syracuse exponent and with the given ternary label. -/
theorem odd_target_predecessor_of_syracStep_label {q z : ℕ} (hz : Odd z)
    (y : ZMod (3 ^ q)) (e : ℕ+) (hstep : syracStep q y e = (z : ZMod (3 ^ (q + 1)))) :
    let u := ndSyracuseFullReversePredecessor z e
    0 < u ∧ Odd u ∧ syracuseExponent u = (e : ℕ) ∧ syracuse u = z ∧ (u : ZMod (3 ^ q)) = y := by
  obtain ⟨hlegal, hy⟩ := (syracStep_eq_natCast_iff_reversePredecessor hz.pos y e).mp hstep
  obtain ⟨hu, haff, _⟩ := odd_predecessor_of_reverse_divisibility hz.pos e hlegal
  let u := ndSyracuseFullReversePredecessor z e
  have hpow : 2 ^ syracuseExponent u * syracuse u = 2 ^ (e : ℕ) * z :=
    (two_pow_syracuseExponent_mul_syracuse u).trans haff
  obtain ⟨he, hparent⟩ := two_pow_mul_odd_cancel (syracuse_odd u) hz hpow
  exact ⟨hu.pos, hu, he, hparent, hy.symm⟩

private theorem sum_reverseLabelMass_at_exponent {z : ℕ} (hz : 0 < z) (q : ℕ) (e : ℕ+) :
    (∑ y : ZMod (3 ^ q), ndSyracuseFullReverseLabelMass q (z : ZMod (3 ^ (q + 1))) y e) =
      if 3 ∣ 2 ^ (e : ℕ) * z - 1 then
        (syracPMF q (ndSyracuseFullReversePredecessor z e : ZMod (3 ^ q))).toReal *
          (geom2PNat e).toReal
      else 0 := by
  classical
  by_cases hlegal : 3 ∣ 2 ^ (e : ℕ) * z - 1
  · let p : ZMod (3 ^ q) := ndSyracuseFullReversePredecessor z e
    rw [ite_eq_left hlegal, Finset.sum_eq_single p]
    · have hstep := (syracStep_eq_natCast_iff_reversePredecessor hz p e).mpr ⟨hlegal, rfl⟩
      rw [ndSyracuseFullReverseLabelMass, ite_eq_left hstep]
    · intro y _ hne
      have hstep : syracStep q y e ≠ (z : ZMod (3 ^ (q + 1))) := fun h =>
        hne ((syracStep_eq_natCast_iff_reversePredecessor hz y e).mp h).2
      rw [ndSyracuseFullReverseLabelMass, ite_eq_right hstep]
    · intro hnot
      exact (hnot (Finset.mem_univ p)).elim
  · rw [ite_eq_right hlegal]
    apply Finset.sum_eq_zero
    intro y _
    have hstep : syracStep q y e ≠ (z : ZMod (3 ^ (q + 1))) := fun h =>
      hlegal ((syracStep_eq_natCast_iff_reversePredecessor hz y e).mp h).1
    rw [ndSyracuseFullReverseLabelMass, ite_eq_right hstep]

private theorem scale_reverse_weight (q : ℕ) (e : ℕ+) (p : ℝ) :
    (3 : ℝ) ^ (q + 1) * (p * (geom2PNat e).toReal) =
      (3 : ℝ) / (2 : ℝ) ^ (e : ℕ) * ((3 : ℝ) ^ q * p) := by
  rw [geom2PNat_apply_toReal, pow_succ, div_pow, one_pow]
  ring

/-- The exact finite-density recurrence on the positive integer
representative. Every legal exponent is counted once. -/
theorem finiteSyracuseDensity_succ_eq_tsum_odd_predecessors {z : ℕ} (hz : 0 < z) (q : ℕ) :
    finiteSyracuseDensity (q + 1) z =
      ∑' e : ℕ+, if 3 ∣ 2 ^ (e : ℕ) * z - 1 then
        (3 : ℝ) / (2 : ℝ) ^ (e : ℕ) * finiteSyracuseDensity q (ndSyracuseFullReversePredecessor z e)
      else 0 := by
  classical
  let x : ZMod (3 ^ (q + 1)) := z
  let M (y : ZMod (3 ^ q)) (e : ℕ+) := ndSyracuseFullReverseLabelMass q x y e
  have hswap : (∑ y, ∑' e, M y e) = ∑' e, ∑ y, M y e := by
    symm
    rw [Summable.tsum_finsetSum]
    intro y _
    exact summable_ndSyracuseFullReverseLabelMass q z y
  calc
    finiteSyracuseDensity (q + 1) z = (3 : ℝ) ^ (q + 1) * (∑ y, ∑' e, M y e) := by
      unfold finiteSyracuseDensity
      exact congrArg (fun p => (3 : ℝ) ^ (q + 1) * p)
        (sum_ndSyracuseFullReverseLabelMass_eq_syracPMF q x).symm
    _ = ∑' e, (3 : ℝ) ^ (q + 1) * (∑ y, M y e) := by rw [hswap, tsum_mul_left]
    _ = _ := by
      apply tsum_congr
      intro e
      dsimp only [M, x]
      rw [sum_reverseLabelMass_at_exponent hz]
      split_ifs
      · unfold finiteSyracuseDensity
        exact scale_reverse_weight q e _
      · exact mul_zero _

/-- A legal parent gives its full one-branch contribution to the next
finite density, irrespective of all other predecessors. -/
theorem finiteSyracuseDensity_ge_reverse_predecessor {z : ℕ} (hz : 0 < z) (q : ℕ) (e : ℕ+)
    (hlegal : 3 ∣ 2 ^ (e : ℕ) * z - 1) :
    (3 : ℝ) / (2 : ℝ) ^ (e : ℕ) * finiteSyracuseDensity q (ndSyracuseFullReversePredecessor z e) ≤
      finiteSyracuseDensity (q + 1) z := by
  let x : ZMod (3 ^ (q + 1)) := z
  let y : ZMod (3 ^ q) := ndSyracuseFullReversePredecessor z e
  let M (w : ZMod (3 ^ q)) (a : ℕ+) := ndSyracuseFullReverseLabelMass q x w a
  have he : M y e ≤ ∑' a, M y a :=
    (summable_ndSyracuseFullReverseLabelMass q z y).le_tsum e
      (fun a _ => ndSyracuseFullReverseLabelMass_nonneg q x y a)
  have hy : (∑' a, M y a) ≤ ∑ w, ∑' a, M w a := by
    exact Finset.single_le_sum
      (f := fun w => ∑' a, M w a)
      (fun w _ => tsum_nonneg (fun a => ndSyracuseFullReverseLabelMass_nonneg q x w a))
      (Finset.mem_univ y)
  have hmass := (he.trans hy).trans_eq (sum_ndSyracuseFullReverseLabelMass_eq_syracPMF q x)
  have hstep := (syracStep_eq_natCast_iff_reversePredecessor hz y e).mpr ⟨hlegal, rfl⟩
  dsimp only [M] at hmass
  rw [ndSyracuseFullReverseLabelMass, ite_eq_left hstep] at hmass
  unfold finiteSyracuseDensity
  rw [← scale_reverse_weight]
  exact mul_le_mul_of_nonneg_left hmass (by positivity)

end CollatzConjecture
