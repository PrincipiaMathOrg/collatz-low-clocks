import Mathlib
import Collatz.Community.Ledger.CycleHarmonic
import Collatz.Community.Ledger.SuccessorProduct

/-!
# Successor-dependent packing for actual integral cycle phases

A large local multiplier forces the outgoing exponent to be one and pairs with
its actual successor. Multiplying a finite-permutation potential yields the
quadratic multiplier bound without primitive-word or injectivity hypotheses.
-/

namespace CollatzConjecture.SuccessorPacking

open scoped BigOperators

/-- The quadratic estimate forced by an outgoing clock of at least two. -/
theorem multiplier_sq_le_of_four_floor {M x : ℝ}
    (hM : 4 ≤ M) (hx : M ≤ x) (hclock : 4 * M ≤ 3 * x + 1) :
    (3 + 1 / x) ^ 2 ≤ 9 + 5 / M := by
  have hMpos : 0 < M := by linarith
  have hxpos : 0 < x := lt_of_lt_of_le hMpos hx
  have hp : 0 ≤ (M - 4) * (8 * M + 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hs : 0 ≤ (3 * x - (4 * M - 1)) * (15 * x + 2 * M - 5) :=
    mul_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ 5 * x ^ 2 - 6 * M * x - M := by nlinarith [hp, hs]
  have hleft : 3 + 1 / x = (3 * x + 1) / x := by
    field_simp [hxpos.ne']
  have hright : 9 + 5 / M = (9 * M + 5) / M := by
    field_simp [hMpos.ne']
  rw [hleft, div_pow, hright]
  apply (div_le_div_iff₀ (pow_pos hxpos 2) hMpos).2
  nlinarith [hq]

theorem multiplier_sq_le_of_two_le_clock {M x y : ℝ} {a : ℕ}
    (hM : 4 ≤ M) (hx : M ≤ x) (hy : M ≤ y) (ha : 2 ≤ a)
    (hedge : 3 * x + 1 = (2 : ℝ) ^ a * y) :
    (3 + 1 / x) ^ 2 ≤ 9 + 5 / M := by
  have hMpos : 0 < M := by linarith
  have hypos : 0 < y := lt_of_lt_of_le hMpos hy
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ a := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hmul : 4 * y ≤ (2 : ℝ) ^ a * y :=
    mul_le_mul_of_nonneg_right hpow hypos.le
  apply multiplier_sq_le_of_four_floor hM hx
  nlinarith [hmul, hedge]

theorem successor_multiplier_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hedge : 2 * y = 3 * x + 1) :
    (3 + 1 / x) * (3 + 1 / y) = 9 + 5 / x := by
  field_simp [hx.ne', hy.ne']
  nlinarith [hedge]

/-- A multiplier above the square threshold must pair with its actual successor. -/
theorem successor_multiplier_bound {M x y : ℝ} {a : ℕ}
    (hM : 4 ≤ M) (hx : M ≤ x) (hy : M ≤ y) (ha : 0 < a)
    (hedge : 3 * x + 1 = (2 : ℝ) ^ a * y)
    (hlarge : 9 + 5 / M < (3 + 1 / x) ^ 2) :
    (3 + 1 / x) * (3 + 1 / y) ≤ 9 + 5 / M := by
  have haone : a = 1 := by
    by_contra hne
    have htwo : 2 ≤ a := by omega
    exact (not_lt_of_ge (multiplier_sq_le_of_two_le_clock hM hx hy htwo hedge)) hlarge
  have hMpos : 0 < M := by linarith
  have hxpos : 0 < x := lt_of_lt_of_le hMpos hx
  have hypos : 0 < y := lt_of_lt_of_le hMpos hy
  have he : 2 * y = 3 * x + 1 := by simpa only [haone, pow_one] using hedge.symm
  rw [successor_multiplier_eq hxpos hypos he]
  exact add_le_add (le_refl (9 : ℝ))
    (div_le_div_of_nonneg_left (a := (5 : ℝ)) (by norm_num) hMpos hx)

open BinaryAlphabet

/-- The unscaled phase factors multiply to the exact total dyadic multiplier. -/
theorem phase_factor_product (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) :
    (∏ i : Fin w.length, (3 + 1 / (phaseHeight w i : ℝ))) = (2 : ℝ) ^ w.sum := by
  have he (i : Fin w.length) :
      3 + 1 / (phaseHeight w i : ℝ) =
        3 * (1 + 1 / (3 * (phaseHeight w i : ℝ))) := by
    have hx : (phaseHeight w i : ℝ) ≠ 0 := by
      exact_mod_cast (phaseHeight_pos w hd i).ne'
    field_simp [hx]
  calc
    _ = ∏ i : Fin w.length, (3 : ℝ) * (1 + 1 / (3 * (phaseHeight w i : ℝ))) :=
      Finset.prod_congr rfl (fun i _ => he i)
    _ = (3 : ℝ) ^ w.length *
        ∏ i : Fin w.length, (1 + 1 / (3 * (phaseHeight w i : ℝ))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 : ℝ) ^ w.sum := by
      rw [CycleHarmonic.phase_multiplier_eq_real w hd hi]
      field_simp

/-- Successor packing for all actual integral phases, without a primitivity assumption. -/
theorem cycle_successor_bound_real (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (M : ℝ) (hM : 4 ≤ M) (hfloor : ∀ i : Fin w.length, M ≤ (phaseHeight w i : ℝ)) :
    (2 : ℝ) ^ (2 * w.sum) ≤ (9 + 5 / M) ^ w.length := by
  let f : Fin w.length → ℝ := fun i => 3 + 1 / (phaseHeight w i : ℝ)
  have hf : ∀ i, 0 < f i := by
    intro i
    have hx : (0 : ℝ) < phaseHeight w i := by exact_mod_cast phaseHeight_pos w hd i
    dsimp only [f]
    positivity
  have hMpos : 0 < M := by linarith
  have hK : (0 : ℝ) < 9 + 5 / M := by positivity
  have hpair : ∀ i, 9 + 5 / M < (f i) ^ 2 →
      f i * f ((finRotate w.length) i) ≤ 9 + 5 / M := by
    intro i hlarge
    have hedge : 3 * (phaseHeight w i : ℝ) + 1 =
        (2 : ℝ) ^ phaseExponent w i *
          (phaseHeight w ((finRotate w.length) i) : ℝ) := by
      have h := (phaseHeight_edge w hd i).symm
      simp only [hi] at h
      exact_mod_cast h
    exact successor_multiplier_bound hM (hfloor i) (hfloor ((finRotate w.length) i))
      (MatchingBlocks.phaseExponent_pos w hpos i) hedge hlarge
  have hb := prod_sq_le_pow_of_successor_bound (finRotate w.length) f hf
    (9 + 5 / M) hK hpair
  have hprod : (∏ i, f i) = (2 : ℝ) ^ w.sum := by
    simpa only [f] using phase_factor_product w hd hi
  rw [hprod, Fintype.card_fin, ← pow_mul, Nat.mul_comm w.sum 2] at hb
  exact hb

/-- A denominator-free packing bound for every positive integral cycle word. -/
theorem cycle_successor_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (M : ℕ) (hM : 4 ≤ M) (hfloor : ∀ i : Fin w.length, M ≤ phaseHeight w i) :
    M ^ w.length * 2 ^ (2 * w.sum) ≤ (9 * M + 5) ^ w.length := by
  have hMR : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hfloorR (i : Fin w.length) : (M : ℝ) ≤ phaseHeight w i := by
    exact_mod_cast hfloor i
  have hb := cycle_successor_bound_real w hpos hd hi (M : ℝ) hMR hfloorR
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hmul := mul_le_mul_of_nonneg_left hb (pow_nonneg hMpos.le w.length)
  have heq : (M : ℝ) ^ w.length * (9 + 5 / (M : ℝ)) ^ w.length =
      (9 * (M : ℝ) + 5) ^ w.length := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [heq] at hmul
  exact_mod_cast hmul

#print axioms multiplier_sq_le_of_four_floor
#print axioms multiplier_sq_le_of_two_le_clock
#print axioms successor_multiplier_eq
#print axioms successor_multiplier_bound
#print axioms phase_factor_product
#print axioms cycle_successor_bound_real
#print axioms cycle_successor_bound

end CollatzConjecture.SuccessorPacking
