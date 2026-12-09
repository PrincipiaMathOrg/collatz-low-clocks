import Collatz.Community.Ledger.SingleWindowSigns
import Collatz.Community.Ledger.PrimitiveCycleReduction
import Collatz.Community.Ledger.GeneralMatchingCycles

/-! Actual primitive integral cycles force both signed deviations at each proper balanced odd-clock window length. -/


namespace CollatzConjecture.SingleWindowCycles

open BinaryAlphabet
open Fin.CommRing
open scoped BigOperators

def shift (w : List ℕ) (h : ℕ) (i : Fin w.length) : Fin w.length :=
  ((finRotate w.length : Fin w.length → Fin w.length)^[h]) i

def window (w : List ℕ) (h : ℕ) (i : Fin w.length) : ℕ :=
  ∑ j ∈ Finset.range h, phaseExponent w (shift w j i)

@[simp] theorem shift_zero (w : List ℕ) (i : Fin w.length) : shift w 0 i = i := rfl

theorem shift_succ (w : List ℕ) (h : ℕ) (i : Fin w.length) :
    shift w (h + 1) i = shift w h ((finRotate w.length) i) := by
  simp only [shift, Function.iterate_succ_apply]

theorem shift_succ' (w : List ℕ) (h : ℕ) (i : Fin w.length) :
    shift w (h + 1) i = (finRotate w.length) (shift w h i) := by
  simp only [shift, Function.iterate_succ_apply']

theorem shift_comm_next (w : List ℕ) (h : ℕ) (i : Fin w.length) :
    (finRotate w.length) (shift w h i) =
      shift w h ((finRotate w.length) i) := by
  rw [← shift_succ', shift_succ]

theorem shift_bijective (w : List ℕ) (h : ℕ) : Function.Bijective (shift w h) :=
  ⟨(finRotate w.length).injective.iterate h, (finRotate w.length).surjective.iterate h⟩

noncomputable def shiftEquiv (w : List ℕ) (h : ℕ) : Equiv.Perm (Fin w.length) :=
  Equiv.ofBijective (shift w h) (shift_bijective w h)

@[simp] theorem shiftEquiv_apply (w : List ℕ) (h : ℕ) (i : Fin w.length) :
    shiftEquiv w h i = shift w h i := rfl

theorem shift_eq_add (w : List ℕ) [NeZero w.length] (h : ℕ) (i : Fin w.length) :
    shift w h i = i + (h : Fin w.length) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [shift_succ', ih, finRotate_apply, Nat.cast_succ]
    simp only [add_assoc]

theorem shift_ne (w : List ℕ) (h : ℕ) (hpos : 0 < h) (hlt : h < w.length)
    (i : Fin w.length) : shift w h i ≠ i := by
  let : NeZero w.length := ⟨by omega⟩
  intro he
  have he' : i + (h : Fin w.length) = i + 0 := by
    simpa only [shift_eq_add, add_zero] using he
  have hc : (h : Fin w.length) = 0 := add_left_cancel he'
  have hv : h % w.length = 0 := by simpa using congrArg Fin.val hc
  rw [Nat.mod_eq_of_lt hlt] at hv
  omega

theorem next_transitive (w : List ℕ) (i j : Fin w.length) :
    ∃ t : ℕ, ((finRotate w.length : Fin w.length → Fin w.length)^[t]) i = j := by
  let : NeZero w.length := ⟨by have := i.isLt; omega⟩
  refine ⟨(j - i).val, ?_⟩
  change shift w (j - i).val i = j
  rw [shift_eq_add, Fin.cast_val_eq_self]
  abel

theorem sum_shift {M : Type*} [AddCommMonoid M]
    (w : List ℕ) (h : ℕ) (f : Fin w.length → M) :
    ∑ i, f (shift w h i) = ∑ i, f i := by
  exact Equiv.sum_comp (shiftEquiv w h) f

theorem prod_shift {M : Type*} [CommMonoid M]
    (w : List ℕ) (h : ℕ) (f : Fin w.length → M) :
    ∏ i, f (shift w h i) = ∏ i, f i := by
  exact Equiv.prod_comp (shiftEquiv w h) f

@[simp] theorem window_zero (w : List ℕ) (i : Fin w.length) : window w 0 i = 0 := by
  simp [window]

theorem window_succ (w : List ℕ) (h : ℕ) (i : Fin w.length) :
    window w (h + 1) i = window w h i + phaseExponent w (shift w h i) := by
  simp only [window, Finset.sum_range_succ]

theorem window_next_balance (w : List ℕ) (h : ℕ) (i : Fin w.length) :
    window w h ((finRotate w.length) i) + phaseExponent w i =
      window w h i + phaseExponent w (shift w h i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [window_succ, window_succ, shift_succ]
    omega

theorem sum_window (w : List ℕ) (h : ℕ) :
    ∑ i : Fin w.length, window w h i = h * w.sum := by
  simp only [window]
  rw [Finset.sum_comm]
  simp_rw [sum_shift, MatchingBlocks.sum_phaseExponent]
  simp

theorem phase_odd (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (i : Fin w.length) :
    Odd (phaseHeight w i) := by
  have hn := PrimitiveCycleReduction.phaseHeight_not_even w hpos hd hi i
  rw [Nat.even_iff] at hn
  apply Nat.odd_iff.mpr
  have hrem := Nat.mod_lt (phaseHeight w i) (by decide : 0 < 2)
  omega

theorem actual_edge (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (i : Fin w.length) :
    2 ^ phaseExponent w i * phaseHeight w ((finRotate w.length) i) =
      3 * phaseHeight w i + 1 := by
  simpa only [hi] using phaseHeight_edge w hd i

theorem phase_shift_ne (w : List ℕ) (h : ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hp : PrimitiveRotations w) (hhpos : 0 < h) (hhlt : h < w.length)
    (i : Fin w.length) :
    phaseHeight w (shift w h i) ≠ phaseHeight w i := by
  intro he
  exact shift_ne w h hhpos hhlt i (phaseHeight_injective w hd hpos hp he)

#print axioms next_transitive
#print axioms shift_bijective
#print axioms shift_ne
#print axioms window_next_balance
#print axioms sum_window
#print axioms phase_odd
#print axioms actual_edge
#print axioms phase_shift_ne

end CollatzConjecture.SingleWindowCycles



namespace CollatzConjecture.SingleWindowCycles

open BinaryAlphabet SingleWindowSigns
open scoped BigOperators

/-- Every proper balanced odd-clock window in an actual primitive integer cycle
has deviations of at least three in both directions. -/
theorem primitive_integral_balanced_window (w : List ℕ) (h q : ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hp : PrimitiveRotations w)
    (hhpos : 0 < h) (hhlt : h < w.length)
    (hbalance : w.length * q = h * w.sum) :
    (∃ i : Fin w.length, q + 3 ≤ window w h i) ∧
      ∃ i : Fin w.length, window w h i + 3 ≤ q := by
  classical
  let : Nonempty (Fin w.length) := ⟨⟨0, by omega⟩⟩
  let x := phaseHeight w
  let P : Fin w.length → ℕ := fun i => window w h i - q
  let Q : Fin w.length → ℕ := fun i => q - window w h i
  let A : Fin w.length → ℕ := fun i => 2 ^ P i * x (shift w h i)
  let B : Fin w.length → ℕ := fun i => 2 ^ Q i * x i
  let Z : Fin w.length → ℤ := fun i =>
    (2 : ℤ) ^ P i * x (shift w h i) - 2 ^ Q i * x i
  have hPQ (i : Fin w.length) : P i = 0 ∨ Q i = 0 := by
    dsimp [P, Q]
    omega
  have hodd (i : Fin w.length) : Odd (x i) := phase_odd w hpos hd hi i
  have hxne (i : Fin w.length) : x i ≠ x (shift w h i) :=
    (phase_shift_ne w h hpos hd hp hhpos hhlt i).symm
  have hAB (i : Fin w.length) : A i ≠ B i :=
    normalized_products_ne (hodd i) (hodd (shift w h i)) (hxne i) (hPQ i)
  have hZne (i : Fin w.length) : Z i ≠ 0 :=
    normalized_difference_ne_zero (hodd i) (hodd (shift w h i)) (hxne i) (hPQ i)
  have hsum : (∑ i : Fin w.length, window w h i) =
      Fintype.card (Fin w.length) * q := by
    rw [sum_window, Fintype.card_fin]
    exact hbalance.symm
  have hsides : (∑ i, P i) = ∑ i, Q i := complementary_sums (window w h) q hsum
  have hprod : (∏ i, A i) = ∏ i, B i := by
    simpa only [A, B, shiftEquiv_apply] using
      product_balance x P Q (shiftEquiv w h) hsides
  have hA (i : Fin w.length) : 0 < A i :=
    Nat.mul_pos (by positivity) (phaseHeight_pos w hd (shift w h i))
  have hB (i : Fin w.length) : 0 < B i :=
    Nat.mul_pos (by positivity) (phaseHeight_pos w hd i)
  obtain ⟨⟨i, hiorder⟩, ⟨j, hjorder⟩⟩ :=
    exists_both_orders_of_prod_eq A B hA hB hAB hprod
  have hpositive : ∃ i, 0 < Z i := by
    refine ⟨i, ?_⟩
    have hh : (B i : ℤ) < (A i : ℤ) := by exact_mod_cast hiorder
    dsimp [A, B] at hh
    exact sub_pos.mpr hh
  have hnegative : ∃ i, Z i < 0 := by
    refine ⟨j, ?_⟩
    have hh : (A j : ℤ) < (B j : ℤ) := by exact_mod_cast hjorder
    dsimp [A, B] at hh
    exact sub_neg.mpr hh
  have hedge (i : Fin w.length) :
      (2 : ℤ) ^ phaseExponent w i * (x ((finRotate w.length) i) : ℤ) =
        3 * x i + 1 := by
    exact_mod_cast actual_edge w hd hi i
  have hrec (i : Fin w.length) : ∃ e : ℕ, 0 < e ∧
      (2 : ℤ) ^ e * Z ((finRotate w.length) i) =
        3 * Z i + ((2 : ℤ) ^ P i - 2 ^ Q i) := by
    have hy : (2 : ℤ) ^ phaseExponent w (shift w h i) *
        (x (shift w h ((finRotate w.length) i)) : ℤ) =
          3 * x (shift w h i) + 1 := by
      simpa only [shift_comm_next] using hedge (shift w h i)
    exact normalized_recurrence_of_window
      (MatchingBlocks.phaseExponent_pos w hpos i)
      (MatchingBlocks.phaseExponent_pos w hpos (shift w h i))
      (window_next_balance w h i) (hedge i) hy
  obtain ⟨⟨i, hipos, hinext⟩, ⟨j, hjneg, hjnext⟩⟩ :=
    exists_both_sign_changes (finRotate w.length) (next_transitive w)
      Z hZne hpositive hnegative
  obtain ⟨ei, hei, hri⟩ := hrec i
  obtain ⟨ej, hej, hrj⟩ := hrec j
  have hri' : (2 : ℤ) ^ ei * Z ((finRotate w.length) i) =
      3 * Z i + 2 ^ P i - 2 ^ Q i := by linear_combination hri
  have hrj' : (2 : ℤ) ^ ej * Z ((finRotate w.length) j) =
      3 * Z j + 2 ^ P j - 2 ^ Q j := by linear_combination hrj
  have hminus := (positive_to_negative hei (hPQ i) hri' hipos hinext).2.1
  have hplus := (negative_to_positive hej (hPQ j) hrj' hjneg hjnext).2.1
  dsimp [P, Q] at hminus hplus
  exact ⟨⟨j, by omega⟩, ⟨i, by omega⟩⟩

/-- Canonical gcd-sized windows have both signed deviations. -/
theorem primitive_integral_noncoprime_windows (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hp : PrimitiveRotations w)
    (hg : 1 < Nat.gcd w.length w.sum) :
    (∃ i : Fin w.length, w.sum / Nat.gcd w.length w.sum + 3 ≤
      window w (w.length / Nat.gcd w.length w.sum) i) ∧
    ∃ i : Fin w.length, window w (w.length / Nat.gcd w.length w.sum) i + 3 ≤
      w.sum / Nat.gcd w.length w.sum := by
  have hw : 0 < w.length := by
    by_contra hn
    have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he, cycleDenominator] at hd
  obtain ⟨hhpos, hhlt, hbalance⟩ := gcd_window_parameters w.length w.sum hw hg
  exact primitive_integral_balanced_window w _ _ hpos hd hi hp hhpos hhlt hbalance

/-- A word with all gcd-sized windows within two of their average is nonintegral. -/
theorem nonintegral_of_balanced_noncoprime_windows (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hp : PrimitiveRotations w) (hg : 1 < Nat.gcd w.length w.sum)
    (hbalanced : ∀ i : Fin w.length,
      window w (w.length / Nat.gcd w.length w.sum) i ≤
        w.sum / Nat.gcd w.length w.sum + 2 ∧
      w.sum / Nat.gcd w.length w.sum ≤
        window w (w.length / Nat.gcd w.length w.sum) i + 2) :
    (cycleRoot w).den ≠ 1 := by
  intro hi
  obtain ⟨⟨i, hplus⟩, _⟩ := primitive_integral_noncoprime_windows w hpos hd hi hp hg
  have hh := (hbalanced i).1
  omega

#print axioms primitive_integral_balanced_window
#print axioms primitive_integral_noncoprime_windows
#print axioms nonintegral_of_balanced_noncoprime_windows

end CollatzConjecture.SingleWindowCycles
