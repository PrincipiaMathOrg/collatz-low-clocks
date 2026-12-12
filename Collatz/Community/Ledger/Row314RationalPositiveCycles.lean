import Collatz.Community.Ledger.Row314RationalLoopPowers

namespace CollatzConjecture.Row314RationalPositiveCycles

open Function
open Row314BatchRationalReturns (Returns)
open private count_append from Collatz.Community.Ledger.Row314RationalLoopPowers

private theorem growth (d x : ℤ) (hd : 0<d) (n : ℕ) :
    (3:ℤ)^(shortcutRationalOddCount d n x)*x ≤
      (2:ℤ)^n*(shortcutRationalNumeratorStep d)^[n] x := by
  induction n generalizing x with
  | zero => simp [shortcutRationalOddCount]
  | succ n ih =>
    let y := shortcutRationalNumeratorStep d x
    let bit : ℕ := if x%2=0 then 0 else 1
    let rest := shortcutRationalOddCount d n y
    have step : (3:ℤ)^bit*x≤2*y := by
      dsimp [bit,y,shortcutRationalNumeratorStep]
      split_ifs <;> norm_num <;> omega
    change (3:ℤ)^(bit+rest)*x ≤ _
    rw [iterate_succ_apply,pow_add,pow_succ]
    calc
      (3:ℤ)^bit*3^rest*x = 3^rest*(3^bit*x) := by ring
      _ ≤ 3^rest*(2*y) := mul_le_mul_of_nonneg_left step (by positivity)
      _ = 2*(3^rest*y) := by ring
      _ ≤ 2*(2^n*(shortcutRationalNumeratorStep d)^[n] y) :=
        mul_le_mul_of_nonneg_left (ih y) (by decide)
      _ = 2^n*2*(shortcutRationalNumeratorStep d)^[n] y := by ring

private theorem three_odd (o : ℕ) : (3:ℕ)^o%2=1 := by
  induction o with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

/-- A nonempty cycle of positive rational numerators is strictly contracting
    in its affine coefficient. No oddness premise on the denominator is needed. -/
theorem periodic {d b : ℤ} {p : ℕ} (hd : 0<d) (hb : 0<b) (hp : 0<p)
    (back : (shortcutRationalNumeratorStep d)^[p] b=b) :
    (3:ℕ)^shortcutRationalOddCount d p b < 2^p := by
  have bound := growth d b hd p
  rw [back] at bound
  have le : (3:ℕ)^shortcutRationalOddCount d p b≤2^p :=
    by exact_mod_cast (le_of_mul_le_mul_right bound hb)
  have even : (2:ℕ)^p%2=0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ]; omega
  have odd := three_odd (shortcutRationalOddCount d p b)
  omega

/-- An eventual cycle suffices once the entry value is positive, including
    when the original signed numerator is negative. -/
theorem eventual {d a : ℤ} {j p o : ℕ} (hd : 0<d)
    (entry : 0<(shortcutRationalNumeratorStep d)^[j] a) (hp : 0<p)
    (loop : Returns d a j p o) : (3:ℕ)^o<2^p := by
  obtain ⟨revisit,count⟩ := loop
  have back : (shortcutRationalNumeratorStep d)^[p] ((shortcutRationalNumeratorStep d)^[j] a)=
      (shortcutRationalNumeratorStep d)^[j] a := by
    rw [← iterate_add_apply,add_comm,revisit]
  have odds : shortcutRationalOddCount d p ((shortcutRationalNumeratorStep d)^[j] a)=o := by
    rw [count_append] at count
    omega
  simpa only [odds] using periodic hd entry hp back

/-- Every positive start at a positive denominator stays positive. -/
theorem iterate_positive {d a : ℤ} (hd : 0<d) (ha : 0<a) (j : ℕ) :
    0<(shortcutRationalNumeratorStep d)^[j] a := by
  induction j generalizing a with
  | zero => exact ha
  | succ j ih =>
    rw [iterate_succ_apply]
    apply ih
    unfold shortcutRationalNumeratorStep
    split_ifs <;> omega

theorem of_positive_start {d a : ℤ} {j p o : ℕ} (hd : 0<d) (ha : 0<a)
    (hp : 0<p) (loop : Returns d a j p o) : (3:ℕ)^o<2^p :=
  eventual hd (iterate_positive hd ha j) hp loop

#print axioms periodic
#print axioms eventual
#print axioms iterate_positive
#print axioms of_positive_start
end CollatzConjecture.Row314RationalPositiveCycles
