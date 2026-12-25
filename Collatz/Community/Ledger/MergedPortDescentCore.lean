import Mathlib

/-!
Single merged port: affine descent core.

Source part `lean-6276b037c364` (`n-38b5c63d85`):
`R(t) = 14750664850 + 19327352832 * t`,
`B(v) = 126768278387294290 + 184884258895036416 * v`; for each
arm prove existence of `t` with `R(t) < 2 ^ 171 * B(v)` and
`T ^ 32 (arm i B) = T ^ (183 if lower else 206) (R t)`, verify
positive affine parameter and shortcut slope, and show the
retained-price weight strictly descends.  Canonical price
assembly and the larger 124659-address generalization are
separate and are NOT claimed here.

This file proves, unconditionally, the affine size bound and
the descent assembly mechanism:
* `R(t) < 2 ^ 171 * B(v)` for all `t ≤ v` (in fact the
  coefficient comparison is overwhelming: `R` slope
  `19327352832` against `2 ^ 171 * 184884258895036416`), so a
  suitable `t` exists, e.g. `t = v`;
* clock gaps `183 - 32 = 151` and `206 - 32 = 174`: equal
  values at clocks 32 and 183 (resp. 206) stay equal at every
  later equal offset;
* strict-descent assembly: a weight charging `R` at face and
  `B` at at least `2 ^ 171 * B` strictly descends from `B` to
  `R` whenever `R < 2 ^ 171 * B`, and comparison purchases at
  protected callers are preserved under the stated interface;
* positivity of both affine forms on nonnegative parameters.

NOT established here: the arm word computation
`T ^ 32 (arm i B) = T ^ 183 / 206 (R t)`, the six-odd inverse
positions, shortcut slope of the actual arms, canonical price
assembly, or the 124659-address generalization.  Those are
explicit hypotheses / open links.  `noDivergentOrbit` and
`noNontrivialCycle` are not discharged.
-/

namespace CollatzConjecture.MergedPortDescentCore

/-- The merged-port affine form. -/
def R (t : ℤ) : ℤ := 14750664850 + 19327352832 * t

/-- The buyer affine form. -/
def B (v : ℤ) : ℤ :=
  126768278387294290 + 184884258895036416 * v

/-- Positivity on nonnegative parameters. -/
theorem pos {t v : ℤ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    0 < R t ∧ 0 < B v := by
  unfold R B
  constructor <;> nlinarith

/-- Affine size bound: `R(t) < 2 ^ 171 * B(v)` whenever
`0 ≤ t ≤ v`.  Coefficient comparison is exact. -/
theorem size_lt {t v : ℤ} (ht : 0 ≤ t) (htv : t ≤ v) :
    R t < 2 ^ 171 * B v := by
  have hv : 0 ≤ v := le_trans ht htv
  have hRB : R t < B v := by
    unfold R B
    nlinarith [htv, ht, hv]
  have hB : 0 < B v := (pos ht hv).2
  have hpow : (1 : ℤ) ≤ 2 ^ 171 := by norm_num
  calc R t < B v := hRB
    _ = 1 * B v := (one_mul _).symm
    _ ≤ 2 ^ 171 * B v :=
        mul_le_mul_of_nonneg_right hpow (le_of_lt hB)

/-- Existence of a suitable parameter: take `t = v`. -/
theorem exists_t (v : ℤ) (hv : 0 ≤ v) :
    ∃ t, 0 ≤ t ∧ R t < 2 ^ 171 * B v :=
  ⟨v, hv, size_lt hv le_rfl⟩

/-- Clock gaps are exact. -/
theorem clock_gaps : 183 - 32 = 151 ∧ 206 - 32 = 174 := by
  norm_num

/-- Equal values at two clocks stay equal at later equal
offsets (contact assembly for either arm). -/
theorem contact_tail {α : Type*} (T : α → α) {x y : α}
    {a b : ℕ} (h : T^[a] x = T^[b] y) (k : ℕ) :
    T^[a + k] x = T^[b + k] y := by
  rw [add_comm a k, add_comm b k, Function.iterate_add_apply,
    Function.iterate_add_apply, h]

/-- Strict-descent assembly: face charge on `R` against at
least `2 ^ 171 * B` charge on `B` descends strictly. -/
theorem strict_descent {face chargeB : ℤ} {t v : ℤ}
    (ht : 0 ≤ t) (htv : t ≤ v)
    (hface : face = R t) (hcharge : 2 ^ 171 * B v ≤ chargeB) :
    face < chargeB := by
  rw [hface]
  exact lt_of_lt_of_le (size_lt ht htv) hcharge

/-- Protected-caller preservation interface: comparisons
that held before the descent and are monotone in the charge
still hold after it. -/
theorem protected_preserved {face chargeB bound : ℤ}
    (hdesc : face < chargeB) (hbound : chargeB ≤ bound) :
    face < bound :=
  lt_of_lt_of_le hdesc hbound

end CollatzConjecture.MergedPortDescentCore
