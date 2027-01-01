import Collatz.Community.Ledger.Row314AffineWordReplay

/-!
# Twenty-eight row-independent returns of the pair `(X, 81 * X - 283)`

For the odd runs 33, 35, …, 65 of `Row314Raw53Original6696.guards` the two original heads at the row
clock are `X` and `81 * X - 283` (that identity is not proved in this file).  Below such a row a
return depends only on `X`.  Each entry `(d, r, a, b, crossed)` stands for the class
`X = r + 2 ^ d * k` and the donor `D = a + b * k`.

`selected`: for every listed entry and every natural `k`, `D % 9 = 1`, `283 ≤ 81 * X`, `1 ≤ 9 * D`,
and the `d`-step images of `X` and `81 * X - 283` under the original `shortcutStep` are
`(D, 9 * D - 1)`, exchanged exactly on the crossed entries.

Each line is two applications of `Row314AffineWordReplay.sound`; the table is checked by `decide`.
-/

namespace CollatzConjecture.Row314RawSourceUniversal

open Row314AffineWordReplay (run sound)

/-- Depth, residue, donor constant, donor slope, orientation. -/
structure Entry where
  d : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
  crossed : Bool
deriving DecidableEq

def entries : List Entry := [
  ⟨12,2869,19,27,false⟩,
  ⟨14,5521,82,243,false⟩,
  ⟨14,8107,361,729,true⟩,
  ⟨15,7405,55,243,false⟩,
  ⟨15,10963,244,729,false⟩,
  ⟨15,14199,316,729,false⟩,
  ⟨15,15787,1054,2187,true⟩,
  ⟨15,17835,397,729,true⟩,
  ⟨15,19531,145,243,false⟩,
  ⟨15,20267,451,729,false⟩,
  ⟨15,24395,181,243,false⟩,
  ⟨16,8187,820,6561,true⟩,
  ⟨16,10815,361,2187,false⟩,
  ⟨16,12219,136,729,false⟩,
  ⟨16,12363,46,243,false⟩,
  ⟨16,12971,433,2187,false⟩,
  ⟨16,17883,199,729,false⟩,
  ⟨16,22568,28,81,false⟩,
  ⟨16,24299,811,2187,false⟩,
  ⟨16,26928,100,243,false⟩,
  ⟨16,33195,1108,2187,true⟩,
  ⟨16,38123,3817,6561,true⟩,
  ⟨16,53675,5374,6561,true⟩,
  ⟨16,53695,1792,2187,true⟩,
  ⟨16,57515,640,729,true⟩,
  ⟨16,57523,640,729,false⟩,
  ⟨16,59899,1999,2187,false⟩,
  ⟨16,59947,667,729,false⟩
]

/-- The class of the lower head. -/
def X (q : Entry) (k : ℕ) : ℕ := q.r + 2 ^ q.d * k

/-- The donor. -/
def D (q : Entry) (k : ℕ) : ℕ := q.a + q.b * k

/-- Constant and slope of the `d`-step image of `X`. -/
def lower (q : Entry) : ℕ × ℕ := if q.crossed then (9 * q.a - 1, 9 * q.b) else (q.a, q.b)

/-- Constant and slope of the `d`-step image of `81 * X - 283`. -/
def upper (q : Entry) : ℕ × ℕ := if q.crossed then (q.a, q.b) else (9 * q.a - 1, 9 * q.b)

/-- The finite conditions on one entry. -/
def Good (q : Entry) : Prop :=
  283 ≤ 81 * q.r ∧ q.a % 9 = 1 ∧ q.b % 9 = 0 ∧
    run q.d q.r (2 ^ q.d) = some (lower q) ∧
    run q.d (81 * q.r - 283) (81 * 2 ^ q.d) = some (upper q)

instance (q : Entry) : Decidable (Good q) := by unfold Good; infer_instance

theorem entries_length : entries.length = 28 := rfl

theorem checked : ∀ q ∈ entries, Good q := by decide +kernel

/-- Every listed entry is a return for every natural `k`. -/
theorem selected (q : Entry) (hq : q ∈ entries) (k : ℕ) :
    D q k % 9 = 1 ∧ 283 ≤ 81 * X q k ∧ 1 ≤ 9 * D q k ∧
      (shortcutStep^[q.d] (X q k), shortcutStep^[q.d] (81 * X q k - 283)) =
        if q.crossed then (9 * D q k - 1, D q k) else (D q k, 9 * D q k - 1) := by
  obtain ⟨positive, base, slope, low, up⟩ := checked q hq
  have lowRun := sound q.d q.r (2 ^ q.d) (lower q).1 (lower q).2 low k
  have upRun := sound q.d (81 * q.r - 283) (81 * 2 ^ q.d) (upper q).1 (upper q).2 up k
  have expand : 81 * (q.r + 2 ^ q.d * k) = 81 * q.r + 81 * 2 ^ q.d * k := by ring
  have argument : 81 * X q k - 283 = 81 * q.r - 283 + 81 * 2 ^ q.d * k := by
    unfold X
    rw [expand]
    exact Nat.sub_add_comm positive
  obtain ⟨c, multiple⟩ : 9 ∣ q.b := Nat.dvd_of_mod_eq_zero slope
  have nine : D q k % 9 = 1 := by
    unfold D
    rw [multiple, Nat.mul_assoc]
    omega
  have spread : 9 * (q.a + q.b * k) = 9 * q.a + 9 * q.b * k := by ring
  have donor : 9 * q.a - 1 + 9 * q.b * k = 9 * D q k - 1 := by
    unfold D
    rw [spread]
    omega
  refine ⟨nine, ?_, by omega, ?_⟩
  · unfold X
    exact Nat.le_trans positive (Nat.mul_le_mul_left 81 (Nat.le_add_right _ _))
  · rw [argument, upRun]
    unfold X
    rw [lowRun]
    cases side : q.crossed
    · simp only [lower, upper, side, Bool.false_eq_true, ↓reduceIte, donor]
      rfl
    · simp only [lower, upper, side, ↓reduceIte, donor]
      rfl

/-! ## Control and altered endpoint -/

/-- The first entry: `X = 2869 + 4096 * k`, `D = 19 + 27 * k`, twelve steps, straight. -/
theorem control (k : ℕ) :
    shortcutStep^[12] (2869 + 4096 * k) = 19 + 27 * k ∧
      shortcutStep^[12] (81 * (2869 + 4096 * k) - 283) = 9 * (19 + 27 * k) - 1 := by
  have h := (selected ⟨12,2869,19,27,false⟩ (by decide) k).2.2.2
  simp only [X, D, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Nat.reducePow] at h
  exact h

/-- With the upper endpoint `9 * D + 1` the control is false already at `k = 0`. -/
theorem altered_endpoint_fails : shortcutStep^[12] (81 * 2869 - 283) ≠ 9 * 19 + 1 := by
  have h := (control 0).2
  norm_num at h ⊢
  rw [h]
  decide

/-- The table check rejects the same alteration. -/
theorem altered_check_fails :
    run 12 (81 * 2869 - 283) (81 * 2 ^ 12) ≠ some (9 * 19 + 1, 9 * 27) := by decide

#print axioms selected
#print axioms checked
#print axioms control
#print axioms altered_endpoint_fails
#print axioms altered_check_fails
#print axioms entries_length

end CollatzConjecture.Row314RawSourceUniversal
