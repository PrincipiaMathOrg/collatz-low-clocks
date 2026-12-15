/-!
163 -> 118 terminal transfer identity (n-c76aee7323).

Standalone arithmetic core, no imports.  For affine forms
`C k = 288163 + 288000 * k` (163 mod 288) and
`D k = 81046 + 81000 * k` (118 mod 288), five shortcut steps take
`C k` exactly to `D k`, and three further steps reach the common
terminal form `91178 + 91125 * k`.  The same holds on the upper arm:
five steps take `9 * C k - 1` to `9 * D k - 1`, three more to
`273530 + 273375 * k`.  Slope ratio `81000 / 288000 = 9 / 32`, so a
118-payment rate below 383248 prices 163 below the needed 107789
(`rate_transfer`).

This certifies the transfer only: generic 118 is goal-isolated under
unit9 self-payment (n-c76aee7323), so no class is closed and no
callback is discharged by this file alone.
-/

namespace HeightTwoTransfer163To118

/-- Shortcut Collatz step. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def C (k : Nat) : Nat := 288163 + 288000 * k

def D (k : Nat) : Nat := 81046 + 81000 * k

theorem c_residue : C 0 % 288 = 163 := by decide

theorem d_residue : D 0 % 288 = 118 := by decide

theorem slope_ratio : 81000 * 32 = 288000 * 9 := by decide

/-- A 118 rate `r < 383248`, scaled by the slope ratio `9 / 32`,
is below the needed 163 rate 107789. -/
theorem rate_transfer (r : Nat) (hr : r < 383248) :
    9 * r < 32 * 107789 := by omega

private theorem step_c1 (k : Nat) :
    T (288163 + 288000 * k) = 432245 + 432000 * k := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_c2 (k : Nat) :
    T (432245 + 432000 * k) = 648368 + 648000 * k := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_c3 (k : Nat) :
    T (648368 + 648000 * k) = 324184 + 324000 * k := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_c4 (k : Nat) :
    T (324184 + 324000 * k) = 162092 + 162000 * k := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_c5 (k : Nat) :
    T (162092 + 162000 * k) = 81046 + 81000 * k := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_d1 (k : Nat) :
    T (81046 + 81000 * k) = 40523 + 40500 * k := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_d2 (k : Nat) :
    T (40523 + 40500 * k) = 60785 + 60750 * k := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_d3 (k : Nat) :
    T (60785 + 60750 * k) = 91178 + 91125 * k := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_u1 (k : Nat) :
    T (2593466 + 2592000 * k) = 1296733 + 1296000 * k := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_u2 (k : Nat) :
    T (1296733 + 1296000 * k) = 1945100 + 1944000 * k := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_u3 (k : Nat) :
    T (1945100 + 1944000 * k) = 972550 + 972000 * k := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_u4 (k : Nat) :
    T (972550 + 972000 * k) = 486275 + 486000 * k := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_u5 (k : Nat) :
    T (486275 + 486000 * k) = 729413 + 729000 * k := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_v1 (k : Nat) :
    T (729413 + 729000 * k) = 1094120 + 1093500 * k := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_v2 (k : Nat) :
    T (1094120 + 1093500 * k) = 547060 + 546750 * k := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_v3 (k : Nat) :
    T (547060 + 546750 * k) = 273530 + 273375 * k := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega


/-- Five shortcut steps take `C k` exactly to `D k`. -/
theorem iter_five_C (k : Nat) : iter 5 (C k) = D k := by
  show T (T (T (T (T (C k))))) = D k
  unfold C D
  rw [step_c1, step_c2, step_c3, step_c4, step_c5]

/-- Three shortcut steps take `D k` to the common terminal form. -/
theorem iter_three_D (k : Nat) : iter 3 (D k) = 91178 + 91125 * k := by
  show T (T (T (D k))) = 91178 + 91125 * k
  unfold D
  rw [step_d1, step_d2, step_d3]

/-- Eight shortcut steps take `C k` to the same terminal form. -/
theorem iter_eight_C (k : Nat) : iter 8 (C k) = 91178 + 91125 * k := by
  have h5 : iter 8 (C k) = iter 3 (iter 5 (C k)) := rfl
  rw [h5, iter_five_C, iter_three_D]

/-- Five shortcut steps take the upper arm `9 * C k - 1` to `9 * D k - 1`. -/
theorem iter_five_upper_C (k : Nat) :
    iter 5 (9 * C k - 1) = 9 * D k - 1 := by
  have hC : 9 * C k - 1 = 2593466 + 2592000 * k := by unfold C; omega
  have hD : 9 * D k - 1 = 729413 + 729000 * k := by unfold D; omega
  rw [hC, hD]
  show T (T (T (T (T (2593466 + 2592000 * k))))) = 729413 + 729000 * k
  rw [step_u1, step_u2, step_u3, step_u4, step_u5]

/-- Three shortcut steps take `9 * D k - 1` to the common upper terminal. -/
theorem iter_three_upper_D (k : Nat) :
    iter 3 (9 * D k - 1) = 273530 + 273375 * k := by
  have hD : 9 * D k - 1 = 729413 + 729000 * k := by unfold D; omega
  rw [hD]
  show T (T (T (729413 + 729000 * k))) = 273530 + 273375 * k
  rw [step_v1, step_v2, step_v3]

/-- Eight shortcut steps take `9 * C k - 1` to the same upper terminal. -/
theorem iter_eight_upper_C (k : Nat) :
    iter 8 (9 * C k - 1) = 273530 + 273375 * k := by
  have h5 : iter 8 (9 * C k - 1) = iter 3 (iter 5 (9 * C k - 1)) := rfl
  rw [h5, iter_five_upper_C, iter_three_upper_D]

/-- The transfer identity packaged: both arms of `C` and `D` reach
identical terminal affine forms. -/
theorem transfer (k : Nat) :
    iter 8 (C k) = iter 3 (D k) ∧
    iter 8 (9 * C k - 1) = iter 3 (9 * D k - 1) := by
  rw [iter_eight_C, iter_three_D, iter_eight_upper_C, iter_three_upper_D]
  exact ⟨rfl, rfl⟩

end HeightTwoTransfer163To118

#print axioms HeightTwoTransfer163To118.transfer
#print axioms HeightTwoTransfer163To118.rate_transfer
