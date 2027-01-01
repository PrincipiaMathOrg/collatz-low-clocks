import Mathlib
import Collatz.Community.Ledger.CapXMonotonicity

/-!
# bin44 `cap_x` boundary values (abstract finite)

Exact DIO10/h32 `cap_x` formula: `caps[j] = o`,
`caps[m+1] = floor(271*caps[m]/100) + 79` for `m = j..45`;
`capX j o` is the max of `caps[46]` and, for each `m = j..45`,
`82 + floor(271*u_m/100)` where `u` starts at
`max caps[m] (floor(271*caps[m]/100)+6) 6` and iterates
`u := floor((271u+99)/100) + 2i` for `i = m..45`.

Finite boundary values are proved by kernel `decide`
(no `native_decide`); monotonicity in `o` is proved, giving
`Omin22(44) = 52`, `Omin23(44) = 218`, `Omin21(44) = 0` in
threshold form. Abstract only: no DIO/C++ instantiation claim,
bin44 is not closed.
-/

namespace CapXBin44Boundary

open CapXMonotonicity

/-- Auxiliary run: iterate `u := floor((271u+99)/100) + 2i`
for `i = i₀, i₀+1, …, i₀+k-1`. -/
def auxRun : ℕ → ℕ → ℕ → ℕ
  | _, 0, u => u
  | i, k + 1, u => auxRun (i + 1) k ((271 * u + 99) / 100 + 2 * i)

/-- One auxiliary term at index `m` for start `caps[j] = o`. -/
def term (j o m : ℕ) : ℕ :=
  let Om := stepA^[m - j] o
  let u₀ := max Om (max (271 * Om / 100 + 6) 6)
  82 + 271 * auxRun m (46 - m) u₀ / 100

/-- The exact `cap_x` value. -/
def capX (j o : ℕ) : ℕ :=
  max (stepA^[46 - j] o)
    (listMax ((List.range (46 - j)).map fun t => term j o (j + t)))

theorem auxRun_mono (i k : ℕ) : Monotone (auxRun i k) := by
  induction k generalizing i with
  | zero => exact monotone_id
  | succ k ih =>
      intro x y hxy
      simp only [auxRun]
      apply ih
      exact Nat.add_le_add_right
        (Nat.div_le_div_right
          (Nat.add_le_add_right (Nat.mul_le_mul_left 271 hxy) 99)) (2 * i)

theorem term_mono (j m : ℕ) : Monotone fun o => term j o m := by
  intro x y hxy
  unfold term
  have hOm : stepA^[m - j] x ≤ stepA^[m - j] y :=
    stepA_iterate_mono (m - j) hxy
  have hu : max (stepA^[m - j] x) (max (271 * stepA^[m - j] x / 100 + 6) 6)
      ≤ max (stepA^[m - j] y) (max (271 * stepA^[m - j] y / 100 + 6) 6) :=
    max_le_max hOm (max_le_max
      (Nat.add_le_add_right
        (Nat.div_le_div_right (Nat.mul_le_mul_left 271 hOm)) 6)
      (le_refl 6))
  exact Nat.add_le_add_left
    (Nat.div_le_div_right
      (Nat.mul_le_mul_left 271 (auxRun_mono m (46 - m) hu))) 82

theorem capX_mono (j : ℕ) : Monotone (capX j) := by
  intro x y hxy
  unfold capX
  exact max_le_max (stepA_iterate_mono (46 - j) hxy)
    (listMax_map_mono (List.range (46 - j))
      (fun t => term_mono j (j + t)) hxy)

/-- Finite boundary values, kernel-checked by `decide`. -/
theorem capX_22_51 : capX 22 51 = 17551084630832 := by decide
theorem capX_22_52 : capX 22 52 = 17678431219863 := by decide
theorem capX_23_217 : capX 23 217 = 17551084630832 := by decide
theorem capX_23_218 : capX 23 218 = 17595786315087 := by decide
theorem capX_21_0 : capX 21 0 = 22620297653420 := by decide

theorem two_pow_44 : 2 ^ 44 = 17592186044416 := by norm_num

/-- `Omin22(44) = 52` in threshold form. -/
theorem omin22 {o : ℕ} : 2 ^ 44 ≤ capX 22 o ↔ 52 ≤ o := by
  constructor
  · intro h
    by_contra ho
    push_neg at ho
    have hle : capX 22 o ≤ capX 22 51 := capX_mono 22 (by omega)
    rw [capX_22_51, two_pow_44] at *
    omega
  · intro ho
    have hle : capX 22 52 ≤ capX 22 o := capX_mono 22 ho
    rw [capX_22_52, two_pow_44] at *
    omega

/-- `Omin23(44) = 218` in threshold form. -/
theorem omin23 {o : ℕ} : 2 ^ 44 ≤ capX 23 o ↔ 218 ≤ o := by
  constructor
  · intro h
    by_contra ho
    push_neg at ho
    have hle : capX 23 o ≤ capX 23 217 := capX_mono 23 (by omega)
    rw [capX_23_217, two_pow_44] at *
    omega
  · intro ho
    have hle : capX 23 218 ≤ capX 23 o := capX_mono 23 ho
    rw [capX_23_218, two_pow_44] at *
    omega

/-- `Omin21(44) = 0`: every `o` already reaches `2^44`. -/
theorem omin21 (o : ℕ) : 2 ^ 44 ≤ capX 21 o := by
  have hle : capX 21 0 ≤ capX 21 o := capX_mono 21 (Nat.zero_le o)
  rw [capX_21_0, two_pow_44] at *
  omega

#print axioms capX_22_51
#print axioms omin22
#print axioms omin23
#print axioms omin21

end CapXBin44Boundary
