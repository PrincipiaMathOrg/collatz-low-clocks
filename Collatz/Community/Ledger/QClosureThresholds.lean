import Mathlib

namespace CollatzConjecture
namespace QClosureThresholds

/-- Strong-bound coefficients `c_n`, `n = 0..7`, from the source note. -/
def c : ℕ → ℤ
  | 0 => 64 | 1 => 96 | 2 => 0 | 3 => 96
  | 4 => 240 | 5 => 228 | 6 => 438 | 7 => 753
  | _ => 0

/-- Floor bounds `L_n`, `n = 0..7`. -/
def L : ℕ → ℤ
  | 0 => 64 | 1 => 192 | 2 => 0 | 3 => 96
  | 4 => 192 | 5 => 192 | 6 => 192 | 7 => 192
  | _ => 0

/-- `i_min(n)`, `n = 0..7`. -/
def imin : ℕ → ℕ
  | 0 => 11 | 1 => 9 | 2 => 6 | 3 => 5
  | 4 => 4 | 5 => 2 | 6 => 1 | 7 => 0
  | _ => 0

/-- Table sanity: coefficients and floors at the boundary values used by
the consumer, including the rigid `n = 7` value `c_7 = 753`. -/
theorem tables :
    c 7 = 753 ∧ c 6 = 438 ∧ c 2 = 0 ∧ L 1 = 192 ∧ L 2 = 0 ∧
    imin 0 = 11 ∧ imin 7 = 0 := by decide

/-- `H` preservation of the strong bound: if `Z ≥ c * 2^s` with `s ≥ 1`
and the `H` successor has `2 * Z' = Z`, then `Z' ≥ c * 2^(s-1)`.
The hypothesis `s ≥ 1` is exactly the R1 validity slack. -/
theorem H_preserves {c Z Z' : ℤ} {s : ℕ} (hs : 1 ≤ s)
    (hZ : c * 2 ^ s ≤ Z) (hstep : 2 * Z' = Z) :
    c * 2 ^ (s - 1) ≤ Z' := by
  have hpow : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs]
    rw [pow_succ]
    ring
  have hc : c * 2 ^ s = 2 * (c * 2 ^ (s - 1)) := by rw [hpow]; ring
  linarith

/-- `A` preservation: `Z' = 4Z + 192`, `s' = s + 2`; the strong bound at
the same `c` is preserved whenever `Z ≥ c * 2^s` (the `+192` is slack). -/
theorem A_preserves {c Z Z' : ℤ} {s : ℕ}
    (hZ : c * 2 ^ s ≤ Z) (hstep : Z' = 4 * Z + 192) :
    c * 2 ^ (s + 2) ≤ Z' := by
  have hpow : (2 : ℤ) ^ (s + 2) = 4 * 2 ^ s := by ring
  have hc : c * 2 ^ (s + 2) = 4 * (c * 2 ^ s) := by rw [hpow]; ring
  linarith

/-- `J` preservation given the R3 threshold `Z ≥ 192 + c * 2^s` and the
`J` successor equation `4 * Z' = Z - 192`, `s' = s - 2` (`s ≥ 2`, R1). -/
theorem J_preserves {c Z Z' : ℤ} {s : ℕ} (hs : 2 ≤ s)
    (hZ : 192 + c * 2 ^ s ≤ Z) (hstep : 4 * Z' = Z - 192) :
    c * 2 ^ (s - 2) ≤ Z' := by
  have hpow : (2 : ℤ) ^ s = 4 * 2 ^ (s - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs]
    rw [pow_add]
    norm_num
    ring
  have hc : c * 2 ^ s = 4 * (c * 2 ^ (s - 2)) := by rw [hpow]; ring
  linarith

/-- `I` preservation given the R3 threshold `2Z ≥ 3 * need + 192` and the
`I` successor equation `3 * Z' = 2Z - 192`: then `Z' ≥ need`. -/
theorem I_preserves {need Z Z' : ℤ}
    (hZ : 3 * need + 192 ≤ 2 * Z) (hstep : 3 * Z' = 2 * Z - 192) :
    need ≤ Z' := by linarith

/-- `O` preservation given the R3 threshold `3Z ≥ 2 * need - 192` and the
`O` successor equation `2 * Z' = 3Z + 192`: then `Z' ≥ need`. -/
theorem O_preserves {need Z Z' : ℤ}
    (hZ : 2 * need - 192 ≤ 3 * Z) (hstep : 2 * Z' = 3 * Z + 192) :
    need ≤ Z' := by linarith

/-- Sharpness / obstruction: `Q` alone (floor bound without the strong
bound) is not `H`-closed.  The source counterexample `(a,b) = (396,5832)`
at `n = 6, s = 2` has `Z = 216`, `H`-successor `Z' = 108 < L_6 = 192`,
and `216 < c_6 * 2^2 = 1752`, so only the strong bound excludes it. -/
theorem H_break_without_strong :
    192 * 396 - 13 * 5832 = 216 ∧ (216 : ℤ) / 2 = 108 ∧
    (108 : ℤ) < L 6 ∧ (216 : ℤ) < c 6 * 2 ^ 2 := by
  norm_num [L, c]

/-- Sharpness of the `I` threshold: `(a,b) = (626,9216)` has `Z = 384`,
`I`-successor `Z' = 192 < 384 = need`, and `2Z = 768 < 3*384 + 192`,
so the R3 hypothesis cannot be dropped. -/
theorem I_break_without_R3 :
    192 * 626 - 13 * 9216 = 384 ∧ (2 * 384 - 192 : ℤ) / 3 = 192 ∧
    (192 : ℤ) < 384 ∧ 2 * (384 : ℤ) < 3 * 384 + 192 := by norm_num

/-- Sharpness of the `O` threshold at `n = 6 → 7`: `(a,b) = (809,11664)`
has `Z = 3696`, `O`-successor `Z' = 5640 < 6024 = c_7 * 2^3`, since
`1.5 * c_6 = 657 < 753 = c_7`; the R3 threshold is essential. -/
theorem O_break_without_R3 :
    192 * 809 - 13 * 11664 = 3696 ∧ (3 * 3696 + 192 : ℤ) / 2 = 5640 ∧
    (5640 : ℤ) < c 7 * 2 ^ 3 ∧ 3 * c 6 < 2 * c 7 := by
  norm_num [c]

/-- The `n = 2` strong bound is vacuous (`c_2 = 0`), so the package needs
the separate `Z = 0 ∨ Z ≥ 192` clause; likewise `n = 1, s = 0` needs
`Z ≥ 192` beyond `c_1 * 2^0 = 96`. -/
theorem n2_n1_special :
    c 2 = 0 ∧ c 1 * 2 ^ 0 = 96 ∧ (96 : ℤ) < 192 := by norm_num [c]

end QClosureThresholds
end CollatzConjecture
