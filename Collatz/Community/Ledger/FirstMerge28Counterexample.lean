import Mathlib

/-!
# (2,8) s=18 first-merge counterexample (delegate lean-01a55a9f1c59)

Exact finite statement correcting n-64741e76b0, which claimed no
`(m, beta) = (2, 8)` first-merge pair at `s ≤ 20`.

Definitions, exactly as delegated:
* shortcut map `T (2n) = n`, `T (2n+1) = (3(2n+1)+1)/2 = 3n+2`;
* a word is a list of bits, read in orbit order;
* `oddCount w` is the number of ones (sum of the bits);
* `c w` is defined by `c [] = 0`, appending `0` keeps `c`, and
  appending `1` at position `s` (the length before appending) sends
  `c` to `3c + 2^s` — proved below as `c_append_zero` /
  `c_append_one` for the fold definition `cAux`;
* `Surviving w`: `2^j < 3^(oddCount (w.take j))` at every prefix
  length `1 ≤ j ≤ w.length`;
* `Residue w a`: `a < 2^(w.length)` and the parity word of `a`
  under `T` of length `w.length` equals `w`;
* `IdenticalMerge m beta w w' a a'`: same length, both surviving,
  `a`/`a'` residues, `oddCount w = oddCount w' + m`,
  `c w = c w' + beta * 3^(oddCount w')`, and
  `(3^m * a + beta) % 2^(w.length) = a'`.

For `w = 111111101110111100`, `w' = 111111101100001101` (`s = 18`):
both surviving, `oddCount` 14 resp. 12, `c` 5163257 resp. 911729,
residues 42623 resp. 121471, hence an identical-merge for
`(m, beta) = (2, 8)`, and no proper prefix pair `t = 1, …, 17`
(with residues reduced mod `2^t`) is an identical-merge for
`(2, 8)`: a first-merge pair at `s = 18`.

Finite checks are by `decide` only (no `native_decide`), no axioms
beyond the standard ones, no outside results assumed. This pins the
correction only; it does not claim anything about S cover / StepOnS /
pointwise Q(B) / callbacks / ChartAsk, which remain open.
-/

namespace CollatzConjecture.FirstMerge28Counterexample

/-- Shortcut Collatz map: `T (2n) = n`, `T (2n+1) = (3(2n+1)+1)/2`. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

theorem T_two_mul (n : ℕ) : T (2 * n) = n := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

theorem T_two_mul_add_one (n : ℕ) : T (2 * n + 1) = (3 * (2 * n + 1) + 1) / 2 := by
  unfold T
  rw [ite_eq_left (by omega)]

/-- Number of ones in a bit word. -/
def oddCount : List ℕ → ℕ
  | [] => 0
  | b :: w => b + oddCount w

/-- Fold defining `c`: scanning left to right, `pos` is the position
of the next letter and `acc` the `c`-value of the prefix so far.
Appending `0` keeps `acc`; appending `1` at position `pos` sends
`acc` to `3 * acc + 2^pos`. -/
def cAux : ℕ → ℕ → List ℕ → ℕ
  | _, acc, [] => acc
  | pos, acc, b :: w =>
      cAux (pos + 1) (if b = 1 then 3 * acc + 2 ^ pos else acc) w

/-- The affine constant `c_w`: `c [] = 0`, append `0` keeps it,
append `1` at position `s` sends it to `3c + 2^s`. -/
def c (w : List ℕ) : ℕ := cAux 0 0 w

theorem c_nil : c [] = 0 := rfl

private theorem cAux_append (pos acc : ℕ) (w : List ℕ) (b : ℕ) :
    cAux pos acc (w ++ [b]) =
      if b = 1 then 3 * cAux pos acc w + 2 ^ (pos + w.length)
      else cAux pos acc w := by
  induction w generalizing pos acc with
  | nil =>
      simp [cAux]
  | cons b₀ w ih =>
      simp only [List.cons_append, List.length_cons]
      show cAux (pos + 1) _ (w ++ [b]) = _
      rw [ih]
      by_cases hb : b = 1 <;> simp [hb, cAux, Nat.add_assoc] <;> omega

theorem c_append_zero (w : List ℕ) : c (w ++ [0]) = c w := by
  unfold c
  rw [cAux_append]
  simp

theorem c_append_one (w : List ℕ) :
    c (w ++ [1]) = 3 * c w + 2 ^ w.length := by
  unfold c
  rw [cAux_append]
  simp

/-- Surviving word: `3^(o_j) > 2^j` at every prefix. -/
def Surviving (w : List ℕ) : Prop :=
  ∀ j ∈ List.range (w.length + 1), 1 ≤ j → 2 ^ j < 3 ^ oddCount (w.take j)

/-- Parity word of `a` under `T`, of length `s`, in orbit order. -/
def parityWord (a s : ℕ) : List ℕ :=
  (List.range s).map fun j => (T^[j] a) % 2

/-- `a` is the residue mod `2^(w.length)` with parity word `w`. -/
def Residue (w : List ℕ) (a : ℕ) : Prop :=
  a < 2 ^ w.length ∧ parityWord a w.length = w

/-- Identical-merge pair for `(m, beta)`. -/
def IdenticalMerge (m beta : ℕ) (w w' : List ℕ) (a a' : ℕ) : Prop :=
  w.length = w'.length ∧ Surviving w ∧ Surviving w' ∧
    Residue w a ∧ Residue w' a' ∧
    oddCount w = oddCount w' + m ∧
    c w = c w' + beta * 3 ^ oddCount w' ∧
    (3 ^ m * a + beta) % 2 ^ w.length = a'

/-- The counterexample word `w = 111111101110111100`. -/
def w : List ℕ := [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0]

/-- The counterexample word `w' = 111111101100001101`. -/
def w' : List ℕ := [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1]

theorem w_length : w.length = 18 := rfl
theorem w'_length : w'.length = 18 := rfl

theorem w_surviving : Surviving w := by unfold Surviving; decide
theorem w'_surviving : Surviving w' := by unfold Surviving; decide

theorem oddCount_w : oddCount w = 14 := rfl
theorem oddCount_w' : oddCount w' = 12 := rfl

theorem c_w : c w = 5163257 := by decide
theorem c_w' : c w' = 911729 := by decide

theorem residue_w : Residue w 42623 := by unfold Residue; decide
theorem residue_w' : Residue w' 121471 := by unfold Residue; decide

/-- `o - o' = 2` in the form `o = o' + 2`. -/
theorem oddCount_diff : oddCount w = oddCount w' + 2 := rfl

/-- `c_w - c_{w'} = 8 * 3^12` in the form `c_w = c_{w'} + 8 * 3^(o')`. -/
theorem c_diff : c w = c w' + 8 * 3 ^ oddCount w' := by decide

theorem residue_merge : (9 * 42623 + 8) % 2 ^ 18 = 121471 := by decide

/-- `(w, w')` is an identical-merge pair for `(m, beta) = (2, 8)`. -/
theorem identical_merge_28 :
    IdenticalMerge 2 8 w w' 42623 121471 := by
  unfold IdenticalMerge Surviving Residue; decide

/-- First-merge: no proper prefix pair `t = 1, …, 17` (residues
reduced mod `2^t`) is an identical-merge for `(2, 8)`. -/
theorem first_merge_28 :
    ∀ t ∈ List.range 18, 1 ≤ t →
      ¬ IdenticalMerge 2 8 (w.take t) (w'.take t)
          (42623 % 2 ^ t) (121471 % 2 ^ t) := by
  unfold IdenticalMerge Surviving Residue; decide

/-- Combined statement: a `(2, 8)` first-merge pair at `s = 18`,
contradicting the claim in n-64741e76b0 of none at `s ≤ 20`. -/
theorem counterexample_28 :
    Surviving w ∧ Surviving w' ∧
      oddCount w = 14 ∧ oddCount w' = 12 ∧
      c w = 5163257 ∧ c w' = 911729 ∧
      Residue w 42623 ∧ Residue w' 121471 ∧
      oddCount w = oddCount w' + 2 ∧
      c w = c w' + 8 * 3 ^ 12 ∧
      (9 * 42623 + 8) % 2 ^ 18 = 121471 ∧
      IdenticalMerge 2 8 w w' 42623 121471 ∧
      ∀ t ∈ List.range 18, 1 ≤ t →
        ¬ IdenticalMerge 2 8 (w.take t) (w'.take t)
            (42623 % 2 ^ t) (121471 % 2 ^ t) := by
  refine ⟨w_surviving, w'_surviving, oddCount_w, oddCount_w', c_w, c_w',
    residue_w, residue_w', oddCount_diff, ?_, residue_merge,
    identical_merge_28, first_merge_28⟩
  decide

#print axioms c_append_zero
#print axioms c_append_one
#print axioms identical_merge_28
#print axioms first_merge_28
#print axioms counterexample_28

end CollatzConjecture.FirstMerge28Counterexample
