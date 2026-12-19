import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace CollatzConjecture.AmbientUVJ44

/-- Staged formalization for part `lean-726defab90b2`: the ambient `m = 5`
control of `n-c3118c95f9` (from `n-a3364890cb`), stated in Lean as a
certificate interface.

The shortcut map is `T (2m) = m` and `T (2m + 1) = 3m + 2`. Starts are
`p q = 10021 + 13122 * q` below `2^j` (the `U` family) and `4 * p q + 1`
below `2^j` (the `V` family). A start is counted when its first arrival at
`5` occurs at a shortcut time `t` in the window `4.8 * j < t ≤ 4.84 * j`
(written in integers as `24 * j < 5 * t` and `25 * t ≤ 121 * j`), with all
earlier orbit values `> 5`.

Proved here: the two branch equations of `T`; that `13` reaches `5` first
at time `3` and `53 = 4 * 13 + 1` reaches `5` first at time `5` (the last
odd branches of `n-c3118c95f9`); that the `j = 44` window contains the
single time `t = 212`; that every `V` start is a `U` start; the closed
forms of the `j = 44` start denominators `1340663469` and `335165867`
(with `4 * 335165867 + 1 = 1340663469`); and the fraction bounds
`U / 1340663469 < 1 / 400`, `V / 335165867 < 1 / 300` in cross-multiplied
form, conditional on the certified counts.

Not proved here: the counts `U = 3089334` and `V = 1043230` at `j = 44`
themselves. Those are certificates from the independent C counter of
`n-c3118c95f9` (window `t = 212` only, `1,676,829,336` starts); they enter
below as explicit hypotheses `cardU 44 = 3089334` and
`cardV 44 = 1043230`, and the kernel does not enumerate the starts. The
identification of `arrives` with the counter's exact first-arrival test is
part of that interface. The ambient control is `H_j` removed, not `B_j`
itself; any `liminf B_j / 4^j = 0` or `M_j / 2^j → 0` statement is unproved,
and both row-314 callbacks and ChartAsk remain open. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * (n / 2) + 2

theorem T_two_mul (m : ℕ) : T (2 * m) = m := by
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  unfold T
  rw [if_pos h1, h2]

theorem T_two_mul_add_one (m : ℕ) : T (2 * m + 1) = 3 * m + 2 := by
  have h1 : ¬ ((2 * m + 1) % 2 = 0) := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  unfold T
  rw [if_neg h1, h2]

/-- First arrival at `5` at time `t`: the endpoint is `5` and every earlier
orbit value is `> 5`. -/
def arrives (s t : ℕ) : Prop := T^[t] s = 5 ∧ ∀ i < t, 5 < T^[i] s

instance (s t : ℕ) : Decidable (arrives s t) := by
  unfold arrives
  infer_instance

theorem arrives_13_three : arrives 13 3 := by
  refine ⟨by decide, ?_⟩
  intro i hi
  interval_cases i <;> decide

theorem arrives_53_five : arrives 53 5 := by
  refine ⟨by decide, ?_⟩
  intro i hi
  interval_cases i <;> decide

theorem four_13_add_one : 4 * 13 + 1 = 53 := rfl

/-- The ambient starts `p q = 10021 + 13122 * q`. -/
def p (q : ℕ) : ℕ := 10021 + 13122 * q

/-- The arrival window `4.8 * j < t ≤ 4.84 * j`, in integer form. -/
def inWindow (j t : ℕ) : Prop := 24 * j < 5 * t ∧ 25 * t ≤ 121 * j

instance (j t : ℕ) : Decidable (inWindow j t) := by
  unfold inWindow
  infer_instance

theorem inWindow_44_212 : inWindow 44 212 := ⟨by norm_num, by norm_num⟩

theorem inWindow_44_unique : ∀ t, inWindow 44 t → t = 212 := by
  intro t h
  unfold inWindow at h
  omega

theorem vstart_imp (j q : ℕ) (h : 4 * p q + 1 < 2 ^ j) : p q < 2 ^ j := by
  omega

/-- `U` starts at level `j`: `p q < 2^j` with a first arrival at `5` at a
window time. The time bound `t < 5 * j + 1` only records that the window
forces `t ≤ 121 * j / 25 < 5 * j + 1`. -/
def U (j q : ℕ) : Prop :=
  p q < 2 ^ j ∧ ∃ t ∈ Finset.range (5 * j + 1), inWindow j t ∧ arrives (p q) t

/-- `V` starts at level `j`: `4 * p q + 1 < 2^j` with a first arrival at `5`
at a window time. -/
def V (j q : ℕ) : Prop :=
  4 * p q + 1 < 2 ^ j ∧
    ∃ t ∈ Finset.range (5 * j + 1), inWindow j t ∧ arrives (4 * p q + 1) t

instance (j : ℕ) : DecidablePred (U j) := by
  intro q
  unfold U
  infer_instance

instance (j : ℕ) : DecidablePred (V j) := by
  intro q
  unfold V
  infer_instance

/-- The number of `U` starts at level `j` counted by the ambient control. -/
def cardU (j : ℕ) : ℕ := ((Finset.range (2 ^ j)).filter (fun q => U j q)).card

/-- The number of `V` starts at level `j` counted by the ambient control. -/
def cardV (j : ℕ) : ℕ := ((Finset.range (2 ^ j)).filter (fun q => V j q)).card

/-- Closed form of the `j = 44` `U` start denominator of `n-c3118c95f9`:
the number of `q` with `10021 + 13122 * q < 2^44`. -/
theorem denomU_formula : (2 ^ 44 - 1 - 10021) / 13122 + 1 = 1340663469 := by
  norm_num

/-- Closed form of the `j = 44` `V` start denominator of `n-c3118c95f9`:
the number of `q` with `4 * (10021 + 13122 * q) + 1 < 2^44`. -/
theorem denomV_formula :
    (2 ^ 44 - 1 - (4 * 10021 + 1)) / (4 * 13122) + 1 = 335165867 := by
  norm_num

theorem denom_relation : 4 * 335165867 + 1 = 1340663469 := by norm_num

/-- The `j = 44` certificate interface: from the externally certified counts
`cardU 44 = 3089334` and `cardV 44 = 1043230` of `n-c3118c95f9`, the
fractions satisfy `U / 1340663469 < 1 / 400` and `V / 335165867 < 1 / 300`
(cross-multiplied), and the two counts sum to `4132564`. -/
theorem j44_counts_interface (hU : cardU 44 = 3089334) (hV : cardV 44 = 1043230) :
    400 * cardU 44 < 1340663469 ∧ 300 * cardV 44 < 335165867 ∧
      cardU 44 + cardV 44 = 4132564 := by
  rw [hU, hV]
  norm_num

end CollatzConjecture.AmbientUVJ44
