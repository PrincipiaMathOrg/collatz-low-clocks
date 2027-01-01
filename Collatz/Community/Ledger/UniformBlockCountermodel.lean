import Mathlib

/-! Deterministic core of the countdown countermodel in findings note
`n-bbc7cee208` (part `lean-a484205918c9`, delegate `lean-80a664fd391c`).

The full countermodel there has trap states `a_n` (`n >= 1`, `V = 192`)
with deterministic 1-clock epochs `a_{n+1} -> a_n`, `a_1 -> g`, and one
good state `g` (`V = 1`) with a heavy-tailed epoch duration and
absorption probability `1/8` per epoch.  This file formalizes only the
deterministic core needed for the barrier: the countdown dynamics on
trap states, the drift inequalities at trap and good states with exact
rationals, the tightness bound `V <= 192` along trap iterates, and the
fact that for every `B` the first `B` epochs from a suitable trap state
contain no absorbing epoch, at `V = 192 <= 2323`.

The heavy-tail renewal/Tauberian conclusion `S_d ~ 8 / sqrt(d)` of
`n-bbc7cee208` is NOT formalized here and does not appear as an axiom
or hypothesis; it is referenced in this docstring only.

Indexing: states are `Option ℕ`, `none` is the good state `g` and
`some n` is the trap state with countdown `n` (`n = 0` is the last trap
before `g`).  The deterministic step fixes `g`; the stochastic good
regime of the note is outside this core. -/
namespace CollatzConjecture.UniformBlockCountermodel

/-- States of the countdown countermodel: `none` is good, `some n` is a
trap state with countdown `n`. -/
abbrev State := Option ℕ

/-- The Lyapunov function: `V g = 1`, `V (trap ·) = 192`, as a rational. -/
def V : State → ℚ
  | none => 1
  | some _ => 192

/-- One deterministic epoch: `trap (n+1) -> trap n`, `trap 0 -> g`,
and `g` is fixed (bookkeeping for the deterministic core). -/
def step : State → State
  | none => none
  | some 0 => none
  | some (n + 1) => some n

/-- A state is a trap state. -/
def IsTrap (x : State) : Prop := ∃ n : ℕ, x = some n

/-- The first `B` visited states (clocks `0, ..., B - 1`) are all trap
states: no absorbing epoch occurs among the first `B` epochs. -/
def NoAbsorbFirst (B : ℕ) (x : State) : Prop :=
  ∀ i : ℕ, i < B → IsTrap (step^[i] x)

theorem V_none : V none = 1 := rfl

theorem V_some (n : ℕ) : V (some n) = 192 := rfl

theorem step_none : step none = none := rfl

theorem step_some_zero : step (some 0) = none := rfl

theorem step_some_succ (n : ℕ) : step (some (n + 1)) = some n := rfl

/-- Drift at a trap state: whichever trap state follows,
`V (next) <= (86/100) * V + 27` in exact rationals
(`192 <= (86/100) * 192 + 27 = 192.12`, and also after reaching `g`). -/
theorem drift_trap (n : ℕ) :
    V (step (some n)) ≤ 86 / 100 * V (some n) + 27 := by
  cases n with
  | zero =>
    rw [step_some_zero, V_none, V_some]
    norm_num
  | succ k =>
    rw [step_some_succ, V_some, V_some]
    norm_num

/-- Drift at the good state with absorption probability `1/8`:
the surviving mass is `(7/8) * V g`, and `7/8 <= 86/100 + 27`. -/
theorem drift_good :
    (7 / 8 : ℚ) * V none ≤ 86 / 100 * V none + 27 := by
  rw [V_none]
  norm_num

/-- Every state has `V <= 193`, hence `V <= max (V x) 193`. -/
theorem V_le_max (x : State) : V x ≤ max (V x) 193 := le_max_left _ _

/-- Iterate formula on trap states: after `k <= n` epochs, the countdown
has decreased by `k` and absorption has not occurred. -/
theorem iter_trap_le : ∀ (k n : ℕ), k ≤ n →
    step^[k] (some n) = some (n - k)
  | 0, n, _ => by simp
  | k + 1, n + 1, hk => by
    have hk' : k ≤ n := by omega
    rw [Function.iterate_succ_apply, step_some_succ, iter_trap_le k n hk']
    congr 1
    omega
  | _ + 1, 0, hk => by exfalso; omega

/-- `V` along trap iterates stays `<= 192`: it is `192` at trap states
and `1` once the countdown has reached `g`. -/
theorem V_iter_trap_le (k n : ℕ) : V (step^[k] (some n)) ≤ 192 := by
  by_cases hk : k ≤ n
  · rw [iter_trap_le k n hk, V_some]
  · have h1 : step^[n + 1] (some n) = none := by
      rw [Function.iterate_succ_apply', iter_trap_le n n le_rfl,
        show n - n = 0 from by omega, step_some_zero]
    obtain ⟨j, rfl⟩ : ∃ j, k = n + 1 + j := ⟨k - (n + 1), by omega⟩
    rw [show n + 1 + j = j + (n + 1) from by omega, Function.iterate_add_apply, h1]
    have hnone : ∀ j : ℕ, step^[j] none = none := by
      intro j
      induction j with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih, step_none]
    rw [hnone, V_none]
    norm_num

/-- Tightness along every orbit: `V (step^[k] x) <= max (V x) 193`. -/
theorem tightness (x : State) (k : ℕ) :
    V (step^[k] x) ≤ max (V x) 193 := by
  have h193 : V (step^[k] x) ≤ 193 := by
    cases h : step^[k] x with
    | none => rw [V_none]; norm_num
    | some m => rw [V_some]; norm_num
  exact le_trans h193 (le_max_right _ _)

/-- The first `B` epochs from `some B` contain no absorbing epoch:
every visited state is still a trap state. -/
theorem noAbsorbFirst_trap (B : ℕ) : NoAbsorbFirst B (some B) := by
  intro i hi
  exact ⟨B - i, iter_trap_le i B (by omega)⟩

/-- The witness trap state for block length `B` has `V = 192 <= 2323`:
the uniform block bound over `V <= 2323` fails at every explicit `B`
on the trap side (deterministic core). -/
theorem witness_V (B : ℕ) : V (some B) = 192 ∧ V (some B) ≤ 2323 := by
  rw [V_some]
  exact ⟨rfl, by norm_num⟩

/-- Bundled deterministic core: for every `B`, the trap state `some B`
has `V = 192 <= 2323`, its first `B` epochs contain no absorbing epoch,
`V` along its orbit stays `<= 192`, and the drift inequalities hold at
every trap state and at the good state. -/
theorem bundled (B : ℕ) :
    V (some B) = 192 ∧ V (some B) ≤ 2323 ∧
    NoAbsorbFirst B (some B) ∧
    (∀ k : ℕ, V (step^[k] (some B)) ≤ 192) ∧
    (∀ n : ℕ, V (step (some n)) ≤ 86 / 100 * V (some n) + 27) ∧
    (7 / 8 : ℚ) * V none ≤ 86 / 100 * V none + 27 :=
  ⟨(witness_V B).1, (witness_V B).2, noAbsorbFirst_trap B,
   fun k => V_iter_trap_le k B, drift_trap, drift_good⟩

#print axioms drift_trap
#print axioms drift_good
#print axioms iter_trap_le
#print axioms V_iter_trap_le
#print axioms tightness
#print axioms noAbsorbFirst_trap
#print axioms witness_V
#print axioms bundled

end CollatzConjecture.UniformBlockCountermodel
