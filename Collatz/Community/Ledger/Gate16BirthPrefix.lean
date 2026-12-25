import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-
Gate16 birth-prefix collision lemma (lean-859a42cf9695).

Verification/formalization of tcejvan19's explicit statement, not a new
mechanism, and no callback is discharged.

Definitions used here (the gate16-pivot identification is an explicit
remaining link, not proved in this file): a label is a pair `(a, k)`
(intercept `a`, odd-step count `k`); at child bit `b` its value is
`a + b * 3^k`, and one step is the shortcut step on that value, keeping
`k` on even values and incrementing `k` on odd values.  A bit word `W`
acts by iterating these steps.  The normalized centre is
`theta (a, k) = (2a + 1) / 3^k`.

Plain statement.  If two labels first become equal at prefix length
`l >= 1` of a bit word `W` (unequal at prefix `l - 1`, equal at prefix
`l`), then at prefix `l - 1` they are a parent-child pair: up to order
`(x, k)` and `(3x + 1, k + 1)`, with equal centres, exponent gap one,
and the merging bit forced by parity: `x + b` is odd, i.e. for a bit
`b in {0, 1}`, `b != x (mod 2)`.  Any word sharing the first `l` bits
identifies the two labels, whatever its suffix.  Flipping the merging
bit instead gives, at that step, an exponent-gap-two pair whose centres
differ by exactly `(4/9) * 3^(-k) != 0`, where `k` is the parent
exponent.

Explicit remaining links, not proved here: identification of these
labels/steps/centres with the actual gate16-pivot definitions and
Shield helper graph, and any composition toward `open_steps_iff`,
`noNontrivialCycle` or `noDivergentOrbit`.
-/

namespace Gate16BirthPrefix

/-- A label: intercept `a`, odd-step count `k`. -/
abbrev Label := ℤ × ℕ

/-- The label value at child bit `b`. -/
def value (b : ℤ) (L : Label) : ℤ := L.1 + b * 3 ^ L.2

/-- One label step at child bit `b`: shortcut step on the value,
incrementing the odd-step count exactly on odd values. -/
def step (b : ℤ) (L : Label) : Label :=
  if Even (value b L) then (value b L / 2, L.2)
  else ((3 * value b L + 1) / 2, L.2 + 1)

/-- Evaluate a bit word on a label, left to right. -/
def eval : List ℤ → Label → Label
  | [], L => L
  | b :: W, L => eval W (step b L)

/-- Ordered parent-child pair at bit `b`: `M = (3x + 1, k + 1)` where
`L = (x, k)`, with the merging parity `x + b * 3^k` odd. -/
def Pre (b : ℤ) (L M : Label) : Prop :=
  M.1 = 3 * L.1 + 1 ∧ M.2 = L.2 + 1 ∧ Odd (value b L)

/-- Normalized centre of a label. -/
def theta (L : Label) : ℚ := (2 * L.1 + 1) / 3 ^ L.2

theorem eval_append (U V : List ℤ) (L : Label) :
    eval (U ++ V) L = eval V (eval U L) := by
  induction U generalizing L with
  | nil => rfl
  | cons b U ih => exact ih (L := step b L)

theorem step_of_even {b : ℤ} {L : Label} (h : Even (value b L)) :
    step b L = (value b L / 2, L.2) := by
  unfold step
  rw [ite_eq_left h]

theorem step_of_odd {b : ℤ} {L : Label} (h : Odd (value b L)) :
    step b L = ((3 * value b L + 1) / 2, L.2 + 1) := by
  unfold step
  rw [ite_eq_right (Int.not_even_iff_odd.mpr h)]

/-- A parent-child pair really merges at bit `b`. -/
theorem step_eq_of_pre {b : ℤ} {L M : Label} (h : Pre b L M) :
    step b L = step b M := by
  obtain ⟨h1, h2, hodd⟩ := h
  have hval : value b M = 3 * value b L + 1 := by
    unfold value
    rw [h1, h2, pow_succ]
    ring
  have heven : Even (value b M) := by
    rw [hval]
    obtain ⟨r, hr⟩ := hodd
    exact ⟨3 * r + 2, by omega⟩
  rw [step_of_odd hodd, step_of_even heven, hval, h2]

/-- One-step collision characterization: two labels collide at bit `b`
iff they are already equal or form a parent-child pair in one order. -/
theorem step_eq_iff (b : ℤ) (L M : Label) :
    step b L = step b M ↔ L = M ∨ Pre b L M ∨ Pre b M L := by
  constructor
  · intro h
    by_cases hL : Even (value b L)
    · by_cases hM : Even (value b M)
      · left
        rw [step_of_even hL, step_of_even hM] at h
        obtain ⟨r, hr⟩ := hL
        obtain ⟨s, hs⟩ := hM
        have hk : L.2 = M.2 := (Prod.ext_iff.mp h).2
        have hv : value b L = value b M := by
          have := (Prod.ext_iff.mp h).1
          omega
        apply Prod.ext
        · unfold value at hv
          rw [hk] at hv
          omega
        · exact hk
      · right; right
        have hoddM : Odd (value b M) := Int.not_even_iff_odd.mp hM
        rw [step_of_even hL, step_of_odd hoddM] at h
        obtain ⟨r, hr⟩ := hL
        have hoddM' := hoddM
        obtain ⟨s, hs⟩ := hoddM
        have hk : L.2 = M.2 + 1 := (Prod.ext_iff.mp h).2
        have hv : value b L = 3 * value b M + 1 := by
          have := (Prod.ext_iff.mp h).1
          omega
        refine ⟨?_, hk, hoddM'⟩
        unfold value at hv
        have hpow : (3 : ℤ) ^ L.2 = 3 * 3 ^ M.2 := by
          rw [hk, pow_succ]; ring
        rw [hpow] at hv
        have hbt : b * (3 * 3 ^ M.2) = 3 * (b * 3 ^ M.2) := by ring
        linarith
    · have hoddL : Odd (value b L) := Int.not_even_iff_odd.mp hL
      by_cases hM : Even (value b M)
      · right; left
        rw [step_of_odd hoddL, step_of_even hM] at h
        have hoddL' := hoddL
        obtain ⟨r, hr⟩ := hoddL
        obtain ⟨s, hs⟩ := hM
        have hk : L.2 + 1 = M.2 := (Prod.ext_iff.mp h).2
        have hv : 3 * value b L + 1 = value b M := by
          have := (Prod.ext_iff.mp h).1
          omega
        refine ⟨?_, hk.symm, hoddL'⟩
        unfold value at hv
        have hpow : (3 : ℤ) ^ M.2 = 3 * 3 ^ L.2 := by
          rw [← hk, pow_succ]; ring
        rw [hpow] at hv
        have hbt : b * (3 * 3 ^ L.2) = 3 * (b * 3 ^ L.2) := by ring
        linarith
      · left
        have hoddM : Odd (value b M) := Int.not_even_iff_odd.mp hM
        rw [step_of_odd hoddL, step_of_odd hoddM] at h
        obtain ⟨r, hr⟩ := hoddL
        obtain ⟨s, hs⟩ := hoddM
        have hk : L.2 + 1 = M.2 + 1 := (Prod.ext_iff.mp h).2
        have hv : value b L = value b M := by
          have := (Prod.ext_iff.mp h).1
          omega
        have hk' : L.2 = M.2 := by omega
        apply Prod.ext
        · unfold value at hv
          rw [hk'] at hv
          omega
        · exact hk'
  · rintro (rfl | h | h)
    · rfl
    · exact step_eq_of_pre h
    · exact (step_eq_of_pre h).symm

/-- A parent-child pair has equal centres and exponent gap one. -/
theorem theta_eq_of_pre {b : ℤ} {L M : Label} (h : Pre b L M) :
    theta L = theta M ∧ M.2 = L.2 + 1 := by
  obtain ⟨h1, h2, -⟩ := h
  refine ⟨?_, h2⟩
  unfold theta
  rw [h1, h2, pow_succ]
  field_simp
  push_cast
  ring

/-- The merging bit is forced by parity: for a bit `b ∈ {0, 1}` and
parent `(x, k)`, `x + b` is odd, so `b ≠ x (mod 2)`. -/
theorem forced_bit {b : ℤ} {L M : Label} (hb : b = 0 ∨ b = 1)
    (h : Pre b L M) : Odd (L.1 + b) ∧ b % 2 ≠ L.1 % 2 := by
  obtain ⟨-, -, hodd⟩ := h
  have ht : Odd ((3 : ℤ) ^ L.2) := by
    apply Odd.pow
    exact ⟨1, by norm_num⟩
  obtain ⟨r, hr⟩ := hodd
  obtain ⟨s, hs⟩ := ht
  unfold value at hr
  rcases hb with rfl | rfl
  · exact ⟨⟨r, by omega⟩, by omega⟩
  · exact ⟨⟨r - s, by omega⟩, by omega⟩

/-- Birth-prefix collision, decomposition form: if the labels are
unequal after prefix `U` and equal after `U ++ [b]`, then after `U`
they are a parent-child pair for bit `b`, in one of the two orders. -/
theorem first_collision {U : List ℤ} {b : ℤ} {p q : Label}
    (hne : eval U p ≠ eval U q)
    (heq : eval (U ++ [b]) p = eval (U ++ [b]) q) :
    Pre b (eval U p) (eval U q) ∨ Pre b (eval U q) (eval U p) := by
  rw [eval_append, eval_append] at heq
  simp only [eval] at heq
  rcases (step_eq_iff b (eval U p) (eval U q)).mp heq with h | h | h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr h

/-- Birth-prefix collision, prefix-length form: if `l ≥ 1`, the labels
are unequal at prefix `l - 1` and equal at prefix `l`, then at prefix
`l - 1` they are a parent-child pair for the bit `W[l - 1]`. -/
theorem first_collision_prefix {W : List ℤ} {l : ℕ} {p q : Label}
    (hl : 1 ≤ l) (hle : l ≤ W.length)
    (hne : eval (W.take (l - 1)) p ≠ eval (W.take (l - 1)) q)
    (heq : eval (W.take l) p = eval (W.take l) q) :
    Pre (W[l - 1]'(by omega)) (eval (W.take (l - 1)) p)
        (eval (W.take (l - 1)) q) ∨
      Pre (W[l - 1]'(by omega)) (eval (W.take (l - 1)) q)
        (eval (W.take (l - 1)) p) := by
  have htake : W.take l = W.take (l - 1) ++ [W[l - 1]'(by omega)] := by
    have h := List.take_append_getElem (l := W) (i := l - 1) (by omega)
    rw [show l - 1 + 1 = l by omega] at h
    exact h.symm
  rw [htake] at heq
  exact first_collision hne heq

/-- Any word sharing the identifying prefix identifies the labels,
whatever its suffix: equality after a prefix persists under any common
continuation. -/
theorem identifies_of_shared_prefix {W W' : List ℤ} {l : ℕ} {p q : Label}
    (hshare : W'.take l = W.take l)
    (heq : eval (W.take l) p = eval (W.take l) q) :
    eval W' p = eval W' q := by
  have hW' : W' = W'.take l ++ W'.drop l := (List.take_append_drop l W').symm
  conv_lhs => rw [hW']
  conv_rhs => rw [hW']
  rw [eval_append, eval_append, hshare, heq]

/-- Flipping the merging bit: for a parent-child pair at bit
`b ∈ {0, 1}`, stepping at `1 - b` instead gives an exponent-gap-two
pair whose centres differ by exactly `(4/9) * 3^(-k)`, where `k` is
the parent exponent; in particular the difference is nonzero. -/
theorem flipped_bit {b : ℤ} {L M : Label} (hb : b = 0 ∨ b = 1)
    (h : Pre b L M) :
    (step (1 - b) M).2 = (step (1 - b) L).2 + 2 ∧
      theta (step (1 - b) L) - theta (step (1 - b) M)
        = (4 / 9) / 3 ^ L.2 ∧
      theta (step (1 - b) L) ≠ theta (step (1 - b) M) := by
  obtain ⟨h1, h2, hodd⟩ := h
  have ht : Odd ((3 : ℤ) ^ L.2) := by
    apply Odd.pow
    exact ⟨1, by norm_num⟩
  obtain ⟨s, hs⟩ := ht
  obtain ⟨r, hr⟩ := hodd
  unfold value at hr
  have hpow : ((3 : ℚ) ^ (L.2 + 1 + 1)) = 9 * 3 ^ L.2 := by
    rw [pow_add]; norm_num; ring
  have htq : ((3 : ℤ) ^ L.2 : ℚ) = 2 * s + 1 := by
    have hti : (3 : ℤ) ^ L.2 = 2 * s + 1 := by omega
    exact_mod_cast hti
  have hne_of_diff : ∀ {u v : ℚ},
      u - v = (4 / 9) / 3 ^ L.2 → u ≠ v := by
    intro u v hdiff hcontra
    rw [hcontra] at hdiff
    simp at hdiff
    have hpos : (0 : ℚ) < (4 / 9) / 3 ^ L.2 :=
      div_pos (by norm_num) (pow_pos (by norm_num) _)
    linarith
  rcases hb with rfl | rfl
  · -- b = 0, flipped bit 1: parent value even, child value odd.
    have hL : Even (value 1 L) := by
      unfold value
      exact ⟨r + s + 1, by omega⟩
    have hM : Odd (value 1 M) := by
      unfold value
      rw [h1, h2, pow_succ]
      exact ⟨3 * r + 3 * s + 3, by
        have hti : (3 : ℤ) ^ L.2 = 2 * s + 1 := by omega
        rw [hti]; omega⟩
    have hgap : (step (1 - 0) M).2 = (step (1 - 0) L).2 + 2 := by
      simp only [sub_zero]
      rw [step_of_even hL, step_of_odd hM]
      simp only [h2]
    have hdiff : theta (step (1 - 0) L) - theta (step (1 - 0) M)
        = (4 / 9) / 3 ^ L.2 := by
      simp only [sub_zero]
      rw [step_of_even hL, step_of_odd hM]
      have hvalL : value 1 L = L.1 + 3 ^ L.2 := by unfold value; ring
      have hvalM : value 1 M = 3 * L.1 + 1 + 3 * 3 ^ L.2 := by
        unfold value
        rw [h1, h2, pow_succ]; ring
      unfold theta
      simp only [h2]
      rw [hvalL, hvalM, hpow]
      have hx : L.1 = 2 * r + 1 := by omega
      rw [hx]
      rw [show ((2 * r + 1 + 3 ^ L.2) / 2 : ℤ) = r + s + 1 by omega]
      rw [show ((3 * (3 * (2 * r + 1) + 1 + 3 * 3 ^ L.2) + 1) / 2 : ℤ)
          = 9 * r + 9 * s + 11 by omega]
      push_cast
      have htne : ((3 : ℚ) ^ L.2) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      ring
    exact ⟨hgap, hdiff, hne_of_diff hdiff⟩
  · -- b = 1, flipped bit 0: parent value even, child value odd.
    have hL : Even (value 0 L) := by
      unfold value
      exact ⟨r - s, by omega⟩
    have hM : Odd (value 0 M) := by
      unfold value
      rw [h1]
      simp only [zero_mul, add_zero]
      exact ⟨3 * (r - s), by omega⟩
    have hgap : (step (1 - 1) M).2 = (step (1 - 1) L).2 + 2 := by
      simp only [sub_self]
      rw [step_of_even hL, step_of_odd hM]
      simp only [h2]
    have hdiff : theta (step (1 - 1) L) - theta (step (1 - 1) M)
        = (4 / 9) / 3 ^ L.2 := by
      simp only [sub_self]
      rw [step_of_even hL, step_of_odd hM]
      have hvalL : value 0 L = L.1 := by unfold value; ring
      have hvalM : value 0 M = 3 * L.1 + 1 := by
        unfold value
        rw [h1]; ring
      unfold theta
      simp only [h2]
      rw [hvalL, hvalM, hpow]
      have hx : L.1 = 2 * (r - s) := by omega
      rw [hx]
      rw [show (2 * (r - s) / 2 : ℤ) = r - s by omega]
      rw [show ((3 * (3 * (2 * (r - s)) + 1) + 1) / 2 : ℤ)
          = 9 * (r - s) + 2 by omega]
      push_cast
      have htne : ((3 : ℚ) ^ L.2) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      ring
    exact ⟨hgap, hdiff, hne_of_diff hdiff⟩

#print axioms first_collision_prefix
#print axioms identifies_of_shared_prefix
#print axioms flipped_bit

end Gate16BirthPrefix
