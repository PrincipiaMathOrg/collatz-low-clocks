import Mathlib.Tactic
import Collatz.Community.Ledger.OwnerRestartMerge

/-!
# Evolve-eq-iterate merge lemma

Part `lean-85bf9e4edf0d`.  Form `(A, y)`, `X(k) = A + 3^y * k`.
An evolved form after `d` prefix steps at residue `r` is
`(A_d, y_d)` with
`shortcutStep^[d] (X (r + 2^d * k')) = A_d + 3^{y_d} * k'`
for all `k'` (positivity explicit where needed).  Equal evolved
forms plus unquantified invariance of `P` imply `P` agrees on the
two subtrees (`merge_P_eq`).
-/

namespace CollatzConjecture.EvolveMerge

open CollatzConjecture

/-- Form evaluation `X(k) = A + 3^y * k`. -/
def formEval (A y k : ℕ) : ℕ := A + 3 ^ y * k

/-- Evolved form predicate. -/
def Evolved (A y r d Ad yd : ℕ) : Prop :=
  ∀ k', shortcutStep^[d] (formEval A y (r + 2 ^ d * k')) =
    formEval Ad yd k'

/-- `evolve_eq_iterate`: the evolved form satisfies the iterate
identity, by definition, with positivity of the evolved values
when `A_d > 0`. -/
theorem evolve_eq_iterate {A y r d Ad yd : ℕ}
    (h : Evolved A y r d Ad yd) (k' : ℕ) :
    shortcutStep^[d] (formEval A y (r + 2 ^ d * k')) =
      formEval Ad yd k' :=
  h k'

theorem evolved_pos {A y r d Ad yd : ℕ} (hAd : 0 < Ad)
    (h : Evolved A y r d Ad yd) (k' : ℕ) :
    0 < shortcutStep^[d] (formEval A y (r + 2 ^ d * k')) := by
  rw [h k']
  unfold formEval
  omega

/-- Composition of evolutions. -/
theorem evolved_comp {A y r₁ d₁ A₁ y₁ r₂ d₂ A₂ y₂ : ℕ}
    (h₁ : Evolved A y r₁ d₁ A₁ y₁)
    (h₂ : Evolved A₁ y₁ r₂ d₂ A₂ y₂) :
    Evolved A y (r₁ + 2 ^ d₁ * r₂) (d₁ + d₂) A₂ y₂ := by
  intro k'
  have harg : r₁ + 2 ^ d₁ * r₂ + 2 ^ (d₁ + d₂) * k' =
      r₁ + 2 ^ d₁ * (r₂ + 2 ^ d₂ * k') := by
    rw [pow_add]
    ring
  have hclock : d₁ + d₂ = d₂ + d₁ := by omega
  rw [harg, hclock, Function.iterate_add_apply, h₁, h₂]

/-- Invariance transport along iterates. -/
theorem P_iterate {P : ℕ → Prop}
    (hinv : ∀ n, P n ↔ P (shortcutStep n)) (t n : ℕ) :
    P n ↔ P (shortcutStep^[t] n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hinv _)

/-- `merge_P_eq`: equal evolved forms plus invariance imply `P`
agrees on the two subtrees. -/
theorem merge_P_eq {P : ℕ → Prop}
    (hinv : ∀ n, P n ↔ P (shortcutStep n))
    {A y rA B z rB d Ad yd : ℕ}
    (hA : Evolved A y rA d Ad yd)
    (hB : Evolved B z rB d Ad yd) (k' : ℕ) :
    P (formEval A y (rA + 2 ^ d * k')) ↔
      P (formEval B z (rB + 2 ^ d * k')) := by
  calc P (formEval A y (rA + 2 ^ d * k'))
      ↔ P (shortcutStep^[d] (formEval A y (rA + 2 ^ d * k'))) :=
        P_iterate hinv d _
    _ ↔ P (formEval Ad yd k') := by rw [hA k']
    _ ↔ P (shortcutStep^[d] (formEval B z (rB + 2 ^ d * k'))) := by
        rw [hB k']
    _ ↔ P (formEval B z (rB + 2 ^ d * k')) :=
        (P_iterate hinv d _).symm

#print axioms evolve_eq_iterate
#print axioms evolved_comp
#print axioms merge_P_eq

end CollatzConjecture.EvolveMerge
