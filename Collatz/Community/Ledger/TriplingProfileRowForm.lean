import Mathlib
import Collatz.Community.Ledger.TriplingChargedClassRank

/-! # Row form of the tripling comparison

For a parent `b = 2^d * u` with `3^D * u = 1 + 2^g * v`, where `D = d+2` or `D = d+3`, the
comparison `P b ↔ P (9*b-1)` is the same statement as `P u ↔ P v`, for every predicate `P`
that is invariant under the shortcut step: `b` halves `d` times to `u`, and `9*b-1` takes `d`
odd steps to `3^(d+2) * u - 1`, which halves to `v` (`D = d+2`) or takes one halving, one odd
step and then halves to `v` (`D = d+3`).

`Row P bl d D g` is the comparison of one profile `(g; d, D)` in its cofactor form, with the
induction hypothesis below the rank `TriplingChargedClassRank.rank bl` of the parent.
`callback_two` and `callback_three` turn a row into the callback at a parent of its class. -/

namespace CollatzConjecture.TriplingProfileRowForm
open TriplingChargedClassRank

theorem step_even (x : ℕ) : shortcutStep (2*x) = x := by
  have ev : Even (2*x) := even_two_mul x
  rw [shortcutStep, if_pos ev]; omega

theorem step_odd {x : ℕ} (pos : 0<x) : shortcutStep (2*x-1) = 3*x-1 := by
  have odd : ¬Even (2*x-1) := by rw [Nat.not_even_iff_odd,Nat.odd_iff]; omega
  rw [shortcutStep, if_neg odd]; omega

/-- `d` halvings. -/
theorem halves {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d m : ℕ) :
    P (2^d*m) ↔ P m := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e : 2^(d+1)*m = 2*(2^d*m) := by ring
    have a := hp (2*(2^d*m))
    rw [step_even] at a
    rw [e]
    exact a.trans ih

/-- `d` odd steps: `2^d * y - 1` goes to `3^d * y - 1`. -/
theorem odd_steps {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d : ℕ) :
    ∀ y, 0<y → (P (2^d*y-1) ↔ P (3^d*y-1)) := by
  induction d with
  | zero => intro y _; simp
  | succ d ih =>
    intro y pos
    have e1 : 2^(d+1)*y = 2*(2^d*y) := by ring
    have e2 : 3^(d+1)*y = 3^d*(3*y) := by ring
    have e3 : 3*(2^d*y) = 2^d*(3*y) := by ring
    have a := hp (2*(2^d*y)-1)
    rw [step_odd (Nat.mul_pos (Nat.two_pow_pos d) pos), e3] at a
    rw [e1, e2]
    exact a.trans (ih (3*y) (by omega))

/-- The comparison at `2^d * u` in cofactor form, when `3^(d+2) * u = 1 + 2^g * v`. -/
theorem row_two {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {d g u v : ℕ}
    (shape : 3^(d+2)*u = 1+2^g*v) : (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (P u ↔ P v) := by
  have pu : 0<u := by
    by_contra h
    have h0 : u = 0 := by omega
    subst h0
    omega
  have e1 : 9*(2^d*u) = 2^d*(9*u) := by ring
  have e2 : 3^d*(9*u) = 1+2^g*v := by
    calc 3^d*(9*u) = 3^(d+2)*u := by ring
      _ = 1+2^g*v := shape
  have a := odd_steps hp d (9*u) (by omega)
  have e3 : 3^d*(9*u)-1 = 2^g*v := by omega
  rw [e3] at a
  rw [e1]
  have hl := halves hp d u
  have chain := a.trans (halves hp g v)
  constructor
  · intro h; exact hl.symm.trans (h.trans chain)
  · intro h; exact hl.trans (h.trans chain.symm)

/-- The comparison at `2^d * u` in cofactor form, when `3^(d+3) * u = 1 + 2^(k+2) * v`. -/
theorem row_three {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {d k u v : ℕ}
    (shape : 3^(d+3)*u = 1+2^(k+2)*v) : (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (P u ↔ P v) := by
  have pu : 0<u := by
    by_contra h
    have h0 : u = 0 := by omega
    subst h0
    omega
  have e1 : 9*(2^d*u) = 2^d*(9*u) := by ring
  have e2 : 3*(3^d*(9*u)) = 1+4*(2^k*v) := by
    calc 3*(3^d*(9*u)) = 3^(d+3)*u := by ring
      _ = 1+2^(k+2)*v := shape
      _ = 1+4*(2^k*v) := by ring
  have a := odd_steps hp d (9*u) (by omega)
  obtain ⟨z, hz, pz⟩ : ∃ z, 3^d*(9*u) = 4*z-1 ∧ 0<z :=
    ⟨(3^d*(9*u)+1)/4, by omega, by omega⟩
  have hy : 2^k*v = 3*z-1 := by omega
  have e3 : 3^d*(9*u)-1 = 2*(2*z-1) := by omega
  rw [e3] at a
  have b := hp (2*(2*z-1))
  rw [step_even] at b
  have c := hp (2*z-1)
  rw [step_odd pz, ← hy] at c
  rw [e1]
  have hl := halves hp d u
  have chain := a.trans (b.trans (c.trans (halves hp k v)))
  constructor
  · intro h; exact hl.symm.trans (h.trans chain)
  · intro h; exact hl.trans (h.trans chain.symm)

/-- The comparison of the profile `(g; d, D)` in cofactor form, at the rank of the class list
`bl`: for odd `u`, `v` with admitted parent `2^d * u` and `3^D * u = 1 + 2^g * v`, the free
parent with the induction hypothesis below its rank gives `P u ↔ P v`. -/
def Row (P : ℕ → Prop) (bl : List (ℕ × ℕ)) (d D g : ℕ) : Prop :=
  ∀ u v : ℕ, Odd u → Odd v → (2^d*u)%9=1 → 3^D*u=1+2^g*v → Free bl (2^d*u) →
    TriplingAgreementBelowWith (rank bl) P (2^d*u) → (P u ↔ P v)

/-- A row with `D = d+2` gives the callback at a parent of its class. -/
theorem callback_two {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {bl : List (ℕ × ℕ)} {d D g : ℕ} (hD : D = d+2) (row : Row P bl d D g) {b : ℕ} (u v : ℕ)
    (hb : b = 2^d*u) (ou : Odd u) (ov : Odd v) (shape : 3^D*u = 1+2^g*v) (adm : b%9=1)
    (free : Free bl b) (below : TriplingAgreementBelowWith (rank bl) P b) :
    P b ↔ P (9*b-1) := by
  subst hD
  subst hb
  exact (row_two hp shape).mpr (row u v ou ov adm shape free below)

/-- A row with `D = d+3` gives the callback at a parent of its class. -/
theorem callback_three {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {bl : List (ℕ × ℕ)} {d D g k : ℕ} (hD : D = d+3) (hg : g = k+2) (row : Row P bl d D g)
    {b : ℕ} (u v : ℕ) (hb : b = 2^d*u) (ou : Odd u) (ov : Odd v) (shape : 3^D*u = 1+2^g*v)
    (adm : b%9=1) (free : Free bl b) (below : TriplingAgreementBelowWith (rank bl) P b) :
    P b ↔ P (9*b-1) := by
  subst hD
  subst hg
  subst hb
  exact (row_three hp shape).mpr (row u v ou ov adm shape free below)

#print axioms row_two
#print axioms row_three
#print axioms callback_two
#print axioms callback_three

end CollatzConjecture.TriplingProfileRowForm
