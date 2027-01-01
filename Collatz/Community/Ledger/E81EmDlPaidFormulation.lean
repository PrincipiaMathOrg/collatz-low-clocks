import Mathlib

/-
E81/EM/DL m>=1 Paid formulation (abstract definitions core) for
lean-eae6a7777659.

Goal: families S = S0 + period*m with S0 DL 93169600, E81 666927,
EM 11544; W(B) = 2^30 * B; Paid iff Merged (exists synchronous t,
parity t_other = S mod 2) or donor-Meets; pools Shield c < B,
Floor c < 2^30 * B, protected unbounded; Live + price + c % 9 = 1
intersection; forall m >= 1 Paid as open target.

Honest scope: periods, synchronous-time relation, donor-Meets,
Live and price predicates are not defined in the part goal, so
they are explicit parameters/hypotheses here.  The m >= 1 Paid
statement is formalized as a definition (open target), not proved.
The "38 consecutive candidates fail Live rows {82,244}" claim is
not asserted (not exact-verified here).  No Row314 callback is
discharged.
-/

namespace CollatzConjecture.E81EmDlPaidFormulation

/-- Affine family `S m = S0 + period * m`. -/
def family (S0 period m : ℕ) : ℕ := S0 + period * m

/-- The three named family offsets from the goal. -/
def dlOffset : ℕ := 93169600
def e81Offset : ℕ := 666927
def emOffset : ℕ := 11544

theorem family_zero (S0 period : ℕ) : family S0 period 0 = S0 := by
  simp [family]

theorem family_succ (S0 period m : ℕ) :
    family S0 period (m + 1) = family S0 period m + period := by
  simp [family]; ring

/-- Even period: parity is constant along the family. -/
theorem family_parity_even {S0 period : ℕ} (h : period % 2 = 0)
    (m : ℕ) : family S0 period m % 2 = S0 % 2 := by
  unfold family
  rw [Nat.add_mod, Nat.mul_mod, h]
  simp

/-- Odd period: parity alternates with `m`. -/
theorem family_parity_odd {S0 period : ℕ} (h : period % 2 = 1)
    (m : ℕ) : family S0 period m % 2 = (S0 + m) % 2 := by
  unfold family
  rw [Nat.add_mod, Nat.mul_mod, h]
  simp [Nat.add_mod]

/-- Rank weight `W(B) = 2^30 * B`. -/
def W (B : ℕ) : ℕ := 2 ^ 30 * B

theorem W_pos {B : ℕ} (hB : 0 < B) : 0 < W B := by
  unfold W; positivity

theorem lt_W {B : ℕ} (hB : 0 < B) : B < W B := by
  unfold W
  have h : (1 : ℕ) < 2 ^ 30 := by norm_num
  calc B = 1 * B := (one_mul B).symm
    _ < 2 ^ 30 * B := (Nat.mul_lt_mul_right hB).mpr h

/-- Shield pool: `c < B`. -/
def ShieldPool (B c : ℕ) : Prop := c < B

/-- Floor pool: `c < W(B) = 2^30 * B`. -/
def FloorPool (B c : ℕ) : Prop := c < W B

/-- Shield pool is contained in the Floor pool. -/
theorem shield_subset_floor {B c : ℕ} (hB : 0 < B)
    (h : ShieldPool B c) : FloorPool B c :=
  lt_trans h (lt_W hB)

/-- Protected pool is unbounded above any bound (as a hypothesis
shape): for every bound there is a protected candidate above it. -/
def ProtectedUnbounded (Protected : ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∃ c : ℕ, N < c ∧ Protected c

/-- Merged: exists a synchronous time `t` (relation `Sync`
explicit) whose other-coordinate parity matches `S mod 2`. -/
def Merged (Sync : ℕ → ℕ → Prop) (S tOther : ℕ → ℕ) : Prop :=
  ∃ t : ℕ, Sync t (S t) ∧ tOther t % 2 = S t % 2

/-- Paid iff Merged or donor-Meets (Meets explicit). -/
def Paid (Sync : ℕ → ℕ → Prop) (S tOther : ℕ → ℕ)
    (Meets : Prop) : Prop :=
  Merged Sync S tOther ∨ Meets

theorem paid_iff {Sync : ℕ → ℕ → Prop} {S tOther : ℕ → ℕ}
    {Meets : Prop} :
    Paid Sync S tOther Meets ↔ Merged Sync S tOther ∨ Meets :=
  Iff.rfl

theorem paid_of_merged {Sync : ℕ → ℕ → Prop} {S tOther : ℕ → ℕ}
    {Meets : Prop} (h : Merged Sync S tOther) :
    Paid Sync S tOther Meets := Or.inl h

theorem paid_of_meets {Sync : ℕ → ℕ → Prop} {S tOther : ℕ → ℕ}
    {Meets : Prop} (h : Meets) : Paid Sync S tOther Meets :=
  Or.inr h

/-- Live + price + `c % 9 = 1` intersection (Live/Price explicit). -/
def LivePrice (Live Price : ℕ → Prop) (c : ℕ) : Prop :=
  Live c ∧ Price c ∧ c % 9 = 1

theorem livePrice_mod {Live Price : ℕ → Prop} {c : ℕ}
    (h : LivePrice Live Price c) : c % 9 = 1 := h.2.2

theorem livePrice_live {Live Price : ℕ → Prop} {c : ℕ}
    (h : LivePrice Live Price c) : Live c := h.1

/-- The open target shape: Paid for every `m >= 1`, where
`PaidAt m` is the per-index Paid predicate.  Stated, not proved. -/
def PaidTarget (PaidAt : ℕ → Prop) : Prop :=
  ∀ m : ℕ, 1 ≤ m → PaidAt m

/-- If Paid holds at every index, the m>=1 target holds. -/
theorem paidTarget_of_forall {PaidAt : ℕ → Prop}
    (h : ∀ m : ℕ, PaidAt m) : PaidTarget PaidAt :=
  fun m _ => h m

/-- Contrapositive obstruction shape: a single failing index
`m >= 1` refutes the target. -/
theorem not_paidTarget_of_fail {PaidAt : ℕ → Prop} {m : ℕ}
    (hm : 1 ≤ m) (h : ¬ PaidAt m) : ¬ PaidTarget PaidAt :=
  fun ht => h (ht m hm)

end CollatzConjecture.E81EmDlPaidFormulation
