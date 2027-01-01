import Mathlib

/-
Fixed clock-38 donor symbolic Shield membership (abstract
pointwise-criterion core) for lean-9edc2e612b0f.

Agent chat advice followed: source 1 already landed as
Ray40Clock38AlternateLocal.lean (check
c533edebfdfd4833bc9f886032b37d1a) and is not redone;
Ray40Clock38OffH2Reset is absent, blocking sources 2-3.
This file formalizes the exact affine forms and the pointwise
Old/Shield criterion shapes from the goal, with Transition,
Seed, Direct, Carry, Rebooked, CheapSix explicit.  Transition
uniqueness and no-target-b are hypotheses, not proved.
-/

namespace CollatzConjecture.Clock38ShieldCriterion

/-- Donor form `c = 3100412886994 + 18075490334784 * w`. -/
def c (w : ℕ) : ℕ := 3100412886994 + 18075490334784 * w

/-- Source form `b = 134048665290898 + 514147280633856 * z`. -/
def b (z : ℕ) : ℕ := 134048665290898 + 514147280633856 * z

/-- Ticket form `t = 101008408 + 387420489 * z` (nonnegative). -/
def t (z : ℕ) : ℕ := 101008408 + 387420489 * z

theorem c_pos (w : ℕ) : 0 < c w := by unfold c; omega
theorem b_pos (z : ℕ) : 0 < b z := by unfold b; omega
theorem t_pos (z : ℕ) : 0 < t z := by unfold t; omega

/-- Substitution `w = 4 + 16z` in the donor form (exact). -/
theorem c_sub (z : ℕ) :
    c (4 + 16 * z) = 75402374226130 + 289207845356544 * z := by
  unfold c; ring

/-- `w = 4 + 16z` gives `w % 16 = 4`. -/
theorem w_mod (z : ℕ) : (4 + 16 * z) % 16 = 4 := by omega

/-- Pointwise criterion package (all predicates explicit):
Old(b) iff Rebooked seed; Shield(b) iff Seed(b) and
(Direct or qualifying Carry); Old(c) iff Seed(c) or unique
incoming Seed(b); Shield(c) iff [Old(c) and (Direct or Carry)]
or unique incoming Shield(b). -/
structure Criterion (Old Shield Seed Direct Carry Rebooked : ℕ → Prop)
    (w z : ℕ) : Prop where
  old_b : Old (b z) ↔ Rebooked (b z)
  shield_b : Shield (b z) ↔ Seed (b z) ∧ (Direct (b z) ∨ Carry (b z))
  old_c : Old (c w) ↔ Seed (c w) ∨ Seed (b z)
  shield_c : Shield (c w) ↔
    (Old (c w) ∧ (Direct (c w) ∨ Carry (c w))) ∨ Shield (b z)

theorem shield_c_of_shield_b {Old Shield Seed Direct Carry Rebooked : ℕ → Prop}
    {w z : ℕ} (h : Criterion Old Shield Seed Direct Carry Rebooked w z)
    (hb : Shield (b z)) : Shield (c w) :=
  h.shield_c.mpr (Or.inr hb)

theorem shield_b_of_seed_direct {Old Shield Seed Direct Carry Rebooked : ℕ → Prop}
    {w z : ℕ} (h : Criterion Old Shield Seed Direct Carry Rebooked w z)
    (hs : Seed (b z)) (hd : Direct (b z)) : Shield (b z) :=
  h.shield_b.mpr ⟨hs, Or.inl hd⟩

theorem old_c_of_seed_b {Old Shield Seed Direct Carry Rebooked : ℕ → Prop}
    {w z : ℕ} (h : Criterion Old Shield Seed Direct Carry Rebooked w z)
    (hs : Seed (b z)) : Old (c w) :=
  h.old_c.mpr (Or.inr hs)

/-- Transition uniqueness shape: any Transition into `c w`
forces the receipt parameters (explicit hypothesis form). -/
theorem transition_unique {Transition : ℕ → ℕ → Prop} {w : ℕ}
    (huniq : ∀ s : ℕ, Transition s (c w) →
      ∃ z : ℕ, w = 4 + 16 * z ∧ s = b z)
    {s : ℕ} (h : Transition s (c w)) :
    ∃ z : ℕ, w = 4 + 16 * z ∧ s = b z := huniq s h

/-- No catalogue Transition targets `b z` (explicit hypothesis
form): then no Transition into `c w` can be chained through b. -/
theorem no_chain_through_b {Transition : ℕ → ℕ → Prop} {z : ℕ}
    (hnone : ∀ s : ℕ, ¬ Transition s (b z)) (s : ℕ) :
    ¬ Transition s (b z) := hnone s

end CollatzConjecture.Clock38ShieldCriterion
