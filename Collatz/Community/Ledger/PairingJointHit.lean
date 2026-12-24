import Mathlib

/-!
Pairing joint-hit finite-check core: joint hits split into self-meet
and cross hits; the stated finite values for `m ∈ {22,24,25}` and
`m = 26`, with `k = 1` only.

The gamma576/selfmeet class definitions and the script enumeration
producing the hit counts are caller hypotheses, not proved here.
Neither open Collatz step is discharged.
-/

namespace CollatzConjecture.PairingJointHit

open Finset

/-- Joint hits are the disjoint union of self-meet and cross hits:
counts add, with no double-count. -/
theorem joint_card {α : Type*} [DecidableEq α]
    (self cross : Finset α) (hdisj : Disjoint self cross) :
    (self ∪ cross).card = self.card + cross.card :=
  Finset.card_union_of_disjoint hdisj

/-- If there are no cross hits, every joint hit is a self-meet. -/
theorem joint_eq_self_of_no_cross {α : Type*} [DecidableEq α]
    (self cross : Finset α) (hcross : cross = ∅) :
    self ∪ cross = self := by
  rw [hcross, Finset.union_empty]

/-- Zero joint hits at each of `m = 22, 24, 25` (script values as
hypotheses): no pairing payment at those depths. -/
theorem zero_hits (hits : ℕ → ℕ)
    (h22 : hits 22 = 0) (h24 : hits 24 = 0) (h25 : hits 25 = 0)
    {m : ℕ} (hm : m = 22 ∨ m = 24 ∨ m = 25) : hits m = 0 := by
  rcases hm with rfl | rfl | rfl
  · exact h22
  · exact h24
  · exact h25

/-- At `m = 26` the two joint hits are exactly the self-meets:
cross hits contribute nothing. -/
theorem hits26_self_only {α : Type*} [DecidableEq α]
    (self cross : Finset α) (hdisj : Disjoint self cross)
    (hjoint : (self ∪ cross).card = 2) (hself : self.card = 2) :
    cross.card = 0 := by
  rw [joint_card self cross hdisj, hself] at hjoint
  omega

/-- `k = 1` only: a hit at depth `m ≤ 26` in the checked range
with `k ≥ 2` is impossible under the script classification
hypothesis. -/
theorem k_one_only (hit : ℕ → ℕ → Prop)
    (hclass : ∀ m k, m ≤ 26 → hit m k → k = 1)
    {m k : ℕ} (hm : m ≤ 26) (hhit : hit m k) : k = 1 :=
  hclass m k hm hhit

/-- Pairing: a fixed-point-free involution pairs each element
with a distinct partner; a nonempty such set has at least two
elements, and partners come in distinct pairs. -/
theorem involution_pairs {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinv : ∀ x ∈ s, f (f x) = x)
    (hfix : ∀ x ∈ s, f x ≠ x)
    {x : α} (hx : x ∈ s) :
    f x ∈ s ∧ f x ≠ x ∧ f (f x) = x ∧ 2 ≤ s.card := by
  refine ⟨hmem x hx, hfix x hx, hinv x hx, ?_⟩
  have hsub : ({x, f x} : Finset α) ⊆ s := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hx
    · exact hmem x hx
  have hcard : ({x, f x} : Finset α).card = 2 :=
    Finset.card_pair (Ne.symm (hfix x hx))
  calc 2 = ({x, f x} : Finset α).card := hcard.symm
    _ ≤ s.card := Finset.card_le_card hsub

/-- Checked-range summary packaging: zero hits at 22/24/25, two
self-meet hits at 26, no cross contribution at 26. -/
theorem checked_summary {α : Type*} [DecidableEq α]
    (hits : ℕ → ℕ) (self cross : Finset α)
    (hdisj : Disjoint self cross)
    (h22 : hits 22 = 0) (h24 : hits 24 = 0) (h25 : hits 25 = 0)
    (h26 : hits 26 = 2) (hself : self.card = 2)
    (hjoint : (self ∪ cross).card = hits 26) :
    hits 22 + hits 24 + hits 25 = 0 ∧ cross.card = 0 := by
  refine ⟨by rw [h22, h24, h25], ?_⟩
  rw [h26] at hjoint
  exact hits26_self_only self cross hdisj hjoint hself

end CollatzConjecture.PairingJointHit
