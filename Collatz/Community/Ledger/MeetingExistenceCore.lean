import Mathlib

/- Arbitrary-delay row-zero survival: meeting-existence
composition core. Second staged slice of lean-6460230c7b54,
following the landed ArbitraryDelayLiveTransfer (transfer
lemmas not duplicated here). Existence of meetings/priced
iterates at every missing parent, the n-90342a5c48 ray
construction, unconditional SourceRule, and StepOnS itself
are NOT established here. This file proves the composition
layer the handoff names: if meetings exist at every parent
(with arbitrary, unbounded clocks) and the transfer
interface holds, then Live/Q hold universally; priced
iterate existence composes similarly; and no fixed clock
bound is needed in the quantifier structure.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.MeetingExistenceCore

/-- Universal composition: meeting existence at every
parent plus a transfer rule gives the conclusion at every
parent. Clocks u, v are existentially quantified per
parent with no fixed bound. -/
theorem universal_of_meeting_existence
    {Parent : Type} {Live Q : Parent → Prop}
    {Meet : Parent → ℕ → ℕ → Prop}
    (hexists : ∀ p, ∃ u v, v ≤ u ∧ Meet p u v)
    (htransfer : ∀ p u v, v ≤ u → Meet p u v → Live p ∧ Q p) :
    ∀ p, Live p ∧ Q p := by
  intro p
  obtain ⟨u, v, hle, hmeet⟩ := hexists p
  exact htransfer p u v hle hmeet

/-- Priced-iterate composition: existence of priced
iterates at every parent plus the priced-to-Q rule gives
Q universally. -/
theorem q_of_priced_existence
    {Parent : Type} {Q : Parent → Prop}
    {Priced : Parent → ℕ → ℕ → Prop}
    (hexists : ∀ p, ∃ a b, Priced p a b)
    (hrule : ∀ p a b, Priced p a b → Q p) :
    ∀ p, Q p := by
  intro p
  obtain ⟨a, b, h⟩ := hexists p
  exact hrule p a b h

/-- No fixed bound needed: the existence statement with
unbounded clocks is implied by, but strictly weaker in
form than, any bounded-clock version; stated as: bounded
existence (clocks <= N) gives unbounded existence. -/
theorem bounded_implies_unbounded
    {Parent : Type} {Meet : Parent → ℕ → ℕ → Prop} {N : ℕ}
    (h : ∀ p, ∃ u v, u ≤ N ∧ v ≤ u ∧ Meet p u v) :
    ∀ p, ∃ u v, v ≤ u ∧ Meet p u v := by
  intro p
  obtain ⟨u, v, -, hle, hmeet⟩ := h p
  exact ⟨u, v, hle, hmeet⟩

/-- Family arithmetic from the part: c = 10 + 144 (s+1)
is strictly below B = 10 + 144 k when s + 1 < k, and
4c - 1 < 4B - 1 (smaller buyer). -/
theorem smaller_buyer {s k : ℕ} (h : s + 1 < k) :
    10 + 144 * (s + 1) < 10 + 144 * k ∧
    4 * (10 + 144 * (s + 1)) - 1 < 4 * (10 + 144 * k) - 1 := by
  constructor <;> omega

/-- Price threshold arithmetic: priced at most B / 196609
with B positive gives a strict drop below B (196609 > 1),
the descent shape priced iterates must supply. -/
theorem priced_drop {x B : ℝ} (hB : 0 < B)
    (hx : x ≤ B / 196609) : x < B := by
  have h : B / 196609 < B := by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 196609)]
    linarith
  linarith

end CollatzConjecture.MeetingExistenceCore
