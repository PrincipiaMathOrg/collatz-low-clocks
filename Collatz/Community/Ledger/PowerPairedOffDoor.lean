import Mathlib

/-!
# Off a family plan's family, the key is the own bid (abstract form)

`PowerFamilyOrder.Plan` sets `key d` to the least bid, where a bid is the own
bid `2 * old d + 1` or an offer `2 * old v` from some `v` with `Offer v d`,
and every offer names a member of the family (`Offer v d → family d`).
`rank d = 10 * key d ^ 2 + min (grade d) (9 * key d)`.

This file states the consequences for a non-member `b` from exactly those two
facts (`BidShape`), so that it needs only Mathlib:
* `key_of_not_family`: `key b = 2 * old b + 1`;
* `rank_lt_iff`: the exact strict comparison `rank c < rank b`;
* `cheaper_of_not_family`: if also `old b ≤ old c` (for instance `c` fails and
  `Below old P b` would pay it otherwise), then `c` has an offer `v` that sets
  its key with `old v ≤ old b`, or `c` ties with `b` at `old` cost.

For `PowerDoorOrder.plan` (family = `PowerCofactorPaths.Door`, old =
`PowerDoorRank.rank`) the shape is `⟨plan.chosen, fun _ _ o => o.2.2.1⟩`; this is
the off-door branch of S46 Gap B (part m-bb16b0cf1045, note n-4fd2015192).
A version importing `PowerFamilyOrder` checked (11cd6d96efac49109efbafff82d24db4)
but cannot land: `Collatz.Community` already contains a copy of
`PowerHalfTable`, which `Collatz.Ledger.PowerFamilyOrder` also reaches.
-/

namespace CollatzConjecture.PowerPairedOffDoor

/-- The bid shape of a family plan. -/
structure BidShape (family : ℕ → Prop) (Offer : ℕ → ℕ → Prop) (old key : ℕ → ℕ) : Prop where
  chosen : ∀ d, key d = 2*old d+1 ∨ ∃ v, Offer v d ∧ key d = 2*old v
  member : ∀ v d, Offer v d → family d

variable {family : ℕ → Prop} {Offer : ℕ → ℕ → Prop} {old key grade : ℕ → ℕ} {b c : ℕ}

/-- The plan rank. -/
def rank (key grade : ℕ → ℕ) (d : ℕ) : ℕ := 10*key d^2 + min (grade d) (9*key d)

theorem rank_lt_of_key_lt (h : key c < key b) : rank key grade c < rank key grade b := by
  have lo := Nat.pow_le_pow_left (show key c+1 ≤ key b from h) 2
  rw [show (key c+1)^2=(key c)^2+2*key c+1 by ring] at lo
  have up := min_le_right (grade c) (9*key c)
  unfold rank
  omega

/-- Off the family the key is the own bid. -/
theorem key_of_not_family (S : BidShape family Offer old key) (h : ¬family b) :
    key b = 2*old b+1 := by
  rcases S.chosen b with e|⟨v,o,_⟩
  · exact e
  · exact (h (S.member v b o)).elim

/-- Exact comparison with a non-member: by key, then by `min grade (9 key)`. -/
theorem rank_lt_iff (S : BidShape family Offer old key) (h : ¬family b) :
    rank key grade c < rank key grade b ↔
      key c < 2*old b+1 ∨
      (key c = 2*old b+1 ∧
        min (grade c) (9*(2*old b+1)) < min (grade b) (9*(2*old b+1))) := by
  have k := key_of_not_family S h
  constructor
  · intro lt
    rcases lt_trichotomy (key c) (key b) with l|e|g
    · exact .inl (k ▸ l)
    · right
      refine ⟨e.trans k, ?_⟩
      have lt' := lt
      unfold rank at lt'
      rw [e, k] at lt'
      generalize 10*(2*old b+1)^2 = A at lt'
      omega
    · exact absurd lt (not_lt.mpr (rank_lt_of_key_lt g).le)
  · rintro (l|⟨e,m⟩)
    · exact rank_lt_of_key_lt (k ▸ l)
    · unfold rank
      rw [e, k]
      generalize 10*(2*old b+1)^2 = A
      omega

/-- A `c` strictly cheaper than a non-member `b`, with `old b ≤ old c`: an offer
`v` sets `c`'s key with `old v ≤ old b`, or `c` ties with `b` at `old` cost. -/
theorem cheaper_of_not_family (S : BidShape family Offer old key) (h : ¬family b)
    (notlow : old b ≤ old c) (lt : rank key grade c < rank key grade b) :
    (∃ v, Offer v c ∧ key c = 2*old v ∧ old v ≤ old b) ∨
    (old c = old b ∧
      min (grade c) (9*(2*old b+1)) < min (grade b) (9*(2*old b+1))) := by
  rcases (rank_lt_iff S h).mp lt with l|⟨e,m⟩
  · rcases S.chosen c with e'|⟨v,o,e'⟩
    · exfalso
      omega
    · exact .inl ⟨v,o,e',by omega⟩
  · rcases S.chosen c with e'|⟨v,o,e'⟩
    · exact .inr ⟨by omega, m⟩
    · exfalso
      omega

#print axioms rank_lt_of_key_lt
#print axioms key_of_not_family
#print axioms rank_lt_iff
#print axioms cheaper_of_not_family
end CollatzConjecture.PowerPairedOffDoor
