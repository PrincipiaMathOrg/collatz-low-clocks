import Mathlib

namespace CollatzConjecture.ResidualRemainingStatement

/-- Abstract residual `Remaining` interface, exactly as stated in the part:
`Remaining P` iff `P` is a Source, `P` is not Purchased, and the absence of
a Funded representation Below the rank of `P` implies `Q P`.

The predicates `Source`, `Purchased`, `FundedBelow`, and `Q`, and the rank
function, are explicit parameters.  Identifying them with the Row 314
residual family (and with `open_steps_iff`) is an unproved consumer input;
this file formalizes the statement shape and its logical consequences. -/
structure ResidualInterface (P : Type*) where
  Source : P → Prop
  Purchased : P → Prop
  FundedBelow : P → Prop
  Q : P → Prop
  rank : P → ℕ

namespace ResidualInterface

variable {P : Type*} (I : ResidualInterface P)

/-- The exact residual Remaining statement. -/
def Remaining (p : P) : Prop :=
  I.Source p ∧ ¬ I.Purchased p ∧ (¬ I.FundedBelow p → I.Q p)

theorem remaining_iff (p : P) :
    I.Remaining p ↔
      I.Source p ∧ ¬ I.Purchased p ∧ (¬ I.FundedBelow p → I.Q p) :=
  Iff.rfl

theorem remaining_source {p : P} (h : I.Remaining p) : I.Source p :=
  h.1

theorem remaining_not_purchased {p : P} (h : I.Remaining p) :
    ¬ I.Purchased p :=
  h.2.1

/-- With no Funded Below representation, a Remaining parent satisfies `Q`. -/
theorem remaining_q_of_no_funded_below {p : P} (h : I.Remaining p)
    (hf : ¬ I.FundedBelow p) : I.Q p :=
  h.2.2 hf

/-- Contrapositive: a Remaining parent failing `Q` must have a Funded
Below representation. -/
theorem funded_below_of_remaining_not_q {p : P} (h : I.Remaining p)
    (hq : ¬ I.Q p) : I.FundedBelow p := by
  by_contra hf
  exact hq (h.2.2 hf)

/-- Purchased parents are never Remaining. -/
theorem not_remaining_of_purchased {p : P} (h : I.Purchased p) :
    ¬ I.Remaining p :=
  fun hr => hr.2.1 h

/-- Non-Source parents are never Remaining. -/
theorem not_remaining_of_not_source {p : P} (h : ¬ I.Source p) :
    ¬ I.Remaining p :=
  fun hr => h hr.1

/-- Assembly: Source, not Purchased, and `Q` outright give Remaining,
whatever the Funded Below status. -/
theorem remaining_of_source_not_purchased_q {p : P}
    (hs : I.Source p) (hp : ¬ I.Purchased p) (hq : I.Q p) :
    I.Remaining p :=
  ⟨hs, hp, fun _ => hq⟩

/-- Assembly via a Funded Below representation: Source and not Purchased
suffice, since the implication is then vacuous. -/
theorem remaining_of_source_not_purchased_funded {p : P}
    (hs : I.Source p) (hp : ¬ I.Purchased p) (hf : I.FundedBelow p) :
    I.Remaining p :=
  ⟨hs, hp, fun hnf => absurd hf hnf⟩

/-- Dichotomy for a Source, unpurchased parent: it is Remaining exactly
when Funded Below holds or `Q` holds. -/
theorem remaining_iff_funded_or_q {p : P}
    (hs : I.Source p) (hp : ¬ I.Purchased p) :
    I.Remaining p ↔ I.FundedBelow p ∨ I.Q p := by
  constructor
  · intro hr
    by_cases hf : I.FundedBelow p
    · exact Or.inl hf
    · exact Or.inr (hr.2.2 hf)
  · intro h
    cases h with
    | inl hf => exact I.remaining_of_source_not_purchased_funded hs hp hf
    | inr hq => exact I.remaining_of_source_not_purchased_q hs hp hq

/-- Rank form: if every Funded representation of `p` has rank at least
`rank p` (so none is Below), a Remaining `p` satisfies `Q`.  The
identification of `FundedBelow` with lower-rank funded representations is
the explicit hypothesis `hbelow`. -/
theorem remaining_q_of_rank_floor {p : P} (h : I.Remaining p)
    (hbelow : I.FundedBelow p → ∃ q : P, I.rank q < I.rank p)
    (hfloor : ∀ q : P, I.rank p ≤ I.rank q) : I.Q p := by
  apply h.2.2
  intro hf
  obtain ⟨q, hq⟩ := hbelow hf
  exact absurd hq (not_lt.mpr (hfloor q))

end ResidualInterface

end CollatzConjecture.ResidualRemainingStatement
