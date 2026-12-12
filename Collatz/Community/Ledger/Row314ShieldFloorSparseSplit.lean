import Collatz.Community.Ledger.Row314ShieldFloor

/-! Split the ShieldFloor `Sparse` obligation into its two callbacks.

On the ShieldFloor rank (`Row314ShieldFloor.weight' Allowed L`, labelled
separate from the Row314Ray40ThreeGates common rank; no transfer claimed),
`Row314ShieldFloor.open_steps_iff_remaining'` reduces
`NoNontrivialCycle ∧ NoDivergentOrbit` (for `L > 2^77`) to
`Sparse (weight' Allowed L) Shield Kept' Checked ReachesOne`.
`Sparse` quantifies over `Tight Shield Kept' h`, which is by definition
the disjunction of the even-`h` Shield case and the `h % 8 = 7` Kept'
case. This file proves the exact split, with every guard verbatim
(`h % 32768 ≠ 20871`, `¬ Six h`, `¬ Paid (weight' Allowed L) h`,
`¬ Checked h`), so the two remaining callbacks can be assigned and
worked without re-deriving the obligation.

This discharges neither callback: the even-`h` height-one Shield Goal
and the nonspecial `h % 8 = 7` companion-five Kept' Goal both remain
unproved. See findings note `n-88f1ad3a05`. -/

namespace CollatzConjecture.Row314ShieldFloor

/-- `Sparse` on the ShieldFloor rank is exactly the conjunction of the
guarded even-`h` Shield callback and the guarded `h % 8 = 7` Kept'
callback, for every `L` and every predicate `P`. -/
theorem sparse_iff_callbacks (L : ℕ) (P : ℕ → Prop) :
    Row314TariffBottom.Sparse (weight' Row314MiddleFootprints.Allowed L)
        Row314TwoFamilyIndependentFootprints.Shield Kept'
        Row314TwoFamilyIndependentFootprints.Checked P ↔
      (∀ h : ℕ, h % 2 = 0 →
        Row314TwoFamilyIndependentFootprints.Shield
          (Row314TariffBottom.parent h) →
        h % 32768 ≠ 20871 → ¬ Row314CompSixCuts.Six h →
        ¬ Row314CommonRank.Paid (weight' Row314MiddleFootprints.Allowed L) h →
        ¬ Row314TwoFamilyIndependentFootprints.Checked h →
        Row314TariffBottom.Goal (weight' Row314MiddleFootprints.Allowed L)
          P h) ∧
      (∀ h : ℕ, h % 8 = 7 →
        Kept' (Row314TariffBottom.parent h) →
        h % 32768 ≠ 20871 → ¬ Row314CompSixCuts.Six h →
        ¬ Row314CommonRank.Paid (weight' Row314MiddleFootprints.Allowed L) h →
        ¬ Row314TwoFamilyIndependentFootprints.Checked h →
        Row314TariffBottom.Goal (weight' Row314MiddleFootprints.Allowed L)
          P h) := by
  unfold Row314TariffBottom.Sparse Row314TariffBottom.Tight
  constructor
  · intro sparse
    constructor
    · intro h heven hshield hspecial hsix hpaid hchecked
      exact sparse h (Or.inl ⟨heven, hshield⟩) hspecial hsix hpaid hchecked
    · intro h hseven hkept hspecial hsix hpaid hchecked
      exact sparse h (Or.inr ⟨hseven, hkept⟩) hspecial hsix hpaid hchecked
  · rintro ⟨even_callback, kept_callback⟩ h htight hspecial hsix hpaid hchecked
    rcases htight with ⟨heven, hshield⟩ | ⟨hseven, hkept⟩
    · exact even_callback h heven hshield hspecial hsix hpaid hchecked
    · exact kept_callback h hseven hkept hspecial hsix hpaid hchecked

/-- The two open steps, on the ShieldFloor rank, are exactly the two
guarded callbacks. Both callbacks remain unproved. -/
theorem open_steps_iff_callbacks {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      (∀ h : ℕ, h % 2 = 0 →
        Row314TwoFamilyIndependentFootprints.Shield
          (Row314TariffBottom.parent h) →
        h % 32768 ≠ 20871 → ¬ Row314CompSixCuts.Six h →
        ¬ Row314CommonRank.Paid (weight' Row314MiddleFootprints.Allowed L) h →
        ¬ Row314TwoFamilyIndependentFootprints.Checked h →
        Row314TariffBottom.Goal (weight' Row314MiddleFootprints.Allowed L)
          ReachesOne h) ∧
      (∀ h : ℕ, h % 8 = 7 →
        Kept' (Row314TariffBottom.parent h) →
        h % 32768 ≠ 20871 → ¬ Row314CompSixCuts.Six h →
        ¬ Row314CommonRank.Paid (weight' Row314MiddleFootprints.Allowed L) h →
        ¬ Row314TwoFamilyIndependentFootprints.Checked h →
        Row314TariffBottom.Goal (weight' Row314MiddleFootprints.Allowed L)
          ReachesOne h) :=
  (open_steps_iff_remaining' big).trans (sparse_iff_callbacks L ReachesOne)

#print axioms sparse_iff_callbacks
#print axioms open_steps_iff_callbacks

end CollatzConjecture.Row314ShieldFloor
