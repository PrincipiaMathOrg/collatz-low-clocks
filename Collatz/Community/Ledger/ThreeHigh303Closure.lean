import Collatz.Community.Ledger.ThreeExact38SameCaller

/-! # The remaining three callbacks after exact height38

Kelvin Leung's accepted same-caller proof closes the exact-height-38 gap.
Together with the previously accepted W303 reduction, every row303 input
whose address is divisible by 2^37 is now paid. The rank and the row224
and row314 obligations are unchanged. This consumer was authored and
checked directly by the coordinating root.
-/

namespace CollatzConjecture.ThreeHigh303Closure
open ThreeSaturated303ResidueRank

private theorem odd_quotient (a n : ℕ) (eq : a=2^38*n) (stop : ¬2^39 ∣ a) :
    n%2=1 := by
  by_contra no
  have even : n%2=0 := by omega
  obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero even
  apply stop
  refine ⟨v, ?_⟩
  norm_num at eq ⊢
  omega

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 →
      (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ,
        ¬ (((2 ^ 20 ∣ 56 + 72 * k) ∧ ¬ (2 ^ 21 ∣ 56 + 72 * k)) ∨
          (2 ^ 22 ∣ 56 + 72 * k)) →
        TriplingAgreementBelowWith W303 P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ,
        ¬ (2 ^ 37 ∣ 272 + 432 * i) →
        TriplingAgreementBelowWith W303 P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ,
        ¬ ((2 ^ 38 ∣ 46 + 162 * h) ∨
          ((2 ^ 32 ∣ 46 + 162 * h) ∧ ¬ (2 ^ 33 ∣ 46 + 162 * h)) ∨
          ((2 ^ 34 ∣ 46 + 162 * h) ∧ ¬ (2 ^ 35 ∣ 46 + 162 * h)) ∨
          ((2 ^ 36 ∣ 46 + 162 * h) ∧ ¬ (2 ^ 37 ∣ 46 + 162 * h)) ∨
          (2 ^ 61 ∣ 56 + 216 * h)) →
        TriplingAgreementBelowWith W303 P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
           fun i _ _ => all _ (by omega) (by omega),
           fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨row224,row303,row314⟩
    apply (ThreeSaturated303ResidueRank.residue_agreement_iff_remaining hp).mpr
    refine ⟨row224, ?_, row314⟩
    intro i missing below
    by_cases high : 2^37 ∣ 272+432*i
    · have at38 : 2^38 ∣ 272+432*i := by
        by_contra no
        exact missing (Or.inl ⟨high,no⟩)
      have not39 : ¬(2^39 ∣ 272+432*i) := fun yes => missing (Or.inr yes)
      obtain ⟨n,eq⟩ := at38
      exact ThreeExact38SameCaller.exact38 hp i n (odd_quotient _ _ eq not39) eq below
    · exact row303 i high below

#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeHigh303Closure
