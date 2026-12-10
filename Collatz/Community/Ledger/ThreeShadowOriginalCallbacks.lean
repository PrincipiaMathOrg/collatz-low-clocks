import Collatz.Community.Ledger.ThreeShadowAllCofactors
import Collatz.Community.Ledger.PhysicalShadowPlacement
import Collatz.Community.Ledger.OriginalCallbackMixedTower
import Collatz.Community.Ledger.ThreeProfilePaidRays

/-! # Explicit first-clock parents in the original mixed-row criterion -/
namespace CollatzConjecture.ThreeShadowOriginalCallbacks

open OriginalCallbackMixedTower
open private label_iterate from Collatz.Community.Ledger.ThreeProfilePaidRays

private theorem odd_of_phase (p t r u : ℕ) (ht : 0 < t) (hr : Odd r)
    (phase : (3^p*u) % 2^t = r) : Odd u := by
  have hrange : r < 2^t := phase ▸ Nat.mod_lt _ (Nat.two_pow_pos t)
  have congr : Nat.ModEq (2^t) (3^p*u) r :=
    phase.trans (Nat.mod_eq_of_lt hrange).symm
  have modTwo : (3^p*u) % 2 = r % 2 := congr.of_dvd (dvd_pow_self 2 ht.ne')
  have prod : Odd (3^p*u) := Nat.odd_iff.mpr (modTwo.trans (Nat.odd_iff.mp hr))
  exact (Nat.odd_mul.mp prod).2

private theorem callback_of_first {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B F : ℕ} (first : ThreePhysicalFirstMeetings.First B F) : P B ↔ P (9*B-1) :=
  (label_iterate (fun x _ => hp x) F B).trans
    ((Iff.of_eq (congrArg P first.1)).trans (label_iterate (fun x _ => hp x) F (9*B-1)).symm)

/-- Pointwise placement, first clock, and original mixed callback on row 224. -/
theorem row224 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (h u : ℕ) (hu : 0 < u) (h9 : 9 ∣ u)
    (phase : (3^(h+26)*u) % 2^32 = 818748825) :
    let B := 2^(51+h)*u-908
    (B+908).factorization 2 = 51+h ∧ ThreePhysicalFirstMeetings.First B (51+h+32) ∧
      ∃ k q : ℕ, B = 244+288*k ∧ q % 2 = 1 ∧ 56+72*k = 2^3*q ∧
        ¬ ((3 : ℕ) = 20 ∨ 22 ≤ 3) ∧ (P B ↔ P (9*B-1)) ∧
        (TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
          Mixed P 4 (61+72*k)) := by
  obtain ⟨valuation, k, q, atRow, odd, atHeight, unfunded⟩ :=
    PhysicalShadowPlacement.row224 h u hu h9 (odd_of_phase (h+26) 32 818748825 u (by decide) (by decide) phase)
  have first := ThreeShadowAllCofactors.row224 h u hu h9 phase
  have callback := callback_of_first hp first
  refine ⟨valuation, first, k, q, atRow, Nat.odd_iff.mp odd, atHeight, unfunded, callback, ?_⟩
  intro _
  exact (bottom_iff hp k).1.mp (by simpa only [atRow] using callback)

/-- Pointwise placement, first clock, and original mixed callback on row 303. -/
theorem row303 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (h u : ℕ) (hu : 0 < u) (h9 : 9 ∣ u)
    (phase : (3^(h+31)*u) % 2^18 = 7971) :
    let B := 2^(58+h)*u-485
    (B+485).factorization 2 = 58+h ∧ ThreePhysicalFirstMeetings.First B (58+h+18) ∧
      ∃ k q : ℕ, B = 91+144*k ∧ q % 2 = 1 ∧ 272+432*k = 2^4*q ∧
        ¬ ((4 : ℕ) = 37 ∨ 4 = 39 ∨ 41 ≤ 4) ∧ (P B ↔ P (9*B-1)) ∧
        (TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
          Mixed P 2 (91+144*k)) := by
  obtain ⟨valuation, k, q, atRow, odd, atHeight, unfunded⟩ :=
    PhysicalShadowPlacement.row303 h u hu h9 (odd_of_phase (h+31) 18 7971 u (by decide) (by decide) phase)
  have first := ThreeShadowAllCofactors.row303 h u hu h9 phase
  have callback := callback_of_first hp first
  refine ⟨valuation, first, k, q, atRow, Nat.odd_iff.mp odd, atHeight, unfunded, callback, ?_⟩
  intro _
  exact (bottom_iff hp k).2.1.mp (by simpa only [atRow] using callback)

/-- Pointwise placement, first clock, and original mixed callback on row 314. -/
theorem row314 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (h u : ℕ) (hu : 0 < u) (h9 : 9 ∣ u)
    (phase : (3^(h+44)*u) % 2^54 = 5054203067273963) :
    let B := 2^(82+h)*u-5102
    (B+5102).factorization 2 = 82+h ∧ ThreePhysicalFirstMeetings.First B (82+h+54) ∧
      ∃ k q : ℕ, B = 82+288*k ∧ q % 2 = 1 ∧ 46+162*k = 2^1*q ∧
        ¬ ((1 : ℕ) = 38 ∨ 1 = 40 ∨ 42 ≤ 1) ∧ (P B ↔ P (9*B-1)) ∧
        (TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
          Mixed P 3 (41+144*k)) := by
  obtain ⟨valuation, k, q, atRow, odd, atHeight, unfunded⟩ :=
    PhysicalShadowPlacement.row314 h u hu h9 (odd_of_phase (h+44) 54 5054203067273963 u (by decide) (by decide) phase)
  have first := ThreeShadowAllCofactors.row314 h u hu h9 phase
  have callback := callback_of_first hp first
  refine ⟨valuation, first, k, q, atRow, Nat.odd_iff.mp odd, atHeight, unfunded, callback, ?_⟩
  intro _
  exact (bottom_iff hp k).2.2.mp (by simpa only [atRow] using callback)

#print axioms row224
#print axioms row303
#print axioms row314

end CollatzConjecture.ThreeShadowOriginalCallbacks
