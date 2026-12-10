import Collatz.Community.Ledger.ThreeSeed314SameRank
import Collatz.Community.Ledger.ThreeRow303LowW303H31

/-! # The remaining Three callbacks after the whole odd-height 303 returns

DreamingOfClouds's same-W303 certificates close every compatible odd
cofactor at heights 31, 33, and 35. This consolidation removes precisely
those three whole families from the existing callback, preserving its
original caller and W303 budget. It retains the complete guarded seed-314
family at every depth and leaves the row-224 and row-314 clauses unchanged.
The remaining row-303 heights are 36, 34, 32, and at most 30.

No new finite search, rank conversion, or stronger induction hypothesis is
used. The remaining three callbacks are still required for convergence.
The coordinating root authored and checked this consumer directly.
-/

namespace CollatzConjecture.ThreeRemaining303AndSeed
open ThreeSaturated303ResidueRank

private theorem odd_quotient (a X n : ℕ)
    (eq : X = 2^a*n) (stop : ¬2^(a+1) ∣ X) : n%2=1 := by
  by_contra no
  have even : n%2=0 := by omega
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero even
  apply stop
  refine ⟨k, ?_⟩
  rw [eq, hk, pow_succ]
  ring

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
        ¬ ((2 ^ 37 ∣ 272 + 432 * i) ∨
          ((2 ^ 31 ∣ 272 + 432 * i) ∧ ¬ (2 ^ 32 ∣ 272 + 432 * i)) ∨
          ((2 ^ 33 ∣ 272 + 432 * i) ∧ ¬ (2 ^ 34 ∣ 272 + 432 * i)) ∨
          ((2 ^ 35 ∣ 272 + 432 * i) ∧ ¬ (2 ^ 36 ∣ 272 + 432 * i))) →
        TriplingAgreementBelowWith W303 P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ,
        ¬ ((2 ^ 38 ∣ 46 + 162 * h) ∨
          ((2 ^ 32 ∣ 46 + 162 * h) ∧ ¬ (2 ^ 33 ∣ 46 + 162 * h)) ∨
          ((2 ^ 34 ∣ 46 + 162 * h) ∧ ¬ (2 ^ 35 ∣ 46 + 162 * h)) ∨
          ((2 ^ 36 ∣ 46 + 162 * h) ∧ ¬ (2 ^ 37 ∣ 46 + 162 * h)) ∨
          (2 ^ 61 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧
            (3^(g+8)*w)%32=19)) →
        TriplingAgreementBelowWith W303 P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
           fun i _ _ => all _ (by omega) (by omega),
           fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨row224,row303,row314⟩
    apply (ThreeSeed314SameRank.residue_agreement_iff_remaining hp).mpr
    refine ⟨row224, ?_, row314⟩
    intro i missing below
    by_cases h31 : (2^31 ∣ 272+432*i) ∧ ¬(2^32 ∣ 272+432*i)
    · obtain ⟨⟨n, eq⟩, stop⟩ := h31
      exact ThreeRow303LowW303H31.q303_height31_W303 hp i n
        (odd_quotient 31 _ n eq stop) eq below
    by_cases h33 : (2^33 ∣ 272+432*i) ∧ ¬(2^34 ∣ 272+432*i)
    · obtain ⟨⟨n, eq⟩, stop⟩ := h33
      exact ThreeRow303LowW303H35H33.q303_height33_W303 hp i n
        (odd_quotient 33 _ n eq stop) eq below
    by_cases h35 : (2^35 ∣ 272+432*i) ∧ ¬(2^36 ∣ 272+432*i)
    · obtain ⟨⟨n, eq⟩, stop⟩ := h35
      exact ThreeRow303LowW303H35H33.q303_height35_W303 hp i n
        (odd_quotient 35 _ n eq stop) eq below
    apply row303 i _ below
    simp only [not_or]
    exact ⟨missing,h31,h33,h35⟩

#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeRemaining303AndSeed
