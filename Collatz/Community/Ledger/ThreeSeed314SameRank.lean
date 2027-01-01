import Collatz.Community.Ledger.ThreeHigh303Closure
import Collatz.Community.Ledger.ThreeSeedTower314

/-! # The unbounded seed-314 family at the current Three rank

The existing seed 278/3 gives two ordinary meets at every depth g. Its
row-224 helper costs at most 384 B, whereas the original row-314 parent
has price at least 243 x. The uniform inequality 3 B < x pays the helper
directly under the same W303 Below hypothesis. No old-rank Below is used.
The final criterion removes this entire guarded depth family from the
remaining row-314 callback, preserving the other two callbacks.
-/

namespace CollatzConjecture.ThreeSeed314SameRank

open TriplingNineStackedThree ThreeSaturated303ResidueRank
open private saturated_cap from Collatz.Community.Ledger.ThreeSaturated303ResidueRank

private theorem seed_price (x B U V : ℕ) (huv : U ≤ V)
    (hx : 3*x=278+4194304*V) (hb : B=1+6561*U) :
    384*B < 243*x := by omega

private theorem source_floor (h : ℕ) :
    243*(82+288*h) ≤ W303 (82+288*h) := by
  have off224 : (82+288*h)%288≠244 := by omega
  have off303 : (82+288*h)%144≠91 := by omega
  have unchanged : W303 (82+288*h)=residueRank (82+288*h) := by
    simp only [W303, off224, off303, false_and, or_self, ite_false]
  rw [unchanged,residueRank_314]
  split_ifs <;> omega

private theorem seed_payment {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) (h g w : ℕ)
    (hx : 3*(82+288*h)=278+4^(g+11)*w)
    (h32 : (3^(g+8)*w)%32=19)
    (below : TriplingAgreementBelowWith W303 P (82+288*h)) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  let B := 1+3^(g+8)*w
  have hrow : (278+4^(g+11)*w)%27=3 := by rw [←hx]; omega
  obtain ⟨_,hbr,hpos,_,_,_,_,_,_,_,meet⟩ :=
    ThreeSeedTower314.seed314 hp g w (82+288*h) B hrow h32 hx rfl
  have hunit : B%9=1 := by omega
  have h3 : B=1+6561*(3^g*w) := by dsimp [B]; ring
  have h4 : 3*(82+288*h)=278+4194304*(4^g*w) := by rw [hx]; ring
  have huv : 3^g*w ≤ 4^g*w :=
    Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by decide) g)
  apply meet.mpr
  apply below B hpos hunit
  calc W303 B ≤ 384*rank B := saturated_cap B
       _ = 384*B := by rw [ThreeOriginalPrices.rank_bottom B (Or.inl hbr)]
       _ < 243*(82+288*h) := seed_price _ B _ _ huv h4 h3
       _ ≤ W303 (82+288*h) := source_floor h

/-- The seed family is in the low own-height-2, companion-height-6 sector. -/
private theorem seed_heights (h g w : ℕ)
    (hx : 3*(82+288*h)=278+4^(g+11)*w) :
    (46+162*h)%8=4 ∧ (56+216*h)%128=64 := by
  have hh : 3*(82+288*h)=278+4194304*(4^g*w) := by rw [hx]; ring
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
    apply (ThreeHigh303Closure.residue_agreement_iff_remaining hp).mpr
    refine ⟨row224,row303,?_⟩
    intro h missing below
    by_cases seed : ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧
        (3^(g+8)*w)%32=19
    · obtain ⟨g,w,hx,h32⟩ := seed
      exact seed_payment hp h g w hx h32 below
    · apply row314 h _ below
      simp only [not_or] at missing ⊢
      exact ⟨missing.1,missing.2.1,missing.2.2.1,
        missing.2.2.2.1,missing.2.2.2.2,seed⟩

#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeSeed314SameRank
