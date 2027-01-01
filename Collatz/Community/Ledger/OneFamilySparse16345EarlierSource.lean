import Collatz.Community.Ledger.OneFamilySparse15063Direct

namespace CollatzConjecture.OneFamilySparse16345EarlierSource
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct

abbrev issuing (u : ℕ) := 4224543+2985984*u

/-- The two distinct clocks concern actual positive ordinary starts and need no price assumption. -/
theorem phase_two (j : ℕ) :
    0 < 9548447+8388608*j ∧ 9548447+8388608*j < issuing (2+3*j) ∧
    shortcutStep^[7] (issuing (2+3*j)) = shortcutStep^[18] (9548447+8388608*j) := by
  have base : issuing (2+3*j) = 10196511+8957952*j := by unfold issuing; omega
  rw [base]
  refine ⟨by omega,by omega,?_⟩
  exact (row 10196511 8957952 7 58072322 51018336 j (by decide) (by decide +kernel)).trans
    (row 9548447 8388608 18 58072322 51018336 j (by decide) (by decide +kernel)).symm

theorem phase_four (j : ℕ) :
    0 < 13458535+67108864*j ∧ 13458535+67108864*j < issuing (4+27*j) ∧
    shortcutStep^[7] (issuing (4+27*j)) = shortcutStep^[21] (13458535+67108864*j) := by
  have base : issuing (4+27*j) = 16168479+80621568*j := by unfold issuing; omega
  rw [base]
  refine ⟨by omega,by omega,?_⟩
  exact (row 16168479 80621568 7 92084546 459165024 j (by decide) (by decide +kernel)).trans
    (row 13458535 67108864 21 92084546 459165024 j (by decide) (by decide +kernel)).symm

/-- Supplies the literal conclusion of SourceRule for every invariant, even without any Q gate. -/
theorem descent {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ)
  (phase : u%3=2 ∨ u%27=4) : ∃ y, 0 < y ∧ y < issuing u ∧ (P (issuing u) ↔ P y) := by
  rcases phase with a|a
  · have e : u=2+3*(u/3) := by omega
    obtain ⟨hy,ly,eq⟩ := phase_two (u/3)
    rw [←e] at ly eq
    exact ⟨_,hy,ly,move inv eq⟩
  · have e : u=4+27*(u/27) := by omega
    obtain ⟨hy,ly,eq⟩ := phase_four (u/27)
    rw [←e] at ly eq
    exact ⟨_,hy,ly,move inv eq⟩

theorem rivals {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (v j : ℕ) (orig : v=236 ∨ v=38 ∨ v=119) :
    ∃ y, 0 < y ∧ y < issuing (v+243*j) ∧ (P (issuing (v+243*j)) ↔ P y) := by
  apply descent inv; left; omega

#print axioms phase_two
#print axioms phase_four
#print axioms rivals
end CollatzConjecture.OneFamilySparse16345EarlierSource
