/-!
Exact height-two price of 163/226 mod 288 donors (n-5d63175417).

Standalone arithmetic core. Catalogue definitions (ThreeLow224RankWindow.W 1,
ThreeExtendedSkipRank.W, Free/bottom_left in TriplingNineStackedThree) are
ledger-heavy, so their branch facts enter as explicit hypotheses in
`price_of_branches`; everything residue/arithmetic is proved here.
Tier/weight/Bottom below copy the landed TriplingNineStackedThree definitions.
-/

namespace HeightTwoDonor163226Price

def tier (n : Nat) : Nat :=
  if n % 144 = 10 then 5
  else if n % 144 = 46 then 4
  else if n % 288 = 118 then 3
  else if n % 576 = 568 then 2
  else if n % 576 = 460 then 1
  else 0

def weight5 : Nat := 24583 * 2308 * 3073 * 3641 ^ 2

abbrev Bottom (n : Nat) : Prop := n % 288 = 244 ∨ n % 144 = 91 ∨ n % 288 = 82

/-- The exact rate W c / c for c ≡ 163 or 226 (mod 288). -/
def rate : Nat := 736797427125616178341347328000

theorem weight5_eq : weight5 = 2311397311328637532 := by decide

theorem rate_eq : rate = 1000 * 2097152 * 152 * weight5 := by
  unfold rate weight5; decide

/-- Residue facts: 1 mod 9, non-Bottom, tier 0, neither Special
(244 mod 288) nor Unscaled (91 mod 144 / 82 mod 288). -/
theorem residues {c : Nat} (hc : c % 288 = 163 ∨ c % 288 = 226) :
    c % 9 = 1 ∧ ¬ Bottom c ∧ tier c = 0 ∧ c % 288 ≠ 244 ∧
    c % 144 ≠ 91 ∧ c % 288 ≠ 82 := by
  have h9 : c % 9 = (c % 288) % 9 := by
    rw [Nat.mod_mod_of_dvd c (by decide : 9 ∣ 288)]
  have h144 : c % 144 = (c % 288) % 144 := by
    rw [Nat.mod_mod_of_dvd c (by decide : 144 ∣ 288)]
  have h576 : c % 576 = c % 288 ∨ c % 576 = c % 288 + 288 := by
    have h := Nat.mod_lt c (show 0 < 576 by decide)
    have h2 : c % 576 % 288 = c % 288 := by
      rw [Nat.mod_mod_of_dvd c (by decide : 288 ∣ 576)]
    omega
  rcases hc with hc | hc <;> simp only [hc] at h9 h144 h576 ⊢ <;>
    refine ⟨by omega, ?_, ?_, by omega, by omega, by omega⟩
  · rintro (h | h | h) <;> omega
  · unfold tier
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · rintro (h | h | h) <;> omega
  · unfold tier
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Not Free, from the landed `bottom_left` contrapositive
(Free → 1 mod 9 → tier 0 → Bottom), as explicit hypothesis. -/
theorem not_free_of_bottom_left {Free : Nat → Prop} {c : Nat}
    (bottom_left : ∀ n, Free n → n % 9 = 1 → tier n = 0 → Bottom n)
    (hc : c % 288 = 163 ∨ c % 288 = 226) : ¬ Free c := by
  obtain ⟨h9, hbot, htier, -⟩ := residues hc
  intro hf
  exact hbot (bottom_left c hf h9 htier)

/-- Exact price from the catalogue branch facts, as explicit hypotheses:
rank branch (not Free), ThreeExtended non-Bottom branch, and the
Low224 neither-Special-nor-Unscaled branch at L = 1. -/
theorem price_of_branches {W rank extended : Nat → Nat} {c : Nat}
    (_hc : c % 288 = 163 ∨ c % 288 = 226)
    (hrank : rank c = weight5 * (152 * c))
    (hext : extended c = 2097152 * rank c)
    (hW : W c = 1000 * extended c) :
    W c = rate * c := by
  rw [hW, hext, hrank, rate_eq]
  ac_rfl

/-- No discount > 152 against the caller rate 16384000:
even rate ≤ 152 * 107789 would be needed, and rate is far above. -/
theorem no_discount_152 : 152 * 107789 < rate ∧ 16384000 < 152 * 107790 := by
  unfold rate; constructor <;> decide

/-- Rate exceeds 10^22 times the caller rate 16384000. -/
theorem rate_huge : 10 ^ 22 * 16384000 < rate := by
  unfold rate; decide

end HeightTwoDonor163226Price

#print axioms HeightTwoDonor163226Price.residues
#print axioms HeightTwoDonor163226Price.price_of_branches
#print axioms HeightTwoDonor163226Price.no_discount_152
