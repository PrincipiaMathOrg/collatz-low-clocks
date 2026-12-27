import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314Shield226Buyer

open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open ThreeHeightSixGateCertificates (value)

set_option maxRecDepth 10000

/-- The 226-buyer on the largest Ball 1 Shield class `v = 40 + 64*w'`
(`v` in `t = 95159 + 177147*v`, note n-b91d5aef51) is in `Shield` for
every `w'`.

Exact witnesses, uniform in `w'`:
* the buyer is gate `b729_54[16]` at parameter `80 + 128*w'`;
* its companion-six caller `b = 272347570 + 429981696*w'` is the
  `b729_54` book form at the same parameter, giving `Edge b buyer`;
* `b` is gate `b59049_41366[14]` at parameter `3 + 9*w'`, and
  `a = 1551104434 + 2448880128*w'` is that book's caller form at the
  same parameter, giving `Edge a b`, hence `CheapSix b` by the middle
  clause (`b % 4608 = 946`);
* the buyer is in the old Shield by the `LegacyH1` seed clause
  (`buyer % 576 = 82`, gate `b729_54[16]`, list `b729_54 ≠ b81_28`). -/
theorem shield_226_buyer_40_64 (w' : ℕ) :
    Shield (Row314TariffBottom.parent (226 + 512 * (95159 + 177147 * (40 + 64 * w')))) := by
  have hc : Row314TariffBottom.parent (226 + 512 * (95159 + 177147 * (40 + 64 * w')))
      = value ⟨14031830674, 13060694016⟩ (80 + 128 * w') := by
    show 82 + 288 * (226 + 512 * (95159 + 177147 * (40 + 64 * w')))
        = 14031830674 + 13060694016 * (80 + 128 * w')
    ring
  have hb : 272347570 + 429981696 * w' = value ⟨3609010, 3359232⟩ (80 + 128 * w') := by
    unfold value
    dsimp only
    ring
  have hb2 : 272347570 + 429981696 * w' = value ⟨129020338, 47775744⟩ (3 + 9 * w') := by
    unfold value
    dsimp only
    ring
  have ha : 1551104434 + 2448880128 * w' = value ⟨734811058, 272097792⟩ (3 + 9 * w') := by
    unfold value
    dsimp only
    ring
  have gate16_mem : (⟨⟨14031830674, 13060694016⟩, 13, false⟩ :
      ThreeHeightSixGateCertificates.Gate) ∈ Row314FootRank.b729_54 := by
    simp only [Row314FootRank.b729_54, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))))
  have gate14_mem : (⟨⟨129020338, 47775744⟩, 16, true⟩ :
      ThreeHeightSixGateCertificates.Gate) ∈ Row314FootRank.b59049_41366 := by
    simp only [Row314FootRank.b59049_41366, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))
  have edge_bc : Row314CarrySix.Edge (272347570 + 429981696 * w')
      (Row314TariffBottom.parent (226 + 512 * (95159 + 177147 * (40 + 64 * w')))) :=
    ⟨⟨3609010, 3359232⟩, Row314FootRank.b729_54, Row314CarrySix.Book.b729_54,
      ⟨⟨14031830674, 13060694016⟩, 13, false⟩, gate16_mem, 80 + 128 * w', hb, hc⟩
  have edge_ab : Row314CarrySix.Edge (1551104434 + 2448880128 * w')
      (272347570 + 429981696 * w') :=
    ⟨⟨734811058, 272097792⟩, Row314FootRank.b59049_41366,
      Row314CarrySix.Book.b59049_41366,
      ⟨⟨129020338, 47775744⟩, 16, true⟩, gate14_mem, 3 + 9 * w', ha, hb2⟩
  have cheap_b : CheapSix (272347570 + 429981696 * w') :=
    Or.inr (Or.inl ⟨by omega, 1551104434 + 2448880128 * w', edge_ab⟩)
  have legacy : Row314RebookCompSix.LegacyH1
      (Row314TariffBottom.parent (226 + 512 * (95159 + 177147 * (40 + 64 * w')))) := by
    refine ⟨by show (82 + 288 * (226 + 512 * (95159 + 177147 * (40 + 64 * w')))) % 576 = 82; omega,
      Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54, ?_,
      ⟨⟨14031830674, 13060694016⟩, 13, false⟩, gate16_mem, ?_⟩
    · decide +kernel
    · rw [hc]
      show (14031830674 + 13060694016 * (80 + 128 * w')) % 13060694016
          = 14031830674 % 13060694016
      exact Nat.add_mul_mod_self_left _ _ _
  exact Row314CarrySixShield.Shield.seed
    (Row314RebookedFootprints.Shield.seed (Or.inl legacy))
    (Or.inr ⟨272347570 + 429981696 * w', cheap_b, edge_bc⟩)

#print axioms shield_226_buyer_40_64

end CollatzConjecture.Row314Shield226Buyer
