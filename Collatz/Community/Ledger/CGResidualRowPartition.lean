import Collatz.Community.Ledger.CGCollapsedClassTwoIff
import Collatz.Community.Ledger.CGSevenRowUnique

/-! Residual-row partition for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba).  A seven-row helper is
either in a collapsed class (rows A/B or one of the six Merged
Paid classes on rows C-G, where the unpaid-row witness is false
outright) or residual.  Hence any unpaid-row witness, and under
quotient uniqueness any Discounted or strictly cheaper seven-row
helper, must be residual; rows C-G at parameter 0 are residual
examples.  Whether quotient uniqueness holds, the necessity
projection over all 71 forms, and the unconditional full two iff
statements remain open; no claim that an unpaid-row witness is
satisfiable. -/
namespace CollatzConjecture.CGResidualRowPartition
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGCollapsedClassTwoIff (CollapsedClass)

/-- A residual seven-row helper: seven-row but in no collapsed
class. -/
def ResidualRow (c w : ℕ) : Prop :=
  CGSevenRowPriceIff.SevenRow c w ∧ ¬ CollapsedClass c w

/-- Every seven-row helper is collapsed or residual. -/
theorem sevenRow_iff_collapsed_or_residual {c w : ℕ} :
    CGSevenRowPriceIff.SevenRow c w ↔
      CollapsedClass c w ∨ ResidualRow c w := by
  constructor
  · intro hit
    by_cases collapsed : CollapsedClass c w
    · exact Or.inl collapsed
    · exact Or.inr ⟨hit, collapsed⟩
  · rintro (collapsed | ⟨hit, -⟩)
    · exact CGCollapsedClassTwoIff.sevenRow_of_collapsedClass collapsed
    · exact hit

/-- No helper is both collapsed and residual. -/
theorem not_collapsed_and_residual {c w : ℕ}
    (collapsed : CollapsedClass c w) (residual : ResidualRow c w) :
    False :=
  residual.2 collapsed

/-- A seven-row helper that is not residual is collapsed. -/
theorem collapsed_of_sevenRow_not_residual {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w)
    (notResidual : ¬ ResidualRow c w) :
    CollapsedClass c w := by
  rcases (sevenRow_iff_collapsed_or_residual.1 hit) with
    collapsed | residual
  · exact collapsed
  · exact absurd residual notResidual

/-- Any unpaid-row witness is residual. -/
theorem residual_of_unpaidRow {c w : ℕ}
    (unpaid : CGWitnessSufficiency.UnpaidRow c w) :
    ResidualRow c w :=
  ⟨CGSevenRowPriceIff.sevenRow_of_unpaidRow unpaid,
    fun collapsed =>
      CGCollapsedClassTwoIff.not_unpaidRow_of_collapsedClass
        collapsed unpaid⟩

/-- Under quotient uniqueness, a Discounted seven-row helper is
residual. -/
theorem residual_of_discounted_of_quotientUnique {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w)
    (disc : Discounted c) (quot : QuotientUnique c) :
    ResidualRow c w := by
  rcases (sevenRow_iff_collapsed_or_residual.1 hit) with
    collapsed | residual
  · exact absurd disc
      ((CGCollapsedClassTwoIff.quotientUnique_iff_not_discounted_of_collapsedClass
        collapsed).1 quot)
  · exact residual

/-- Under quotient uniqueness, a strictly cheaper seven-row
helper is residual. -/
theorem residual_of_cheaper_of_quotientUnique {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w)
    (cheaper : weight c < weight (CGRowArithmetic.buyer w))
    (quot : QuotientUnique c) :
    ResidualRow c w := by
  rcases (sevenRow_iff_collapsed_or_residual.1 hit) with
    collapsed | residual
  · exact absurd cheaper
      ((CGCollapsedClassTwoIff.quotientUnique_iff_not_cheaper_of_collapsedClass
        collapsed).1 quot)
  · exact residual

/-- Row C at parameter 0 is residual: it is a seven-row helper
outside every collapsed class. -/
theorem residual_C_zero :
    ResidualRow (CGRowArithmetic.cC 0) (CGRowArithmetic.wC 0) := by
  refine ⟨Or.inr (Or.inr (Or.inl ⟨0, rfl, rfl⟩)), fun hit => ?_⟩
  rcases hit with ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩
  · exact CGSevenRowUnique.not_A_and_C ⟨t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_B_and_C ⟨t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · have h := CGSevenRowUnique.wC_inj hw
    omega
  · exact CGSevenRowUnique.not_C_and_D ⟨0, rfl, rfl⟩ ⟨291966710 + 536870912 * t, hc, hw⟩
  · exact CGSevenRowUnique.not_C_and_E ⟨0, rfl, rfl⟩ ⟨2292411 + 8388608 * t, hc, hw⟩
  · exact CGSevenRowUnique.not_C_and_F ⟨0, rfl, rfl⟩ ⟨7884817 + 8388608 * t, hc, hw⟩
  · exact CGSevenRowUnique.not_C_and_G ⟨0, rfl, rfl⟩ ⟨10089 + 32768 * t, hc, hw⟩
  · exact CGSevenRowUnique.not_C_and_G ⟨0, rfl, rfl⟩ ⟨17833 + 32768 * t, hc, hw⟩

/-- Row D at parameter 0 is residual: it is a seven-row helper
outside every collapsed class. -/
theorem residual_D_zero :
    ResidualRow (CGRowArithmetic.cD 0) (CGRowArithmetic.wD 0) := by
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl, rfl⟩))), fun hit => ?_⟩
  rcases hit with ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩
  · exact CGSevenRowUnique.not_A_and_D ⟨t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_B_and_D ⟨t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_C_and_D ⟨195 + 512 * t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · have h := CGSevenRowUnique.wD_inj hw
    omega
  · exact CGSevenRowUnique.not_D_and_E ⟨0, rfl, rfl⟩ ⟨2292411 + 8388608 * t, hc, hw⟩
  · exact CGSevenRowUnique.not_D_and_F ⟨0, rfl, rfl⟩ ⟨7884817 + 8388608 * t, hc, hw⟩
  · exact CGSevenRowUnique.not_D_and_G ⟨0, rfl, rfl⟩ ⟨10089 + 32768 * t, hc, hw⟩
  · exact CGSevenRowUnique.not_D_and_G ⟨0, rfl, rfl⟩ ⟨17833 + 32768 * t, hc, hw⟩

/-- Row E at parameter 0 is residual: it is a seven-row helper
outside every collapsed class. -/
theorem residual_E_zero :
    ResidualRow (CGRowArithmetic.cE 0) (CGRowArithmetic.wE 0) := by
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl, rfl⟩)))), fun hit => ?_⟩
  rcases hit with ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩
  · exact CGSevenRowUnique.not_A_and_E ⟨t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_B_and_E ⟨t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_C_and_E ⟨195 + 512 * t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_D_and_E ⟨291966710 + 536870912 * t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · have h := CGSevenRowUnique.wE_inj hw
    omega
  · exact CGSevenRowUnique.not_E_and_F ⟨0, rfl, rfl⟩ ⟨7884817 + 8388608 * t, hc, hw⟩
  · exact CGSevenRowUnique.not_E_and_G ⟨0, rfl, rfl⟩ ⟨10089 + 32768 * t, hc, hw⟩
  · exact CGSevenRowUnique.not_E_and_G ⟨0, rfl, rfl⟩ ⟨17833 + 32768 * t, hc, hw⟩

/-- Row F at parameter 0 is residual: it is a seven-row helper
outside every collapsed class. -/
theorem residual_F_zero :
    ResidualRow (CGRowArithmetic.cF 0) (CGRowArithmetic.wF 0) := by
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl, rfl⟩))))), fun hit => ?_⟩
  rcases hit with ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩
  · exact CGSevenRowUnique.not_A_and_F ⟨t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_B_and_F ⟨t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_C_and_F ⟨195 + 512 * t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_D_and_F ⟨291966710 + 536870912 * t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_E_and_F ⟨2292411 + 8388608 * t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · have h := CGSevenRowUnique.wF_inj hw
    omega
  · exact CGSevenRowUnique.not_F_and_G ⟨0, rfl, rfl⟩ ⟨10089 + 32768 * t, hc, hw⟩
  · exact CGSevenRowUnique.not_F_and_G ⟨0, rfl, rfl⟩ ⟨17833 + 32768 * t, hc, hw⟩

/-- Row G at parameter 0 is residual: it is a seven-row helper
outside every collapsed class. -/
theorem residual_G_zero :
    ResidualRow (CGRowArithmetic.cG 0) (CGRowArithmetic.wG 0) := by
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, rfl, rfl⟩))))), fun hit => ?_⟩
  rcases hit with ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩ | ⟨t, hc, hw⟩
  · exact CGSevenRowUnique.not_A_and_G ⟨t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_B_and_G ⟨t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_C_and_G ⟨195 + 512 * t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_D_and_G ⟨291966710 + 536870912 * t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_E_and_G ⟨2292411 + 8388608 * t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · exact CGSevenRowUnique.not_F_and_G ⟨7884817 + 8388608 * t, hc, hw⟩ ⟨0, rfl, rfl⟩
  · have h := CGSevenRowUnique.wG_inj hw
    omega
  · have h := CGSevenRowUnique.wG_inj hw
    omega
#print axioms sevenRow_iff_collapsed_or_residual
#print axioms not_collapsed_and_residual
#print axioms collapsed_of_sevenRow_not_residual
#print axioms residual_of_unpaidRow
#print axioms residual_of_discounted_of_quotientUnique
#print axioms residual_of_cheaper_of_quotientUnique
#print axioms residual_C_zero
#print axioms residual_G_zero

end CollatzConjecture.CGResidualRowPartition
