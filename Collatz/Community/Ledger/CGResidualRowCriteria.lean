import Collatz.Community.Ledger.CGResidualRowPartition
import Collatz.Community.Ledger.CGSevenRowUnique

/-! Residual-row criteria for the conditional discount test
(notes n-2d3dd0019b, n-43c0fecfba).  Rows A and B are never
residual, and a row C-G helper is residual exactly when its
parameter lies outside the corresponding Merged Paid
progression(s).  This turns the collapsed/residual partition
into explicit parameter criteria.  Whether quotient uniqueness
holds, the necessity projection over all 71 forms, and the
unconditional full two iff statements remain open; no claim
that an unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGResidualRowCriteria
open CGCollapsedClassTwoIff (CollapsedClass)
open CGResidualRowPartition (ResidualRow)

/-- Row A is never residual. -/
theorem not_residual_A (t : ℕ) :
    ¬ ResidualRow (CGSixRowPriceIff.cA t)
      (CGSixRowPriceIff.wA t) :=
  fun residual => residual.2 (Or.inl ⟨t, rfl, rfl⟩)

/-- Row B is never residual. -/
theorem not_residual_B (t : ℕ) :
    ¬ ResidualRow (CGSixRowPriceIff.cB t)
      (CGSixRowPriceIff.wB t) :=
  fun residual => residual.2 (Or.inr (Or.inl ⟨t, rfl, rfl⟩))

/-- Row C is residual exactly off its Paid progression. -/
theorem residual_C_iff (t : ℕ) :
    ResidualRow (CGRowArithmetic.cC t) (CGRowArithmetic.wC t) ↔
      ¬ ∃ z, t = 195 + 512 * z := by
  constructor
  · intro residual hprog
    rcases hprog with ⟨z, rfl⟩
    exact residual.2 (Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩)))
  · intro hnot
    refine ⟨Or.inr (Or.inr (Or.inl ⟨t, rfl, rfl⟩)), fun hit => ?_⟩
    rcases hit with ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ |
      ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ |
      ⟨z, hc, hw⟩
    · exact CGSevenRowUnique.not_A_and_C ⟨z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_B_and_C ⟨z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact hnot ⟨z, CGSevenRowUnique.wC_inj hw⟩
    · exact CGSevenRowUnique.not_C_and_D ⟨t, rfl, rfl⟩
        ⟨291966710 + 536870912 * z, hc, hw⟩
    · exact CGSevenRowUnique.not_C_and_E ⟨t, rfl, rfl⟩
        ⟨2292411 + 8388608 * z, hc, hw⟩
    · exact CGSevenRowUnique.not_C_and_F ⟨t, rfl, rfl⟩
        ⟨7884817 + 8388608 * z, hc, hw⟩
    · exact CGSevenRowUnique.not_C_and_G ⟨t, rfl, rfl⟩
        ⟨10089 + 32768 * z, hc, hw⟩
    · exact CGSevenRowUnique.not_C_and_G ⟨t, rfl, rfl⟩
        ⟨17833 + 32768 * z, hc, hw⟩

/-- Row D is residual exactly off its Paid progression. -/
theorem residual_D_iff (t : ℕ) :
    ResidualRow (CGRowArithmetic.cD t) (CGRowArithmetic.wD t) ↔
      ¬ ∃ z, t = 291966710 + 536870912 * z := by
  constructor
  · intro residual hprog
    rcases hprog with ⟨z, rfl⟩
    exact residual.2
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩))))
  · intro hnot
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl, rfl⟩))),
      fun hit => ?_⟩
    rcases hit with ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ |
      ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ |
      ⟨z, hc, hw⟩
    · exact CGSevenRowUnique.not_A_and_D ⟨z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_B_and_D ⟨z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_C_and_D
        ⟨195 + 512 * z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact hnot ⟨z, CGSevenRowUnique.wD_inj hw⟩
    · exact CGSevenRowUnique.not_D_and_E ⟨t, rfl, rfl⟩
        ⟨2292411 + 8388608 * z, hc, hw⟩
    · exact CGSevenRowUnique.not_D_and_F ⟨t, rfl, rfl⟩
        ⟨7884817 + 8388608 * z, hc, hw⟩
    · exact CGSevenRowUnique.not_D_and_G ⟨t, rfl, rfl⟩
        ⟨10089 + 32768 * z, hc, hw⟩
    · exact CGSevenRowUnique.not_D_and_G ⟨t, rfl, rfl⟩
        ⟨17833 + 32768 * z, hc, hw⟩

/-- Row E is residual exactly off its Paid progression. -/
theorem residual_E_iff (t : ℕ) :
    ResidualRow (CGRowArithmetic.cE t) (CGRowArithmetic.wE t) ↔
      ¬ ∃ z, t = 2292411 + 8388608 * z := by
  constructor
  · intro residual hprog
    rcases hprog with ⟨z, rfl⟩
    exact residual.2
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩)))))
  · intro hnot
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl, rfl⟩)))),
      fun hit => ?_⟩
    rcases hit with ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ |
      ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ |
      ⟨z, hc, hw⟩
    · exact CGSevenRowUnique.not_A_and_E ⟨z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_B_and_E ⟨z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_C_and_E
        ⟨195 + 512 * z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_D_and_E
        ⟨291966710 + 536870912 * z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact hnot ⟨z, CGSevenRowUnique.wE_inj hw⟩
    · exact CGSevenRowUnique.not_E_and_F ⟨t, rfl, rfl⟩
        ⟨7884817 + 8388608 * z, hc, hw⟩
    · exact CGSevenRowUnique.not_E_and_G ⟨t, rfl, rfl⟩
        ⟨10089 + 32768 * z, hc, hw⟩
    · exact CGSevenRowUnique.not_E_and_G ⟨t, rfl, rfl⟩
        ⟨17833 + 32768 * z, hc, hw⟩

/-- Row F is residual exactly off its Paid progression. -/
theorem residual_F_iff (t : ℕ) :
    ResidualRow (CGRowArithmetic.cF t) (CGRowArithmetic.wF t) ↔
      ¬ ∃ z, t = 7884817 + 8388608 * z := by
  constructor
  · intro residual hprog
    rcases hprog with ⟨z, rfl⟩
    exact residual.2 (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨z, rfl, rfl⟩))))))
  · intro hnot
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨t, rfl, rfl⟩))))), fun hit => ?_⟩
    rcases hit with ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ |
      ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ |
      ⟨z, hc, hw⟩
    · exact CGSevenRowUnique.not_A_and_F ⟨z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_B_and_F ⟨z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_C_and_F
        ⟨195 + 512 * z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_D_and_F
        ⟨291966710 + 536870912 * z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_E_and_F
        ⟨2292411 + 8388608 * z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact hnot ⟨z, CGSevenRowUnique.wF_inj hw⟩
    · exact CGSevenRowUnique.not_F_and_G ⟨t, rfl, rfl⟩
        ⟨10089 + 32768 * z, hc, hw⟩
    · exact CGSevenRowUnique.not_F_and_G ⟨t, rfl, rfl⟩
        ⟨17833 + 32768 * z, hc, hw⟩

/-- Row G is residual exactly off both its Paid progressions. -/
theorem residual_G_iff (t : ℕ) :
    ResidualRow (CGRowArithmetic.cG t) (CGRowArithmetic.wG t) ↔
      ¬ ((∃ z, t = 10089 + 32768 * z) ∨
        ∃ z, t = 17833 + 32768 * z) := by
  constructor
  · intro residual hprog
    rcases hprog with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact residual.2 (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩)))))))
    · exact residual.2 (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨z, rfl, rfl⟩)))))))
  · intro hnot
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨t, rfl, rfl⟩))))), fun hit => ?_⟩
    rcases hit with ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ |
      ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ | ⟨z, hc, hw⟩ |
      ⟨z, hc, hw⟩
    · exact CGSevenRowUnique.not_A_and_G ⟨z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_B_and_G ⟨z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_C_and_G
        ⟨195 + 512 * z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_D_and_G
        ⟨291966710 + 536870912 * z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_E_and_G
        ⟨2292411 + 8388608 * z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact CGSevenRowUnique.not_F_and_G
        ⟨7884817 + 8388608 * z, hc, hw⟩ ⟨t, rfl, rfl⟩
    · exact hnot (Or.inl ⟨z, CGSevenRowUnique.wG_inj hw⟩)
    · exact hnot (Or.inr ⟨z, CGSevenRowUnique.wG_inj hw⟩)

#print axioms not_residual_A
#print axioms residual_C_iff
#print axioms residual_G_iff

end CollatzConjecture.CGResidualRowCriteria
