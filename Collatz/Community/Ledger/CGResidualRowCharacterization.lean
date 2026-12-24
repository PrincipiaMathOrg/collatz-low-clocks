import Collatz.Community.Ledger.CGResidualRowCriteria

/-! Residual-row characterization for the conditional discount
test (notes n-2d3dd0019b, n-43c0fecfba).  A helper is residual
exactly when it lies on one of rows C-G with its parameter
outside the corresponding Merged Paid progression(s); rows A
and B never occur.  Equivalently each row criterion is a single
congruence condition on the parameter.  Hence any unpaid-row
witness, and under quotient uniqueness any Discounted or
strictly cheaper seven-row helper, lies in one of these explicit
residual cases.  Whether quotient uniqueness holds, the
necessity projection over all 71 forms, and the unconditional
full two iff statements remain open; no claim that an
unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGResidualRowCharacterization
open Row314BatchPointed (Discounted weight)
open CGWitnessQuotientUnique (QuotientUnique)
open CGResidualRowPartition (ResidualRow)

/-- The explicit residual cases: rows C-G off their Paid
progression(s). -/
def ResidualCases (c w : ℕ) : Prop :=
  (∃ t, c = CGRowArithmetic.cC t ∧ w = CGRowArithmetic.wC t ∧
    ¬ ∃ z, t = 195 + 512 * z) ∨
  (∃ t, c = CGRowArithmetic.cD t ∧ w = CGRowArithmetic.wD t ∧
    ¬ ∃ z, t = 291966710 + 536870912 * z) ∨
  (∃ t, c = CGRowArithmetic.cE t ∧ w = CGRowArithmetic.wE t ∧
    ¬ ∃ z, t = 2292411 + 8388608 * z) ∨
  (∃ t, c = CGRowArithmetic.cF t ∧ w = CGRowArithmetic.wF t ∧
    ¬ ∃ z, t = 7884817 + 8388608 * z) ∨
  (∃ t, c = CGRowArithmetic.cG t ∧ w = CGRowArithmetic.wG t ∧
    ¬ ((∃ z, t = 10089 + 32768 * z) ∨
      ∃ z, t = 17833 + 32768 * z))

/-- A helper is residual exactly in the explicit C-G cases. -/
theorem residual_iff_cases {c w : ℕ} :
    ResidualRow c w ↔ ResidualCases c w := by
  constructor
  · intro residual
    rcases residual.1 with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ |
      ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ |
      ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
    · exact absurd residual (CGResidualRowCriteria.not_residual_A t)
    · exact absurd residual (CGResidualRowCriteria.not_residual_B t)
    · exact Or.inl ⟨t, rfl, rfl,
        (CGResidualRowCriteria.residual_C_iff t).1 residual⟩
    · exact Or.inr (Or.inl ⟨t, rfl, rfl,
        (CGResidualRowCriteria.residual_D_iff t).1 residual⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t, rfl, rfl,
        (CGResidualRowCriteria.residual_E_iff t).1 residual⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl, rfl,
        (CGResidualRowCriteria.residual_F_iff t).1 residual⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, rfl, rfl,
        (CGResidualRowCriteria.residual_G_iff t).1 residual⟩)))
  · rintro (⟨t, rfl, rfl, hoff⟩ | ⟨t, rfl, rfl, hoff⟩ |
      ⟨t, rfl, rfl, hoff⟩ | ⟨t, rfl, rfl, hoff⟩ |
      ⟨t, rfl, rfl, hoff⟩)
    · exact (CGResidualRowCriteria.residual_C_iff t).2 hoff
    · exact (CGResidualRowCriteria.residual_D_iff t).2 hoff
    · exact (CGResidualRowCriteria.residual_E_iff t).2 hoff
    · exact (CGResidualRowCriteria.residual_F_iff t).2 hoff
    · exact (CGResidualRowCriteria.residual_G_iff t).2 hoff

/-- Off a progression with start below the modulus is one
congruence condition. -/
theorem not_mem_progression_iff_mod_ne {a m t : ℕ}
    (ha : a < m) :
    (¬ ∃ z, t = a + m * z) ↔ t % m ≠ a := by
  constructor
  · intro hoff hmod
    apply hoff
    refine ⟨t / m, ?_⟩
    have h := Nat.div_add_mod t m
    omega
  · intro hne h
    rcases h with ⟨z, hz⟩
    apply hne
    rw [hz, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

/-- Row C is residual exactly when `t % 512 ≠ 195`. -/
theorem residual_C_mod_iff (t : ℕ) :
    ResidualRow (CGRowArithmetic.cC t) (CGRowArithmetic.wC t) ↔
      t % 512 ≠ 195 :=
  (CGResidualRowCriteria.residual_C_iff t).trans
    (not_mem_progression_iff_mod_ne (by norm_num))

/-- Row D is residual exactly when
`t % 536870912 ≠ 291966710`. -/
theorem residual_D_mod_iff (t : ℕ) :
    ResidualRow (CGRowArithmetic.cD t) (CGRowArithmetic.wD t) ↔
      t % 536870912 ≠ 291966710 :=
  (CGResidualRowCriteria.residual_D_iff t).trans
    (not_mem_progression_iff_mod_ne (by norm_num))

/-- Row E is residual exactly when `t % 8388608 ≠ 2292411`. -/
theorem residual_E_mod_iff (t : ℕ) :
    ResidualRow (CGRowArithmetic.cE t) (CGRowArithmetic.wE t) ↔
      t % 8388608 ≠ 2292411 :=
  (CGResidualRowCriteria.residual_E_iff t).trans
    (not_mem_progression_iff_mod_ne (by norm_num))

/-- Row F is residual exactly when `t % 8388608 ≠ 7884817`. -/
theorem residual_F_mod_iff (t : ℕ) :
    ResidualRow (CGRowArithmetic.cF t) (CGRowArithmetic.wF t) ↔
      t % 8388608 ≠ 7884817 :=
  (CGResidualRowCriteria.residual_F_iff t).trans
    (not_mem_progression_iff_mod_ne (by norm_num))

/-- Row G is residual exactly when `t % 32768` is neither
10089 nor 17833. -/
theorem residual_G_mod_iff (t : ℕ) :
    ResidualRow (CGRowArithmetic.cG t) (CGRowArithmetic.wG t) ↔
      t % 32768 ≠ 10089 ∧ t % 32768 ≠ 17833 := by
  rw [CGResidualRowCriteria.residual_G_iff]
  constructor
  · intro hoff
    constructor
    · exact (not_mem_progression_iff_mod_ne (by norm_num)).1
        (fun h => hoff (Or.inl h))
    · exact (not_mem_progression_iff_mod_ne (by norm_num)).1
        (fun h => hoff (Or.inr h))
  · rintro ⟨h1, h2⟩ (h | h)
    · exact (not_mem_progression_iff_mod_ne (by norm_num)).2 h1 h
    · exact (not_mem_progression_iff_mod_ne (by norm_num)).2 h2 h

/-- Any unpaid-row witness lies in an explicit residual case. -/
theorem cases_of_unpaidRow {c w : ℕ}
    (unpaid : CGWitnessSufficiency.UnpaidRow c w) :
    ResidualCases c w :=
  residual_iff_cases.1
    (CGResidualRowPartition.residual_of_unpaidRow unpaid)

/-- Under quotient uniqueness, a Discounted seven-row helper
lies in an explicit residual case. -/
theorem cases_of_discounted_of_quotientUnique {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w)
    (disc : Discounted c) (quot : QuotientUnique c) :
    ResidualCases c w :=
  residual_iff_cases.1
    (CGResidualRowPartition.residual_of_discounted_of_quotientUnique
      hit disc quot)

/-- Under quotient uniqueness, a strictly cheaper seven-row
helper lies in an explicit residual case. -/
theorem cases_of_cheaper_of_quotientUnique {c w : ℕ}
    (hit : CGSevenRowPriceIff.SevenRow c w)
    (cheaper : weight c < weight (CGRowArithmetic.buyer w))
    (quot : QuotientUnique c) :
    ResidualCases c w :=
  residual_iff_cases.1
    (CGResidualRowPartition.residual_of_cheaper_of_quotientUnique
      hit cheaper quot)

#print axioms residual_iff_cases
#print axioms residual_C_mod_iff
#print axioms residual_G_mod_iff
#print axioms cases_of_unpaidRow
#print axioms cases_of_cheaper_of_quotientUnique

end CollatzConjecture.CGResidualRowCharacterization
