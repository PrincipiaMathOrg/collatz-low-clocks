import Collatz.Community.Ledger.CGResidualArithmetic
/-! Tight (Foot/Keep) certificates for rows C-F of the 71 pure
binary-slope helper forms (notes n-2d3dd0019b, n-43c0fecfba), plus
the G source Foot certificate. Hence Residual/Discounted on C-F
follow from only not-Extra, not-Paid, terminal and cost inputs.
G Tight, not-Extra, terminal and cost remain open. -/
namespace CollatzConjecture.CGTightFoot

theorem foot_C (t : ℕ) :
    Row314FootRank.Foot (Row314CommonRank.parent (CGWholeClassMergers.hC t)) := by
  refine ⟨Row314FootRank.b729_558, Row314FootRank.CompanionBook.of729_558,
    ⟨⟨133306930, 75497472⟩, 23, false⟩, by simp [Row314FootRank.b729_558], ?_⟩
  have e : Row314CommonRank.parent (CGWholeClassMergers.hC t) =
      57809458 + 75497472 * (18415243178405579 + 25649407252758528 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hC
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem tight_C (t : ℕ) :
    Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hC t) := by
  refine Or.inr ⟨(CGRowArithmetic.row_C t).2.2.2.1, ?_⟩
  exact Row314JointPrice.keep_of_foot (foot_C t)

theorem residual_C (t : ℕ)
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hC t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hC t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hC t) :=
  CGResidualArithmetic.residual_C t (tight_C t) extra unpaid

theorem discounted_C (t : ℕ)
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hC t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hC t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hC t)
      (CGRowArithmetic.cC t))
    (cost : Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hC t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cC t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cC t) :=
  CGResidualArithmetic.discounted_C t (tight_C t) extra unpaid term cost

theorem foot_D (t : ℕ) :
    Row314FootRank.Foot (Row314CommonRank.parent (CGWholeClassMergers.hD t)) := by
  refine ⟨Row314FootRank.b6561_4974, Row314FootRank.CompanionBook.of6561_4974,
    ⟨⟨51665909554, 29386561536⟩, 11, false⟩, by simp [Row314FootRank.b6561_4974], ?_⟩
  have e : Row314CommonRank.parent (CGWholeClassMergers.hD t) =
      22279348018 + 29386561536 * (7264250593617917 + 9007199254740992 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hD
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem tight_D (t : ℕ) :
    Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hD t) := by
  refine Or.inr ⟨(CGRowArithmetic.row_D t).2.2.2.1, ?_⟩
  exact Row314JointPrice.keep_of_foot (foot_D t)

theorem residual_D (t : ℕ)
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hD t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hD t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hD t) :=
  CGResidualArithmetic.residual_D t (tight_D t) extra unpaid

theorem discounted_D (t : ℕ)
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hD t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hD t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hD t)
      (CGRowArithmetic.cD t))
    (cost : Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hD t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cD t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cD t) :=
  CGResidualArithmetic.discounted_D t (tight_D t) extra unpaid term cost

theorem foot_E (t : ℕ) :
    Row314FootRank.Foot (Row314CommonRank.parent (CGWholeClassMergers.hE t)) := by
  refine ⟨Row314FootRank.b19683_2243, Row314FootRank.CompanionBook.of19683_2243,
    ⟨⟨478985266, 429981696⟩, 16, false⟩, by simp [Row314FootRank.b19683_2243], ?_⟩
  have e : Row314CommonRank.parent (CGWholeClassMergers.hE t) =
      49003570 + 429981696 * (2195167975085661 + 2251799813685248 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hE
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem tight_E (t : ℕ) :
    Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hE t) := by
  refine Or.inr ⟨(CGRowArithmetic.row_E t).2.2.2.1, ?_⟩
  exact Row314JointPrice.keep_of_foot (foot_E t)

theorem residual_E (t : ℕ)
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hE t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hE t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hE t) :=
  CGResidualArithmetic.residual_E t (tight_E t) extra unpaid

theorem discounted_E (t : ℕ)
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hE t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hE t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hE t)
      (CGRowArithmetic.cE t))
    (cost : Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hE t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cE t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cE t) :=
  CGResidualArithmetic.discounted_E t (tight_E t) extra unpaid term cost

theorem foot_F (t : ℕ) :
    Row314FootRank.Foot (Row314CommonRank.parent (CGWholeClassMergers.hF t)) := by
  refine ⟨Row314FootRank.b19683_15365, Row314FootRank.CompanionBook.of19683_15365,
    ⟨⟨765639730, 429981696⟩, 16, false⟩, by simp [Row314FootRank.b19683_15365], ?_⟩
  have e : Row314CommonRank.parent (CGWholeClassMergers.hF t) =
      335658034 + 429981696 * (693968099295495 + 2251799813685248 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hF
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

theorem tight_F (t : ℕ) :
    Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hF t) := by
  refine Or.inr ⟨(CGRowArithmetic.row_F t).2.2.2.1, ?_⟩
  exact Row314JointPrice.keep_of_foot (foot_F t)

theorem residual_F (t : ℕ)
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hF t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hF t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hF t) :=
  CGResidualArithmetic.residual_F t (tight_F t) extra unpaid

theorem discounted_F (t : ℕ)
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hF t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hF t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hF t)
      (CGRowArithmetic.cF t))
    (cost : Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hF t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cF t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cF t) :=
  CGResidualArithmetic.discounted_F t (tight_F t) extra unpaid term cost

def srcG (t : ℕ) : ℕ :=
  4173991874829918985452049235602 + 5488624596091704215839841452032 * t

theorem srcG_relation (t : ℕ) :
    9 * srcG t = 16 * Row314CommonRank.parent (CGWholeClassMergers.hG t) + 2 ∧
    Row314CommonRank.parent (CGWholeClassMergers.hG t) % 82944 = 36658 := by
  constructor
  · unfold srcG Row314CommonRank.parent CGWholeClassMergers.hG
    ring
  · have e : Row314CommonRank.parent (CGWholeClassMergers.hG t) =
        36658 + 82944 * (28306694029608283050211922 + 37222117757783367349174272 * t) := by
      unfold Row314CommonRank.parent CGWholeClassMergers.hG
      ring
    rw [e, Nat.add_mul_mod_self_left]

theorem foot_srcG (t : ℕ) : Row314FootRank.Foot (srcG t) := by
  refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894,
    ⟨⟨492454744210, 297538935552⟩, 8, false⟩, by simp [Row314FootRank.b19683_12894], ?_⟩
  have e : srcG t =
      194915808658 + 297538935552 * (14028388812664965547 + 18446744073709551616 * t) := by
    unfold srcG
    ring
  rw [e, Nat.add_mul_mod_self_left]
  norm_num

#print axioms tight_C
#print axioms discounted_F
#print axioms foot_srcG
end CollatzConjecture.CGTightFoot
