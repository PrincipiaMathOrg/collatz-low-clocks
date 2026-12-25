import Collatz.Community.Ledger.CGNotExtra
/-! Stock cost comparison for rows C-G of the 71 pure binary-slope
helper forms (notes n-2d3dd0019b, n-43c0fecfba). The parent fee is
at most `2^65` on C-F (Foot, middle charge) and `1` on G (Floor),
while the helper fee is at least `2^96` off Shield (grade factor).
Since parent < helper coefficientwise, the old-weight cost
comparison holds on every row given not-Shield of the helper.
Hence Discounted on C-G follows from not-Paid, terminal and
not-Shield. Not-Shield, terminal, necessity projection and the
two iff statements remain open. -/
namespace CollatzConjecture.CGCost

theorem live_parent {h : ℕ} (guard : Row314CommonRank.Guard h) :
    ThreeRow224Price.Live (Row314CommonRank.parent h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, guard⟩), Or.inr (by
    unfold Row314CommonRank.parent; omega)⟩

theorem guard_two_mul (t : ℕ) : Row314CommonRank.Guard (2 * t) := by
  intro bad
  rcases bad with own | comp | ⟨g, w, eq, _⟩
  · change (64 : ℕ) ∣ 46 + 162 * (2 * t) at own
    omega
  · change (128 : ℕ) ∣ 56 + 216 * (2 * t) at comp
    omega
  · have div : (4 : ℕ) ^ 3 ∣ 4 ^ (g + 11) := pow_dvd_pow 4 (by omega)
    obtain ⟨m, hm⟩ := div
    norm_num at hm
    rw [hm, Nat.mul_assoc] at eq
    change 3 * (82 + 288 * (2 * t)) = 278 + 64 * (m * w) at eq
    omega

theorem live_of_own_one {c : ℕ} (own : Row314OwnTwoLift.OwnOne c) :
    ThreeRow224Price.Live c := by
  have eq : c = Row314CommonRank.parent (2 * (c / 576)) := by
    unfold Row314OwnTwoLift.OwnOne at own
    unfold Row314CommonRank.parent
    omega
  rw [eq]
  exact live_parent (guard_two_mul _)

theorem oldWeight_eq {b : ℕ} (live : ThreeRow224Price.Live b)
    (row : b % 288 = 82) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee b =
      Row314TwoFamilyIndependentPointed.fee b * b :=
  ThreeRow314Price.at_open314 live row

theorem fee_parent_le_of_foot {h : ℕ} (h8 : h % 8 = 7)
    (raised : ¬ Row314OwnThreeFourFive.Raised
      (Row314CommonRank.parent h))
    (foot : Row314FootRank.Foot (Row314CommonRank.parent h)) :
    Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent h) ≤ 2 ^ 65 := by
  have five : Row314CommonRank.parent h % 2304 = 2098 := by
    unfold Row314CommonRank.parent
    omega
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six _ (by omega),
    Row314FlexiblePrice.at_not_one _ (by omega)]
  exact Row314StratifiedPrice.of_foot _ five raised foot

theorem not_raised_C (t : ℕ) :
    ¬ Row314OwnThreeFourFive.Raised
      (Row314CommonRank.parent (CGWholeClassMergers.hC t)) := by
  have e : Row314CommonRank.parent (CGWholeClassMergers.hC t) =
      1186354 + 9437184 *
        (147321945427244638 + 205195258022068224 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hC
    ring
  intro hit
  rcases hit with e1 | e1 | e1 | e1 <;> omega

theorem not_raised_D (t : ℕ) :
    ¬ Row314OwnThreeFourFive.Raised
      (Row314CommonRank.parent (CGWholeClassMergers.hD t)) := by
  have e : Row314CommonRank.parent (CGWholeClassMergers.hD t) =
      644914 + 9437184 *
        (22620237889001366199 + 28047626830891450368 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hD
    ring
  intro hit
  rcases hit with e1 | e1 | e1 | e1 <;> omega

theorem not_raised_E (t : ℕ) :
    ¬ Row314OwnThreeFourFive.Raised
      (Row314CommonRank.parent (CGWholeClassMergers.hE t)) := by
  have e : Row314CommonRank.parent (CGWholeClassMergers.hE t) =
      4766770 + 9437184 *
        (100017340864840434 + 102597629011034112 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hE
    ring
  intro hit
  rcases hit with e1 | e1 | e1 | e1 <;> omega

theorem not_raised_F (t : ℕ) :
    ¬ Row314OwnThreeFourFive.Raised
      (Row314CommonRank.parent (CGWholeClassMergers.hF t)) := by
  have e : Row314CommonRank.parent (CGWholeClassMergers.hF t) =
      4766770 + 9437184 *
        (31618921524151026 + 102597629011034112 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hF
    ring
  intro hit
  rcases hit with e1 | e1 | e1 | e1 <;> omega

theorem not_raised_G (t : ℕ) :
    ¬ Row314OwnThreeFourFive.Raised
      (Row314CommonRank.parent (CGWholeClassMergers.hG t)) := by
  have e : Row314CommonRank.parent (CGWholeClassMergers.hG t) =
      2119474 + 9437184 *
        (248789302994604050246003 + 327147519355517877092352 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hG
    ring
  intro hit
  rcases hit with e1 | e1 | e1 | e1 <;> omega


theorem fee_parent_G (t : ℕ) :
    Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hG t)) = 1 := by
  have five : Row314CommonRank.parent (CGWholeClassMergers.hG t) % 2304 =
      2098 := by
    have h8 := (CGRowArithmetic.row_G t).2.2.2.1
    unfold Row314CommonRank.parent
    omega
  have raised := not_raised_G t
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six _ (by omega),
    Row314FlexiblePrice.at_not_one _ (by omega)]
  exact Row314StratifiedPrice.at_floor _ five raised
    (CGTightG.keep_G t) (CGTightG.floor_G t)

theorem fee_ge_of_not_shield {c : ℕ} (one : c % 576 = 82)
    (off : ¬ Row314TwoFamilyIndependentFootprints.Shield c) :
    2 ^ 96 ≤ Row314TwoFamilyIndependentPointed.fee c := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six _ (by omega),
    Row314FlexiblePrice.at_grade _ one off]
  unfold Row314FootRank.factor
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cost_of {h c : ℕ} (guard : Row314CommonRank.Guard h)
    (own : Row314OwnTwoLift.OwnOne c)
    (fee_parent : Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent h) ≤ 2 ^ 65)
    (off : ¬ Row314TwoFamilyIndependentFootprints.Shield c)
    (lt : Row314CommonRank.parent h < c) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent h) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee c := by
  rw [oldWeight_eq (live_parent guard) (by
        unfold Row314CommonRank.parent; omega),
    oldWeight_eq (live_of_own_one own) (by have h1 := own.1; omega)]
  calc Row314TwoFamilyIndependentPointed.fee
          (Row314CommonRank.parent h) *
        Row314CommonRank.parent h
      ≤ 2 ^ 65 * c :=
        Nat.mul_le_mul fee_parent lt.le
    _ ≤ 2 ^ 96 * c :=
        Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ Row314TwoFamilyIndependentPointed.fee c * c :=
        Nat.mul_le_mul_right c (fee_ge_of_not_shield own.1 off)

theorem parent_lt_cC (t : ℕ) :
    Row314CommonRank.parent (CGWholeClassMergers.hC t) <
      CGRowArithmetic.cC t := by
  have e : CGRowArithmetic.cC t =
      Row314CommonRank.parent (CGWholeClassMergers.hC t) +
        (1138833014844634827684582240 +
          1586207225592875273007661056 * t) := by
    unfold CGRowArithmetic.cC CGRowArithmetic.wC
      CGWholeClassMergers.hC Row314CommonRank.parent
    ring
  rw [e]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem cost_C (t : ℕ)
    (off : ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cC t)) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hC t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cC t) :=
  cost_of (CGResidualArithmetic.guard_C t)
    (CGResidualArithmetic.own_one_C t)
    (fee_parent_le_of_foot (CGRowArithmetic.row_C t).2.2.2.1
      (not_raised_C t) (CGTightFoot.foot_C t)) off (parent_lt_cC t)

theorem discounted_C (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hC t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hC t)
      (CGRowArithmetic.cC t))
    (off : ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cC t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cC t) :=
  CGNotExtra.discounted_C t unpaid term (cost_C t off)

theorem parent_lt_cD (t : ℕ) :
    Row314CommonRank.parent (CGWholeClassMergers.hD t) <
      CGRowArithmetic.cD t := by
  have e : CGRowArithmetic.cD t =
      Row314CommonRank.parent (CGWholeClassMergers.hD t) +
        (68951245107575622510252295200 +
          85495068698766418871347838976 * t) := by
    unfold CGRowArithmetic.cD CGRowArithmetic.wD
      CGWholeClassMergers.hD Row314CommonRank.parent
    ring
  rw [e]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem cost_D (t : ℕ)
    (off : ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cD t)) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hD t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cD t) :=
  cost_of (CGResidualArithmetic.guard_D t)
    (CGResidualArithmetic.own_one_D t)
    (fee_parent_le_of_foot (CGRowArithmetic.row_D t).2.2.2.1
      (not_raised_D t) (CGTightFoot.foot_D t)) off (parent_lt_cD t)

theorem discounted_D (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hD t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hD t)
      (CGRowArithmetic.cD t))
    (off : ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cD t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cD t) :=
  CGNotExtra.discounted_D t unpaid term (cost_D t off)

theorem parent_lt_cE (t : ℕ) :
    Row314CommonRank.parent (CGWholeClassMergers.hE t) <
      CGRowArithmetic.cE t := by
  have e : CGRowArithmetic.cE t =
      Row314CommonRank.parent (CGWholeClassMergers.hE t) +
        (6607174342525528177452384 +
          6777628920586068616544256 * t) := by
    unfold CGRowArithmetic.cE CGRowArithmetic.wE
      CGWholeClassMergers.hE Row314CommonRank.parent
    ring
  rw [e]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem cost_E (t : ℕ)
    (off : ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cE t)) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hE t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cE t) :=
  cost_of (CGResidualArithmetic.guard_E t)
    (CGResidualArithmetic.own_one_E t)
    (fee_parent_le_of_foot (CGRowArithmetic.row_E t).2.2.2.1
      (not_raised_E t) (CGTightFoot.foot_E t)) off (parent_lt_cE t)

theorem discounted_E (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hE t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hE t)
      (CGRowArithmetic.cE t))
    (off : ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cE t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cE t) :=
  CGNotExtra.discounted_E t unpaid term (cost_E t off)

theorem parent_lt_cF (t : ℕ) :
    Row314CommonRank.parent (CGWholeClassMergers.hF t) <
      CGRowArithmetic.cF t := by
  have e : CGRowArithmetic.cF t =
      Row314CommonRank.parent (CGWholeClassMergers.hF t) +
        (2088755062134815766422880 +
          6777628920586068616544256 * t) := by
    unfold CGRowArithmetic.cF CGRowArithmetic.wF
      CGWholeClassMergers.hF Row314CommonRank.parent
    ring
  rw [e]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem cost_F (t : ℕ)
    (off : ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cF t)) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hF t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cF t) :=
  cost_of (CGResidualArithmetic.guard_F t)
    (CGResidualArithmetic.own_one_F t)
    (fee_parent_le_of_foot (CGRowArithmetic.row_F t).2.2.2.1
      (not_raised_F t) (CGTightFoot.foot_F t)) off (parent_lt_cF t)

theorem discounted_F (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hF t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hF t)
      (CGRowArithmetic.cF t))
    (off : ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cF t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cF t) :=
  CGNotExtra.discounted_F t unpaid term (cost_F t off)

theorem parent_lt_cG (t : ℕ) :
    Row314CommonRank.parent (CGWholeClassMergers.hG t) <
      CGRowArithmetic.cG t := by
  have e : CGRowArithmetic.cG t =
      Row314CommonRank.parent (CGWholeClassMergers.hG t) +
        (16435093007142806005217443865184 +
          21611459347111085349869375717376 * t) := by
    unfold CGRowArithmetic.cG CGRowArithmetic.wG
      CGWholeClassMergers.hG Row314CommonRank.parent
    ring
  rw [e]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem cost_G (t : ℕ)
    (off : ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cG t)) :
    Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hG t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cG t) :=
  cost_of (CGResidualArithmetic.guard_G t)
    (CGResidualArithmetic.own_one_G t)
    (fee_parent_G t ▸ (by decide : (1 : ℕ) ≤ 2 ^ 65)) off (parent_lt_cG t)

theorem discounted_G (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hG t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hG t)
      (CGRowArithmetic.cG t))
    (off : ¬ Row314TwoFamilyIndependentFootprints.Shield
      (CGRowArithmetic.cG t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cG t) :=
  CGNotExtra.discounted_G t unpaid term (cost_G t off)

#print axioms fee_parent_le_of_foot
#print axioms fee_parent_G
#print axioms fee_ge_of_not_shield
#print axioms cost_C
#print axioms cost_G
#print axioms discounted_G
end CollatzConjecture.CGCost
