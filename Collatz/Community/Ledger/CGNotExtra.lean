import Collatz.Community.Ledger.CGExtraParity
/-! Not-Extra for rows C-G of the 71 pure binary-slope helper forms
(notes n-2d3dd0019b, n-43c0fecfba), discharging the two remaining
Extra inputs left by `CGExtraParity`.

Cells: every StratDirect (41), StratDirectMore (5) and VirtualLocal
(7) cell has v = a + m*z with (a + m*z) % 864 avoiding the row
residues {770, 183, 532, 87} of v = (h-7)/8 on rows C-G.
BatchCovered: every one of the 191 DirectChain callers has slope
divisible by 2^24 and constant residue mod 2^24 avoiding the row
parent residues; each row parent is constant mod 2^24.
Hence Extra is false on all of C-G, Residual follows from not-Paid
alone, and Discounted from not-Paid, terminal and cost.
Terminal, cost, necessity projection and the two iff statements
remain open. -/
namespace CollatzConjecture.CGNotExtra

set_option maxHeartbeats 3200000 in
theorem not_stratDirect_of_mod864 {A X : ℕ → Prop} {G : ℕ → ℕ} {v : ℕ}
    (hv : v % 864 = 770 ∨ v % 864 = 183 ∨ v % 864 = 532 ∨ v % 864 = 87) :
    ¬ Row314StratDirect.Cells A X G v := by
  intro hit
  cases hit <;> omega

theorem not_stratDirectMore_of_mod864 {A X : ℕ → Prop} {G : ℕ → ℕ} {v : ℕ}
    (hv : v % 864 = 770 ∨ v % 864 = 183 ∨ v % 864 = 532 ∨ v % 864 = 87) :
    ¬ Row314StratDirectMore.Cells A X G v := by
  intro hit
  cases hit <;> omega

theorem not_virtual_of_mod864 {A X : ℕ → Prop} {G : ℕ → ℕ} {v : ℕ}
    (hv : v % 864 = 770 ∨ v % 864 = 183 ∨ v % 864 = 532 ∨ v % 864 = 87) :
    ¬ Row314VirtualLocalRays.Cells A X G v := by
  intro hit
  cases hit <;> omega

theorem not_cells_of_mod864 {h v : ℕ} (heq : h = 7 + 8 * v)
    (hv : v % 864 = 770 ∨ v % 864 = 183 ∨ v % 864 = 532 ∨ v % 864 = 87) :
    ¬ CGExtraParity.Cells h := by
  rintro ⟨w, hw, hit⟩
  have hvw : v = w := by omega
  subst hvw
  rcases hit with hit | hit
  · rcases hit with hit | hit
    · exact not_stratDirect_of_mod864 hv hit
    · exact not_stratDirectMore_of_mod864 hv hit
  · exact not_virtual_of_mod864 hv hit

set_option maxRecDepth 20000 in
theorem batch_residues :
    Row314DirectChainPriceTable.batch.all (fun C =>
      decide (C.caller.1 % 16777216 ≠ 15866418 ∧
        C.caller.1 % 16777216 ≠ 16373554 ∧
        C.caller.1 % 16777216 ≠ 6863922 ∧
        C.caller.1 % 16777216 ≠ 13653810 ∧
        C.caller.2 % 16777216 = 0)) = true := by
  decide +kernel

theorem not_batch_of_mod {h : ℕ}
    (hh : Row314CommonRank.parent h % 16777216 = 15866418 ∨
      Row314CommonRank.parent h % 16777216 = 16373554 ∨
      Row314CommonRank.parent h % 16777216 = 6863922 ∨
      Row314CommonRank.parent h % 16777216 = 13653810) :
    ¬ Row314BatchPointed.BatchCovered h := by
  rintro ⟨C, member, z, eq⟩
  have ck := List.all_eq_true.mp batch_residues C member
  simp only [decide_eq_true_eq] at ck
  obtain ⟨k, hk⟩ : 16777216 ∣ C.caller.2 := Nat.dvd_of_mod_eq_zero ck.2.2.2.2
  have hval : ThreeHeightSixGateCertificates.value C.caller z % 16777216 =
      C.caller.1 % 16777216 := by
    unfold ThreeHeightSixGateCertificates.value
    rw [hk]
    have e : C.caller.1 + 16777216 * k * z =
        C.caller.1 + 16777216 * (k * z) := by ring
    rw [e, Nat.add_mul_mod_self_left]
  rw [eq, hval] at hh
  rcases hh with hh | hh | hh | hh
  · exact ck.1 hh
  · exact ck.2.1 hh
  · exact ck.2.2.1 hh
  · exact ck.2.2.2.1 hh


theorem not_cells_C (t : ℕ) :
    ¬ CGExtraParity.Cells (CGWholeClassMergers.hC t) := by
  apply not_cells_of_mod864 (v := 770 + 864 * (698415148692122728 + 972777519512027136 * t))
  · unfold CGWholeClassMergers.hC
    ring
  · rw [Nat.add_mul_mod_self_left]
    exact Or.inl rfl

theorem not_batch_C (t : ℕ) :
    ¬ Row314BatchPointed.BatchCovered (CGWholeClassMergers.hC t) := by
  apply not_batch_of_mod
  have e : Row314CommonRank.parent (CGWholeClassMergers.hC t) =
      15866418 + 16777216 * (82868594302825108 + 115422332637413376 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hC
    ring
  rw [e, Nat.add_mul_mod_self_left]
  exact Or.inl rfl

theorem not_extra_C (t : ℕ) :
    ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hC t) :=
  CGExtraParity.not_extra_of (CGRowArithmetic.row_C t).2.2.2.1
    (not_cells_C t) (not_batch_C t)

theorem residual_C (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hC t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hC t) :=
  CGExtraParity.residual_C t (not_cells_C t) (not_batch_C t) unpaid

theorem discounted_C (t : ℕ)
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
  CGTightFoot.discounted_C t (not_extra_C t) unpaid term cost


theorem not_cells_D (t : ℕ) :
    ¬ CGExtraParity.Cells (CGWholeClassMergers.hD t) := by
  apply not_cells_of_mod864 (v := 183 + 864 * (107236683325636106425 + 132966527198300209152 * t))
  · unfold CGWholeClassMergers.hD
    ring
  · rw [Nat.add_mul_mod_self_left]
    exact Or.inr (Or.inl rfl)

theorem not_batch_D (t : ℕ) :
    ¬ Row314BatchPointed.BatchCovered (CGWholeClassMergers.hD t) := by
  apply not_batch_of_mod
  have e : Row314CommonRank.parent (CGWholeClassMergers.hD t) =
      16373554 + 16777216 * (12723883812563268486 + 15776790092376440832 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hD
    ring
  rw [e, Nat.add_mul_mod_self_left]
  exact Or.inr (Or.inl rfl)

theorem not_extra_D (t : ℕ) :
    ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hD t) :=
  CGExtraParity.not_extra_of (CGRowArithmetic.row_D t).2.2.2.1
    (not_cells_D t) (not_batch_D t)

theorem residual_D (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hD t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hD t) :=
  CGExtraParity.residual_D t (not_cells_D t) (not_batch_D t) unpaid

theorem discounted_D (t : ℕ)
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
  CGTightFoot.discounted_D t (not_extra_D t) unpaid term cost


theorem not_cells_E (t : ℕ) :
    ¬ CGExtraParity.Cells (CGWholeClassMergers.hE t) := by
  apply not_cells_of_mod864 (v := 532 + 864 * (474156282618502800 + 486388759756013568 * t))
  · unfold CGWholeClassMergers.hE
    ring
  · rw [Nat.add_mul_mod_self_left]
    exact Or.inr (Or.inr (Or.inl rfl))

theorem not_batch_E (t : ℕ) :
    ¬ Row314BatchPointed.BatchCovered (CGWholeClassMergers.hE t) := by
  apply not_batch_of_mod
  have e : Row314CommonRank.parent (CGWholeClassMergers.hE t) =
      6863922 + 16777216 * (56259754236472744 + 57711166318706688 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hE
    ring
  rw [e, Nat.add_mul_mod_self_left]
  exact Or.inr (Or.inr (Or.inl rfl))

theorem not_extra_E (t : ℕ) :
    ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hE t) :=
  CGExtraParity.not_extra_of (CGRowArithmetic.row_E t).2.2.2.1
    (not_cells_E t) (not_batch_E t)

theorem residual_E (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hE t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hE t) :=
  CGExtraParity.residual_E t (not_cells_E t) (not_batch_E t) unpaid

theorem discounted_E (t : ℕ)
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
  CGTightFoot.discounted_E t (not_extra_E t) unpaid term cost


theorem not_cells_F (t : ℕ) :
    ¬ CGExtraParity.Cells (CGWholeClassMergers.hF t) := by
  apply not_cells_of_mod864 (v := 532 + 864 * (149897109447827088 + 486388759756013568 * t))
  · unfold CGWholeClassMergers.hF
    ring
  · rw [Nat.add_mul_mod_self_left]
    exact Or.inr (Or.inr (Or.inl rfl))

theorem not_batch_F (t : ℕ) :
    ¬ Row314BatchPointed.BatchCovered (CGWholeClassMergers.hF t) := by
  apply not_batch_of_mod
  have e : Row314CommonRank.parent (CGWholeClassMergers.hF t) =
      6863922 + 16777216 * (17785643357334952 + 57711166318706688 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hF
    ring
  rw [e, Nat.add_mul_mod_self_left]
  exact Or.inr (Or.inr (Or.inl rfl))

theorem not_extra_F (t : ℕ) :
    ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hF t) :=
  CGExtraParity.not_extra_of (CGRowArithmetic.row_F t).2.2.2.1
    (not_cells_F t) (not_batch_F t)

theorem residual_F (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hF t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hF t) :=
  CGExtraParity.residual_F t (not_cells_F t) (not_batch_F t) unpaid

theorem discounted_F (t : ℕ)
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
  CGTightFoot.discounted_F t (not_extra_F t) unpaid term cost


theorem not_cells_G (t : ℕ) :
    ¬ CGExtraParity.Cells (CGWholeClassMergers.hG t) := by
  apply not_cells_of_mod864 (v := 87 + 864 * (1179445584567011793758830 + 1550921573240973639548928 * t))
  · unfold CGWholeClassMergers.hG
    ring
  · rw [Nat.add_mul_mod_self_left]
    exact Or.inr (Or.inr (Or.inr rfl))

theorem not_batch_G (t : ℕ) :
    ¬ Row314BatchPointed.BatchCovered (CGWholeClassMergers.hG t) := by
  apply not_batch_of_mod
  have e : Row314CommonRank.parent (CGWholeClassMergers.hG t) =
      13653810 + 16777216 * (139943982934464778263376 + 184020479637478805864448 * t) := by
    unfold Row314CommonRank.parent CGWholeClassMergers.hG
    ring
  rw [e, Nat.add_mul_mod_self_left]
  exact Or.inr (Or.inr (Or.inr rfl))

theorem not_extra_G (t : ℕ) :
    ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hG t) :=
  CGExtraParity.not_extra_of (CGRowArithmetic.row_G t).2.2.2.1
    (not_cells_G t) (not_batch_G t)

theorem residual_G (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hG t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hG t) :=
  CGExtraParity.residual_G t (not_cells_G t) (not_batch_G t) unpaid

theorem discounted_G (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hG t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hG t)
      (CGRowArithmetic.cG t))
    (cost : Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hG t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cG t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cG t) :=
  CGTightG.discounted_G t (not_extra_G t) unpaid term cost


#print axioms not_stratDirect_of_mod864
#print axioms batch_residues
#print axioms not_extra_C
#print axioms not_extra_G
#print axioms residual_G
#print axioms discounted_G
end CollatzConjecture.CGNotExtra
