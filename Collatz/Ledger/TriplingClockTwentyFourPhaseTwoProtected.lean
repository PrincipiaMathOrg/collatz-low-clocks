import Collatz.Ledger.TriplingClockTwentyFourPhaseTwoRaised

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

private theorem clock24ProtectedResidue {b v m r t : ℕ}
    (hs : 3 ^ 2 * b = 1 + 2 ^ 24 * v) (hv : Odd v) (hr : b % m = r)
    (ht : t < 2 * (9 * m)) (hto : Odd t)
    (hcop : Nat.Coprime (9 * m) (2 ^ 24)) (hcopp : Nat.Coprime 2 (9 * m))
    (hmod : Nat.ModEq (9 * m) (1 + 2 ^ 24 * t) (9 * r)) :
    v % (2 * (9 * m)) = t := by
  have hb : b = r + m * (b / m) := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hprod : 9 * b = 9 * r + (9 * m) * (b / m) := by
    conv_lhs => rw [hb]
    ring
  have hbase : Nat.ModEq (9 * m) (1 + 2 ^ 24 * v) (9 * r) := by
    change (1 + 2 ^ 24 * v) % (9 * m) = 9 * r % (9 * m)
    rw [← hs, show (3 : ℕ) ^ 2 = 9 by decide, hprod, Nat.add_mul_mod_self_left]
  have hternary := (Nat.ModEq.add_left_cancel' 1 (hbase.trans hmod.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v t := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hto).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcopp).mp ⟨hparity, hternary⟩
  change v % (2 * (9 * m)) = t % (2 * (9 * m)) at hboth
  rwa [Nat.mod_eq_of_lt ht] at hboth

private theorem clock24ProtectedChart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v r s : ℕ} {rows : List TriplingFundedAffineStep}
    (hcheck : triplingFundedAffineCheck ⟨1679617 * r, 1679617 * s⟩ ⟨177147 * r + 2, 177147 * s⟩
      (8, 0) ⟨r, s⟩ rows = true)
    (hres : v % s = r) (hprice : 1679617 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 177147 * v) := by
  let j := v / s
  have hv : v = r + s * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hb : (⟨1679617 * r, 1679617 * s⟩ : EarlySignedAffine).value j ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hv]
    exact hprice
  have heq := triplingAgreement_of_fundedAffineCheck hp hW hcheck hb hbelow
  change P (r + s * j) ↔ P (177147 * r + 2 + (177147 * s) * j) at heq
  rw [hv]
  convert heq using 2
  ring

private theorem clock24PhaseTwoProtected37Checked :
    triplingFundedAffineCheck ⟨1679617 * 179, 1679617 * 1458⟩ ⟨177147 * 179 + 2, 177147 * 1458⟩
      (8, 0) ⟨179, 1458⟩
      [⟨⟨579268, 4718592⟩, false, true, 0, 18⟩,
       ⟨⟨1955134, 15925248⟩, true, false, 17, 14⟩,
       ⟨⟨162928, 1327104⟩, true, false, 2, 0⟩,
       ⟨⟨868960, 7077888⟩, false, false, 5, 9⟩,
       ⟨⟨8798212, 71663616⟩, false, false, 12, 9⟩,
       ⟨⟨35192836, 286654464⟩, false, false, 9, 11⟩,
       ⟨⟨158367754, 1289945088⟩, false, false, 9, 8⟩,
       ⟨⟨300651283, 2448880128⟩, false, false, 7, 0⟩] = true := by decide

private theorem clock24PhaseTwoProtected46Checked :
    triplingFundedAffineCheck ⟨1679617 * 989, 1679617 * 1458⟩ ⟨177147 * 989 + 2, 177147 * 1458⟩
      (8, 0) ⟨989, 1458⟩
      [⟨⟨300070, 442368⟩, true, false, 0, 13⟩,
       ⟨⟨14403466, 21233664⟩, false, false, 6, 10⟩,
       ⟨⟨2025478, 2985984⟩, false, false, 17, 11⟩,
       ⟨⟨3038212, 4478976⟩, false, false, 8, 7⟩,
       ⟨⟨12152836, 17915904⟩, false, false, 9, 11⟩,
       ⟨⟨48611332, 71663616⟩, false, false, 9, 11⟩,
       ⟨⟨194445316, 286654464⟩, false, false, 9, 11⟩,
       ⟨⟨875003914, 1289945088⟩, false, false, 9, 8⟩,
       ⟨⟨1661140243, 2448880128⟩, false, false, 7, 0⟩] = true := by decide

private theorem clock24PhaseTwoProtected82Checked :
    triplingFundedAffineCheck ⟨1679617 * 2771, 1679617 * 4374⟩ ⟨177147 * 2771 + 2, 177147 * 4374⟩
      (8, 0) ⟨2771, 4374⟩
      [⟨⟨4483954, 7077888⟩, false, true, 0, 17⟩,
       ⟨⟨560494, 884736⟩, true, true, 11, 8⟩,
       ⟨⟨3362968, 5308416⟩, false, false, 2, 3⟩,
       ⟨⟨272400418, 429981696⟩, false, false, 9, 9⟩,
       ⟨⟨408600595, 644972544⟩, true, false, 16, 15⟩,
       ⟨⟨544800772, 859963392⟩, false, false, 13, 15⟩,
       ⟨⟨2451603466, 3869835264⟩, false, false, 9, 8⟩,
       ⟨⟨4654215955, 7346640384⟩, false, false, 7, 0⟩] = true := by decide

private theorem clock24ProtectedLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The three residue cylinders reserved for older unit-price helpers have
returns at clock 24 under every compatible rank. -/
theorem triplingAgreement_of_clockTwentyFourPhaseTwoProtected {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hshape : 3 ^ 2 * b = 1 + 2 ^ 24 * v) (hv : Odd v)
    (hc : TriplingClockTwentyFourProtectedHelperResidue b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  have hb : 0 < b := by norm_num at hshape; omega
  have hprice : 1679617 * v ≤ b := by norm_num at hshape; omega
  have hterm : P v ↔ P (2 + 177147 * v) := by
    rcases hc with h37 | h46 | h82
    · have hr : v % 1458 = 179 :=
        clock24ProtectedResidue hshape hv h37 (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock24ProtectedChart hp hW clock24PhaseTwoProtected37Checked hr hprice hbelow
    · have hr : v % 1458 = 989 :=
        clock24ProtectedResidue hshape hv h46 (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock24ProtectedChart hp hW clock24PhaseTwoProtected46Checked hr hprice hbelow
    · have hr : v % 4374 = 2771 :=
        clock24ProtectedResidue hshape hv h82 (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock24ProtectedChart hp hW clock24PhaseTwoProtected82Checked hr hprice hbelow
  have hl := clock24ProtectedLabel hp (triplingClockTwentyFourLowLanding (by decide) (by decide) hshape)
  have hu : P (9 * b - 1) ↔ P v := by
    simpa only [pow_zero, one_mul] using
      triplingUpperHalving_upperLabel hp (h := 0) (d := 2) hb (by decide : 2 ≤ 24) (Or.inl rfl) hshape
  exact hl.trans (hterm.symm.trans hu.symm)

/-- The selective increase covers the whole phase-two clock-24 profile while
keeping the prices of the three protected helper cylinders. -/
theorem triplingAgreement_of_clockTwentyFourPhaseTwoRaised {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hshape : 3 ^ 2 * b = 1 + 2 ^ 24 * v) (hv : Odd v) (hadm : b % 9 = 1)
    (hbelow : TriplingAgreementBelowWith (triplingClockTwentyFourPhaseTwoRaisedWeight W) P b) :
    P b ↔ P (9 * b - 1) := by
  have hWr := triplingClockTwentyFourPhaseTwoRaisedWeight_compatible hW
  by_cases hc : TriplingClockTwentyFourProtectedHelperResidue b
  · exact triplingAgreement_of_clockTwentyFourPhaseTwoProtected hp hWr hshape hv hc hbelow
  · have hr := triplingClockTwentyFourPhaseTwoCharge_of_shape hshape hv hadm hc
    have hcap : 1048576 * b ≤ triplingClockTwentyFourPhaseTwoRaisedWeight W b := by
      simp only [triplingClockTwentyFourPhaseTwoRaisedWeight, hr, ite_true, le_rfl]
    exact triplingAgreement_of_clockTwentyFourPhaseTwoFullBudget hp hWr hshape hv hadm hcap hbelow

#print axioms triplingAgreement_of_clockTwentyFourPhaseTwoProtected
#print axioms triplingAgreement_of_clockTwentyFourPhaseTwoRaised

end CollatzConjecture
