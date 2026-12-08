import Collatz.Ledger.TriplingLowerPhaseThirtyFour148Quarter

namespace CollatzConjecture

private theorem width148RankAvoid {x m r g : ℕ} (hd : g ∣ m) (he : x % g ≠ r % g) :
    x % m ≠ r := by
  intro h
  apply he
  rw [← Nat.mod_mod_of_dvd x hd, h]

private theorem width148Quarter_mod32 {h w : ℕ} (hw : Odd w)
    (hphase : (3 ^ h * w) % 4 = 3) : (2 ^ (h - 2) * w) % 32 ≠ 24 := by
  let c := (2 : ℕ) ^ (h - 2) * w
  intro he
  change c % 32 = 24 at he
  have h8 : c % 8 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 8 ∣ 32), he]
  have hlo : 3 ≤ h - 2 := by
    by_contra! hs
    have hd : (2 : ℕ) ^ 3 ∣ 2 ^ (h - 2) * w := Nat.dvd_iff_mod_eq_zero.mpr h8
    exact adaptive_not_dvd_of_short hs hw hd
  have hhi : h - 2 ≤ 3 := by
    by_contra! hl
    have hd : (2 : ℕ) ^ 4 ∣ 2 ^ (h - 2) :=
      pow_dvd_pow 2 (Nat.succ_le_of_lt hl)
    have hp : 16 ∣ c := hd.trans (dvd_mul_right _ _)
    have hz : c % 16 = 0 := Nat.mod_eq_zero_of_dvd hp
    have hm : c % 16 = 8 := by rw [← Nat.mod_mod_of_dvd c (by decide : 16 ∣ 32), he]
    exact (by decide : (8 : ℕ) ≠ 0) (hm.symm.trans hz)
  have hh : h = 5 := by omega
  have hw4 : w % 4 = 1 := by
    rw [hh, Nat.mul_mod, show (3 : ℕ) ^ 5 % 4 = 3 by decide] at hphase
    omega
  have hc : c = 8 * w := by simp [c, hh]
  rw [hc, Nat.mul_mod_mul_left 8 w 4, hw4] at he
  exact (by decide : (8 : ℕ) ≠ 24) he

/-- The favorable phase protects every even quarter at depths 3 through 41.
The minus-eight residue would force phase one at depth five. -/
theorem triplingLowerPhaseThirtyFour148Quarter_evenProtected {δ t h w : ℕ}
    (hδ : δ ≤ 1) (hh : 3 ≤ h) (hhi : h ≤ 41) (hw : Odd w)
    (hU : triplingLowerPhaseThirtyFour148Support δ t = 2 ^ h * w)
    (hphase : (3 ^ h * w) % 4 = 3) : TriplingG10LowGapHelperProtected (2 ^ (h - 2) * w) := by
  let c := (2 : ℕ) ^ (h - 2) * w
  change TriplingG10LowGapHelperProtected c
  have hlower : 1 ≤ h - 2 := by omega
  have hupper : h - 2 < 40 := by omega
  have htri : c % 4782969 = 1779724 := triplingLowerPhaseThirtyFour148Quarter_residue hδ (by omega) hU
  have hdiv : (2 : ℕ) ^ 1 ∣ 2 ^ (h - 2) := pow_dvd_pow 2 hlower
  have h2 : c % 2 = 0 := Nat.mod_eq_zero_of_dvd (hdiv.trans (dvd_mul_right _ _))
  have h0 : c % 1099511627776 ≠ 0 := by
    have hn : ¬ (2 : ℕ) ^ 40 ∣ c := adaptive_not_dvd_of_short hupper hw
    rw [show (2 : ℕ) ^ 40 = 1099511627776 by decide] at hn
    exact fun he => hn (Nat.dvd_iff_mod_eq_zero.mpr he)
  have h8 : c % 1099511627776 ≠ 1099511627768 :=
    width148RankAvoid (by decide : 32 ∣ 1099511627776) (width148Quarter_mod32 hw hphase)
  have oddResidue (m r : ℕ) (hm : 2 ∣ m) (hr : r % 2 = 1) : c % m ≠ r :=
    width148RankAvoid hm (by rw [h2, hr]; decide)
  have h16 : c % 16 ≠ 1 := oddResidue 16 1 (by decide) (by decide)
  have h4 : c % 4 ≠ 1 := oddResidue 4 1 (by decide) (by decide)
  refine ⟨?_, Or.inl h4, oddResidue 262144 194543 (by decide) (by decide)⟩
  simp only [extendedTriplingWeight, oddResidue 8192 2031 (by decide) (by decide), h16,
    show c % 4782969 ≠ 1 by rw [htri]; decide,
    show c % 4782969 ≠ 4782952 by rw [htri]; decide,
    oddResidue 1099511627776 1099511627759 (by decide) (by decide), h8,
    oddResidue 1099511627776 1099511627775 (by decide) (by decide), h0, ite_false, one_mul]

#print axioms triplingLowerPhaseThirtyFour148Quarter_evenProtected

end CollatzConjecture
