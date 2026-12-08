import Collatz.Ledger.TriplingUpperHalvingReturn
import Collatz.Ledger.TriplingClockTwentyFivePhaseFortyTwoR3
import Collatz.Ledger.TriplingClockTwoObstructionTail

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 400000

private theorem phaseSixFifths_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem phaseSixFifths_protected {c : ℕ} (hc : c % 16 = 6 ∨ c % 16 = 11) :
    TriplingClockTwentyFiveReverseEntryProtected c := by
  have avoid {m r : ℕ} (hm : 16 ∣ m) (hr6 : r % 16 ≠ 6) (hr11 : r % 16 ≠ 11) :
      c % m ≠ r := by
    intro he
    have h := Nat.mod_mod_of_dvd c hm
    rw [he] at h
    rcases hc with hc | hc
    · exact hr6 (h.trans hc)
    · exact hr11 (h.trans hc)
  have h4 : c % 4 ≠ 1 := by
    have h := Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16)
    rcases hc with hc | hc <;> rw [hc] at h <;> omega
  exact ⟨Or.inl h4, avoid (by decide) (by decide) (by decide),
    avoid (by decide) (by decide) (by decide), avoid (by decide) (by decide) (by decide),
    avoid (by decide) (by decide) (by decide), avoid (by decide) (by decide) (by decide),
    avoid (by decide) (by decide) (by decide)⟩

/-- The two protected phase-six comparisons at the three-halving residue. -/
theorem triplingAgreement_of_phaseSixRelayThree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b j : ℕ} (h81 : (6 + 16 * j) % 81 = 10 ∨ (6 + 16 * j) % 81 = 28)
    (hprice : 2 * (6 + 16 * j) ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (6 + 16 * j) ↔ P (28 + 81 * j) := by
  let y := 6 + 16 * j
  let c := 2 * y - 1
  let z := 28 + 81 * j
  change P y ↔ P z
  change y % 81 = 10 ∨ y % 81 = 28 at h81
  change 2 * y ≤ b at hprice
  have hypos : 0 < y := by dsimp only [y]; omega
  have hcpos : 0 < c := by dsimp only [c]; omega
  have hy16 : y % 16 = 6 := by dsimp only [y]; omega
  have hc16 : c % 16 = 11 := by dsimp only [c, y]; omega
  have hmodY := Nat.mod_mod_of_dvd y (by decide : 9 ∣ 81)
  have hmodC := Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81)
  have hc81 : c % 81 = 19 ∨ c % 81 = 55 := by dsimp only [c]; omega
  have hWy := triplingClockTwentyFiveReverseEntry_weight hW
    (by omega) (by omega) (phaseSixFifths_protected (Or.inl hy16))
  have hWc := triplingClockTwentyFiveReverseEntry_weight hW
    (by omega) (by omega) (phaseSixFifths_protected (Or.inr hc16))
  have hWb := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hpayY := hbelow y hypos (by omega) (by rw [hWy]; exact (by omega : y < b).trans_le hWb)
  have hpayC := hbelow c hcpos (by omega)
    (by rw [hWc]; exact (by dsimp only [c]; omega : c < b).trans_le hWb)
  have hjoinY : shortcutStep^[3] (9 * y - 1) = 20 + 54 * j := by
    rw [show 9 * y - 1 = 53 + 2 ^ 3 * (18 * j) by dsimp only [y]; omega,
      shortcutIterate_add_pow, show shortcutStep^[3] 53 = 20 by decide,
      show shortcutSlope 3 53 = 3 by decide]
    ring
  have hjoinC : shortcutStep^[4] c = 20 + 54 * j := by
    rw [show c = 11 + 2 ^ 4 * (2 * j) by dsimp only [c, y]; omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 11 = 20 by decide,
      show shortcutSlope 4 11 = 27 by decide]
    ring
  have hcontact : shortcutStep^[4] (9 * c - 1) = 2 * z := by
    rw [show 9 * c - 1 = 98 + 2 ^ 4 * (18 * j) by dsimp only [c, y]; omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 98 = 56 by decide,
      show shortcutSlope 4 98 = 9 by decide]
    dsimp only [z]
    ring
  have hhalve : shortcutStep^[1] (2 * z) = z := by
    simpa only [pow_one] using shortcutFork_halvings 1 z
  exact hpayY.trans ((phaseSixFifths_label hp hjoinY).trans
    ((phaseSixFifths_label hp hjoinC).symm.trans
      (hpayC.trans ((phaseSixFifths_label hp hcontact).trans (phaseSixFifths_label hp hhalve)))))

private theorem phaseSixFifths_binaryResidue {z U lift : ℕ}
    (hU : 2 * U = 9 * z) (h5 : 5 * U = 1792 + lift) (hprec : 1024 ∣ 2 * lift) :
    z % 1024 = 512 := by
  have h45 : 45 * z = 3584 + 2 * lift := by omega
  have hzero := Nat.mod_eq_zero_of_dvd hprec
  have hMul : Nat.ModEq 1024 (45 * z) (45 * 512) := by
    change (45 * z) % 1024 = (45 * 512) % 1024
    rw [h45, Nat.add_mod, hzero]
  have hResidue := Nat.ModEq.cancel_left_of_coprime (by decide) hMul
  change z % 1024 = 512 % 1024 at hResidue
  simpa only [show (512 : ℕ) % 1024 = 512 by decide] using hResidue

private theorem phaseSixFifths_gapFromLabels {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b z U : ℕ} (hadm : z % 9 = 1) (h81one : z % 81 ≠ 1) (h81seventeen : z % 81 ≠ 64)
    (hz : z < b) (hU : 2 * U = 9 * z) (hz1024 : z % 1024 = 512)
    (hmix : P (1 + U) ↔ P (3 * U - 1)) (hbelow : TriplingAgreementBelowWith W P b) :
    P z ↔ P (9 * z + 2) := by
  have hz2 : z % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd z (by decide : 2 ∣ 1024), hz1024]
  have avoids (r : ℕ) (hr : r % 1024 ≠ 512) : z % 1099511627776 ≠ r := by
    intro he
    have h := Nat.mod_mod_of_dvd z (by decide : 1024 ∣ 1099511627776)
    rw [he, hz1024] at h
    exact hr h
  have hzprot := triplingClockTwentyFiveReverseEntry_protectedEven (Nat.even_iff.mpr hz2)
    (avoids 0 (by decide)) (avoids 1099511627768 (by decide))
  have hWz := triplingClockTwentyFiveReverseEntry_weight hW h81one h81seventeen hzprot
  have hWb := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hzpos : 0 < z := by clear * - hadm; omega
  have hpay := hbelow z hzpos hadm (by rw [hWz]; exact hz.trans_le hWb)
  have hq : shortcutStep (9 * z - 1) = 3 * U - 1 := by
    clear * - hzpos hz2 hU
    have hodd : Odd (9 * z - 1) := Nat.odd_iff.mpr (by omega)
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    omega
  have hplus : shortcutStep (9 * z + 2) = 1 + U := by
    clear * - hU
    have he : Even (9 * z + 2) := ⟨1 + U, by omega⟩
    rw [shortcutStep, ite_eq_left he]
    omega
  have hqLabel : P (9 * z - 1) ↔ P (3 * U - 1) := by simpa only [hq] using hp (9 * z - 1)
  have hplusLabel : P (9 * z + 2) ↔ P (1 + U) := by simpa only [hplus] using hp (9 * z + 2)
  exact hpay.trans (hqLabel.trans (hmix.symm.trans hplusLabel.symm))

/-- The high-precision fifths condition makes the even gap-two base a protected helper. -/
theorem triplingAgreement_of_evenGapTwoFifths {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b z U t : ℕ} (hadm : z % 9 = 1) (h81one : z % 81 ≠ 1) (h81seventeen : z % 81 ≠ 64)
    (hz : z < b) (hU : 2 * U = 9 * z) (h5 : 5 * U = 1792 + 2 ^ 97 * t) (ht : 0 < t)
    (hprice : 16 * (1 + U) ≤ 27 * b + 20) (hbelow : TriplingAgreementBelowWith W P b) :
    P z ↔ P (9 * z + 2) := by
  have hprec : 1024 ∣ 2 * (2 ^ 97 * t) := by
    rw [← mul_assoc, ← pow_succ' (2 : ℕ) 97]
    exact dvd_mul_of_dvd_left (show (2 : ℕ) ^ 10 ∣ 2 ^ 98 from pow_dvd_pow 2 (by decide)) t
  have hz1024 := phaseSixFifths_binaryResidue hU h5 hprec
  have h5' : 5 * (1 + U) = 1797 + 2 ^ 97 * t := by
    rw [Nat.mul_add, Nat.mul_one, h5, ← Nat.add_assoc]
  have hf := triplingAgreement_of_mixedFifths hp hW (H := 97) (b := b) (y := 1 + U)
    (t := t) (by decide) ht hprice h5' hbelow
  have rhs : 3 * (1 + U) - 4 = 3 * U - 1 := by clear * - U; omega
  exact phaseSixFifths_gapFromLabels hp hW hadm h81one h81seventeen hz hU hz1024
    (rhs ▸ hf) hbelow

def TriplingPhaseSixRelayFifthsCovered (b : ℕ) : Prop :=
  ∃ d u v z U t : ℕ, b = 2 ^ d * u ∧ (d = 3 ∨ d = 4) ∧ 729 * u = 1 + 8 * v ∧ Odd v ∧
    shortcutStep v = 8 * (6 * z + 1) ∧ 2 * U = 9 * z ∧ 5 * U = 1792 + 2 ^ 97 * t ∧ 0 < t

private theorem phaseSixFifths_ternary {d a : ℕ} (hd : d = 3 ∨ d = 4)
    (hadm : (2 ^ d * (1 + 16 * a)) % 9 = 1) :
    (1 + 9 * a) % 81 = 10 ∨ (1 + 9 * a) % 81 = 28 := by
  have hlt := Nat.mod_lt a (by decide : 0 < 9)
  have hx : 1 + 9 * a = (1 + 9 * (a % 9)) + 81 * (a / 9) := by omega
  have hzero : (81 * (a / 9)) % 81 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  have he : (1 + 9 * a) % 81 = 1 + 9 * (a % 9) := by
    rw [hx, Nat.add_mod, hzero, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [he]
  rcases hd with rfl | rfl
  · have hsmall : (8 + 128 * a) % 9 = 1 := by
      rw [show 8 + 128 * a = 2 ^ 3 * (1 + 16 * a) by ring]
      exact hadm
    rw [Nat.add_mod, Nat.mul_mod 128 a 9] at hsmall
    norm_num at hsmall
    omega
  · have hsmall : (16 + 256 * a) % 9 = 1 := by
      rw [show 16 + 256 * a = 2 ^ 4 * (1 + 16 * a) by ring]
      exact hadm
    rw [Nat.add_mod, Nat.mul_mod 256 a 9] at hsmall
    norm_num at hsmall
    omega

/-- At phase six and upper clock three, the fifths cylinder closes a part of the
exact three-halving remainder. -/
theorem triplingAgreement_of_phaseSixRelayFifthsCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hadm : b % 9 = 1) (h : TriplingPhaseSixRelayFifthsCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, v, z, U, t, rfl, hd, hshape, hv, hexit, hU, h5, ht⟩ := h
  let a := u / 16
  let y := 1 + 9 * a
  let j := y / 16
  have hu : u = 1 + 16 * a := by
    have hvo := Nat.odd_iff.mp hv
    dsimp only [a]
    clear * - hshape hvo
    omega
  have hupos : 0 < u := by clear * - hu; omega
  have hyLand : shortcutStep^[4] u = y := by
    rw [show u = 1 + 2 ^ 4 * a by exact hu, shortcutIterate_add_pow,
      show shortcutStep^[4] 1 = 1 by decide, show shortcutSlope 4 1 = 9 by decide]
  have hstep : shortcutStep v + 106 = 243 * y := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    dsimp only [y]
    clear * - hshape hu
    omega
  have hy : y = 6 + 16 * j := by
    dsimp only [j]
    clear * - hstep hexit
    omega
  have hz' : z = 28 + 81 * j := by clear * - hstep hexit hy; omega
  have h81 : y % 81 = 10 ∨ y % 81 = 28 :=
    phaseSixFifths_ternary hd (by simpa only [← hu] using hadm)
  have h281 : z % 81 = 28 := by clear * - hz'; omega
  have h9z : z % 9 = 1 := by
    have hmod := Nat.mod_mod_of_dvd z (by decide : 9 ∣ 81)
    simpa only [h281, show (28 : ℕ) % 9 = 1 by decide] using hmod.symm
  have hpow : 8 ≤ (2 : ℕ) ^ d := by rcases hd with rfl | rfl <;> decide
  have hpriceY : 2 * y ≤ 2 ^ d * u :=
    (show 2 * y ≤ 8 * u by dsimp only [y]; clear * - hu; omega).trans (Nat.mul_le_mul_right u hpow)
  have hparent : 729 * u = 256 * z + 41 := by
    dsimp only [y] at hy
    clear * - hu hy hz'
    omega
  have hbound : 8 * (256 * z + 41) ≤ 729 * (2 ^ d * u) := calc
    _ ≤ 2 ^ d * (256 * z + 41) := Nat.mul_le_mul_right _ hpow
    _ = 2 ^ d * (729 * u) := by rw [hparent]
    _ = _ := by ring
  have hzBelow : z < 2 ^ d * u := by clear * - hbound; omega
  have hprice : 16 * (1 + U) ≤ 27 * (2 ^ d * u) + 20 := by clear * - hbound hU; omega
  have hleft : P y ↔ P z := by
    rw [hy, hz']
    exact triplingAgreement_of_phaseSixRelayThree hp hW (by simpa only [← hy] using h81)
      (by simpa only [← hy] using hpriceY) hbelow
  have hgap := triplingAgreement_of_evenGapTwoFifths hp hW h9z
    (by clear * - h281; omega) (by clear * - h281; omega)
    hzBelow hU h5 ht hprice hbelow
  have hphase : 6 = d + 2 ∨ 6 = d + 3 := by clear * - hd; omega
  have hupper := triplingUpperHalving_upperLabel hp hupos (by decide : 2 ≤ 3) hphase hshape
  have hhalve : shortcutStep^[3] (shortcutStep v) = 6 * z + 1 := by
    rw [hexit]
    exact shortcutFork_halvings 3 _
  have hlast : shortcutStep (6 * z + 1) = 9 * z + 2 := by
    clear * - z
    have ho : Odd (6 * z + 1) := ⟨3 * z, by omega⟩
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    omega
  have hright := hupper.trans ((hp v).trans ((phaseSixFifths_label hp hhalve).trans
    (show P (6 * z + 1) ↔ P (9 * z + 2) by simpa only [hlast] using hp (6 * z + 1))))
  exact (phaseSixFifths_label hp (shortcutFork_halvings d u)).trans
    ((phaseSixFifths_label hp hyLand).trans (hleft.trans (hgap.trans hright.symm)))

#print axioms triplingAgreement_of_phaseSixRelayThree
#print axioms triplingAgreement_of_evenGapTwoFifths
#print axioms triplingAgreement_of_phaseSixRelayFifthsCovered

end CollatzConjecture
