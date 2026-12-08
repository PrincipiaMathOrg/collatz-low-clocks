import Collatz.Ledger.TriplingLowSecondaryWidthOneDescent
import Collatz.Ledger.TriplingG2G4MixedReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

private theorem widthOneFunded_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem widthOneFunded_weight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h16 : c % 16 = 6) (h81 : c % 81 = 55) : W c ≤ c := by
  have avoid (m r : ℕ) (hm : 16 ∣ m) (hr : r % 16 ≠ 6) : c % m ≠ r := by
    intro he
    have hh := congrArg (fun z : ℕ => z % 16) he
    rw [Nat.mod_mod_of_dvd c hm, h16] at hh
    exact hr hh.symm
  have avoid3 (m r : ℕ) (hm : 81 ∣ m) (hr : r % 81 ≠ 55) : c % m ≠ r := by
    intro he
    have hh := congrArg (fun z : ℕ => z % 81) he
    rw [Nat.mod_mod_of_dvd c hm, h81] at hh
    exact hr hh.symm
  have h4 : c % 4 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16), h16]; decide
  apply hW.2.2 c _ (Or.inl h4) (avoid 262144 194543 (by decide) (by decide))
  simp only [extendedTriplingWeight, show c % 16 ≠ 1 by omega,
    avoid 8192 2031 (by decide) (by decide),
    avoid3 4782969 1 (by decide) (by decide),
    avoid3 4782969 4782952 (by decide) (by decide),
    avoid 1099511627776 1099511627759 (by decide) (by decide),
    avoid 1099511627776 1099511627768 (by decide) (by decide),
    avoid 1099511627776 1099511627775 (by decide) (by decide),
    avoid 1099511627776 0 (by decide) (by decide), ite_false, one_mul]

private theorem widthOneFunded_mixer {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b H p t : ℕ} (hH : 11 ≤ H) (hp4 : 4 ≤ p) (ht : 0 < t)
    (hprice : 2 ^ H * 3 ^ p * t - 26 < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((TriplingSignedLift.mk 5 (H - 7) (p + 3)).value t) ↔ P (3 ^ (H - 11 + (p + 4)) * t - 1) := by
  let a : TriplingSignedLift := ⟨26, H, p⟩
  have h2 : (2 : ℕ) ^ 11 ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hH
  have h3 : (3 : ℕ) ^ 4 ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) hp4
  have hstride : 235 < a.stride := (by decide : 235 < 2 ^ 11 * 3 ^ 4).trans_le (Nat.mul_le_mul h2 h3)
  have hleft : TriplingSignedLanding a ⟨5, H - 7, p + 3⟩ 7 3 :=
    ⟨hstride.trans_le' (by decide : 26 ≤ 235), by change H = 7 + (H - 7); omega,
      rfl, (by decide : TriplingSignedClock 26 5 7 3)⟩
  have hright : TriplingSignedLanding a.upper ⟨1, H - 11, p + 4⟩ 11 2 := by
    refine ⟨?_, by change H = 11 + (H - 11); omega, by change p + 4 = (p + 2) + 2; omega,
      (by decide : TriplingSignedClock 235 1 11 2)⟩
    change 235 < 2 ^ H * 3 ^ (p + 2)
    exact hstride.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (show p ≤ p + 2 by omega)))
  have hs : 26 < a.stride * t :=
    (hstride.trans_le' (by decide : 26 ≤ 235)).trans_le (Nat.le_mul_of_pos_right _ ht)
  have hc : 0 < a.value t := Nat.sub_pos_of_lt hs
  have hsub : a.value t + 26 = a.stride * t := Nat.sub_add_cancel hs.le
  have h16dvd : 16 ∣ a.stride * t :=
    (Nat.pow_dvd_pow 2 (show 4 ≤ H by omega)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have h81dvd : 81 ∣ a.stride * t :=
    (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 hp4) (2 ^ H)).trans (dvd_mul_right _ _)
  rw [← hsub] at h16dvd h81dvd
  have h16 : a.value t % 16 = 6 := by omega
  have h81 : a.value t % 81 = 55 := by omega
  have h9 : a.value t % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81), h81]
  exact triplingNegativePhase_of_signedComparison hp .minusFive ht hleft hright
    (by omega) (by omega) rfl hc h9 ((widthOneFunded_weight hW h16 h81).trans_lt hprice) hbelow

/-- Two protected signed comparisons give adjacent negative phases at their
exact allowance in the original weighted induction. -/
theorem triplingNegativePhase_adjacentProtectedAtPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h t : ℕ} (hh : 10 ≤ h) (ht : 0 < t)
    (hprice : 1458 * (2 ^ h * t) - 26 < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ h * t - 1) ↔ P (3 ^ (h + 1) * t - 1) := by
  have ha : 2 ^ (h + 1) * 3 ^ 6 * t = 1458 * (2 ^ h * t) := by rw [pow_succ]; ring
  have hb : 2 ^ (h + 4) * 3 ^ 4 * t = 1296 * (2 ^ h * t) := by rw [pow_add]; ring
  have hA := widthOneFunded_mixer hp hW (b := b) (H := h + 1) (p := 6) (by omega) (by decide) ht
    (by rwa [ha]) hbelow
  have hB := widthOneFunded_mixer hp hW (b := b) (H := h + 4) (p := 4) (by omega) (by decide) ht
    (by rw [hb]; omega) hbelow
  have hmerge := triplingSignedBasin_label hp .minusFive (h := h + 1 - 7) (h' := h + 4 - 7)
    (q := 9) (q' := 7) ht (by decide) (by decide)
    (by dsimp [TriplingSignedBasin.index, TriplingSignedBasin.odds, TriplingSignedBasin.clock]; omega)
  change P ((TriplingSignedLift.mk 5 (h + 1 - 7) 9).value t) ↔ P (3 ^ (h + 1 - 11 + 10) * t - 1) at hA
  change P ((TriplingSignedLift.mk 5 (h + 4 - 7) 7).value t) ↔ P (3 ^ (h + 4 - 11 + 8) * t - 1) at hB
  rw [show h + 1 - 11 + 10 = h by omega] at hA
  rw [show h + 4 - 11 + 8 = h + 1 by omega] at hB
  exact hA.symm.trans (hmerge.trans hB)

/-- At any long width-one exit the first comparison costs `1458*(w+1)-26`
and the second costs `1296*(w+1)-26` under the compatible weight. -/
theorem triplingAgreement_of_lowSecondaryWidthOneFundedRun {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h t w : ℕ} (hh : 10 ≤ h) (ht : Odd t) (hw : w = 2 ^ h * t - 1)
    (hfund : 1458 * (w + 1) - 26 < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 * w) ↔ P w := by
  have hsize : 0 < 2 ^ h * t := Nat.mul_pos (Nat.two_pow_pos h) ht.pos
  have hv : w + 1 = 2 ^ h * t := by omega
  have hn := triplingNegativePhase_adjacentProtectedAtPrice hp hW hh ht.pos
    (by simpa only [hv] using hfund) hbelow
  rw [show 3 ^ (h + 1) * t = 3 * (3 ^ h * t) by rw [pow_succ]; ring] at hn
  obtain ⟨hl, hr⟩ := triplingLowSecondaryWidthOne_oddExit (by omega) ht hw
  exact (widthOneFunded_label hp hl).trans (hn.symm.trans (widthOneFunded_label hp hr).symm)

/-- With the charged parent budget fixed, strong descent needs a proof only
at remaining terminal widths below ten. -/
theorem triplingAgreement_of_lowSecondaryWidthOneFundedRemaining {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hw : Odd w) (hfund : 1458 * (w + 1) - 26 < W b)
    (hbelow : TriplingAgreementBelowWith W P b)
    (hterminal : ∀ x h t : ℕ, x ≤ w → 1 ≤ h → h < 10 → Odd t → x = 2 ^ h * t - 1 →
      TriplingLowSecondaryWidthOneRemaining W b h t x → (P (1 + 2 * x) ↔ P x)) :
    P (1 + 2 * w) ↔ P w := by
  apply triplingAgreement_of_lowSecondaryWidthOneRemaining hp hW hw hbelow
  intro x h t hx hh ht hshape hrem
  by_cases hlong : 10 ≤ h
  · exact triplingAgreement_of_lowSecondaryWidthOneFundedRun hp hW hlong ht hshape (by omega) hbelow
  · exact hterminal x h t hx hh (by omega) ht hshape hrem

/-- The two protected helpers fit every fully charged width-one parent.
Here `L` is the exact secondary replay precision and `D` is the upper phase. -/
theorem triplingLowSecondaryWidthOneFunded_of_shape {W : ℕ → ℕ} {b d D L g u w : ℕ}
    (hphase : D = d + 2 ∨ D = d + 3) (hclock : D + 2 ≤ L) (hg : g ≤ 4)
    (hb : b = 2 ^ d * u) (hu : 0 < u) (hshape : 3 ^ (D + 1) * u + (2 ^ g - 3) = 2 ^ L * w)
    (hcharge : 1048576 * b ≤ W b) : 1458 * (w + 1) - 26 < W b := by
  have h2 : 16 * 2 ^ d ≤ 2 ^ L := by
    rw [show 16 * 2 ^ d = 2 ^ (d + 4) by rw [pow_add]; ring]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 3 ^ (D + 1) ≤ 81 * (2 ^ d * 2 ^ d) := by
    calc
      _ ≤ (3 : ℕ) ^ (d + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 81 * 3 ^ d := by rw [pow_add]; ring
      _ ≤ 81 * 4 ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)
      _ = _ := by rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow]
  have hg13 : 2 ^ g - 3 ≤ 13 := by
    have hh := Nat.pow_le_pow_right (show (2 : ℕ) > 0 by decide) hg
    omega
  have hbpos : 0 < b := by rw [hb]; positivity
  have hprod : 0 < 2 ^ d * b := by positivity
  have hbound : (16 * 2 ^ d) * w ≤ (16 * 2 ^ d) * (6 * b) := by
    calc
      _ ≤ 2 ^ L * w := Nat.mul_le_mul_right w h2
      _ = 3 ^ (D + 1) * u + (2 ^ g - 3) := hshape.symm
      _ ≤ (81 * (2 ^ d * 2 ^ d)) * u + 13 := Nat.add_le_add (Nat.mul_le_mul_right u h3) hg13
      _ = 81 * (2 ^ d * b) + 13 := by rw [hb]; ring
      _ ≤ 96 * (2 ^ d * b) := by omega
      _ = _ := by ring
  have hw : w ≤ 6 * b := Nat.le_of_mul_le_mul_left hbound (by positivity)
  omega

#print axioms triplingNegativePhase_adjacentProtectedAtPrice
#print axioms triplingAgreement_of_lowSecondaryWidthOneFundedRun
#print axioms triplingAgreement_of_lowSecondaryWidthOneFundedRemaining
#print axioms triplingLowSecondaryWidthOneFunded_of_shape

end CollatzConjecture
