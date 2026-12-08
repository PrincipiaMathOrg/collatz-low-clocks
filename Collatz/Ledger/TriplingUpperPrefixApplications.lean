import Collatz.Ledger.TriplingUpperPrefixRun
import Collatz.Ledger.TriplingSecondaryUpperProfiles

namespace CollatzConjecture

open Function

private theorem upperPrefixTwiceOdd {v : ℕ} (hv : Odd v) : 2 * shortcutStep v = 3 * v + 1 := by
  have := Nat.odd_iff.mp hv
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
  omega

/-- The established one-odd secondary return is an instance of arbitrary-prefix replay. -/
theorem triplingAgreement_of_secondaryUpperReturnViaPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb9 : b % 9 = 1) (hcase : TriplingSecondaryUpperReturnCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, v, H, X, hd, hphase, hb, hv, hx, hu, hstep, hG⟩ := hcase
  let a := triplingSecondaryUpperFirstDepth D
  change 720 ≤ a + H + 1 at hG
  change 3 ^ D * u = 1 + 2 ^ a * v at hu
  obtain ⟨profile⟩ := triplingSecondaryLower_profile (show 2 ≤ D by omega) (show D ≤ 42 by omega)
  have haMin : 3 ≤ a := profile.a_min
  have haMax : a ≤ 7 := profile.a_max
  have hsub : 3 ≤ (2 : ℕ) ^ a :=
    (by decide : 3 ≤ (2 : ℕ) ^ 3).trans (Nat.pow_le_pow_right (by decide) haMin)
  have hshift : (2 : ℤ) ^ a * (1 : ℕ) - 3 ^ 1 = ((2 ^ a - 3 : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hsub]
    push_cast
    ring
  let replay : TriplingShiftedPositiveLanding (D + 1) ((2 : ℤ) ^ a * (1 : ℕ) - 3 ^ 1) :=
    ⟨profile.clock, profile.excess, profile.seed, profile.offset, profile.seed_lt,
      by rw [hshift]; exact_mod_cast profile.residue,
      by exact_mod_cast profile.destination, profile.slope⟩
  have hab : 2 * shortcutStep v = 3 * v + 1 := upperPrefixTwiceOdd hv
  have hrun : shortcutStep v = 2 ^ H * X := by
    rw [pow_succ, show (2 : ℕ) ^ H * 2 * X = 2 * (2 ^ H * X) by ring] at hstep
    omega
  have ha : 2 ^ 1 * (2 ^ H * X) = 3 ^ 1 * v + 1 := by rw [pow_one, pow_one, ← hrun, hab]
  have hs := triplingUpperPrefix_shape hu ha (rfl : 2 ^ H * X = 2 ^ H * X)
  rw [hshift] at hs
  have hNat : 3 ^ (D + 1) * u + (2 ^ a - 3) = 2 ^ (a + 1 + H) * X := by exact_mod_cast hs
  have huLe : u ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h30 : (3 : ℕ) ^ (D + 1) ≤ 3 ^ 43 := Nat.pow_le_pow_right (by decide) (by omega)
  have hA : (2 : ℕ) ^ a - 3 ≤ 125 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) haMax) 3
  have hbPos : 0 < b := by omega
  have hsize : 2 ^ (a + 1 + H) * X < 2 ^ 70 * b := calc
    _ = 3 ^ (D + 1) * u + (2 ^ a - 3) := hNat.symm
    _ ≤ 3 ^ 43 * b + 125 * b :=
      Nat.add_le_add (Nat.mul_le_mul h30 huLe) (hA.trans (Nat.le_mul_of_pos_right _ hbPos))
    _ = (3 ^ 43 + 125) * b := by rw [add_mul]
    _ < _ := Nat.mul_lt_mul_of_pos_right (by decide) hbPos
  have ht := profile.clock_le
  have hE := profile.excess_le
  exact triplingAgreement_of_upperPrefixHalvingReturnWithCap hp hW (B := 70) (F := 0)
    replay hphase hb (by omega) hu hx (show shortcutStep^[1] v = 2 ^ H * X by simpa using hrun)
    ha rfl (by dsimp [replay]; omega) (by dsimp [replay]; omega) (by omega) hsize hbelow

private theorem twoOddPrefixFromShape {u g G A X : ℕ} (hupos : 0 < u) (hG : g + 2 ≤ G)
    (hA : A + 9 = 2 ^ g * 5) (hZ : 81 * u + A = 2 ^ G * X) :
    ∃ v : ℕ, 3 ^ 2 * u = 1 + 2 ^ g * v ∧
      shortcutStep^[2] v = 2 ^ (G - (g + 2)) * X ∧
      2 ^ 2 * (2 ^ (G - (g + 2)) * X) = 3 ^ 2 * v + 5 ∧ v % 4 = 3 := by
  let H := G - (g + 2)
  let Y := (2 : ℕ) ^ H * X
  let n := 9 * u - 1
  have h9u : 9 * u = 1 + n := by dsimp [n]; omega
  have hfac : (2 : ℕ) ^ G * X = 2 ^ g * (4 * Y) := calc
    _ = (2 : ℕ) ^ (g + 2 + H) * X := by dsimp [H]; rw [Nat.add_sub_of_le hG]
    _ = _ := by rw [pow_add (2 : ℕ) (g + 2) H, pow_add (2 : ℕ) g 2]; dsimp [Y]; ring
  have heq : 9 * n + 2 ^ g * 5 = 2 ^ g * (4 * Y) := by
    rw [← hA, ← hfac, ← hZ]
    omega
  have hd : (2 : ℕ) ^ g ∣ 9 * n := by
    have ht : (2 : ℕ) ^ g ∣ 9 * n + 2 ^ g * 5 := by rw [heq]; exact dvd_mul_right _ _
    simpa using Nat.dvd_sub ht (dvd_mul_right ((2 : ℕ) ^ g) 5)
  have hc : Nat.Coprime (2 ^ g) 9 := (by decide : Nat.Coprime 2 9).pow_left _
  obtain ⟨v, hv⟩ := hc.dvd_of_dvd_mul_left hd
  have hz : (2 : ℕ) ^ g * (9 * v + 5) = 2 ^ g * (4 * Y) := calc
    _ = 9 * n + 2 ^ g * 5 := by rw [hv]; ring
    _ = _ := heq
  have hmove := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ g) hz
  have hv4 : v % 4 = 3 := by have := Nat.mod_add_div v 4; omega
  have hvOdd : Odd v := Nat.odd_iff.mpr (by omega)
  have h1 := upperPrefixTwiceOdd hvOdd
  have hnext : Odd (shortcutStep v) := Nat.odd_iff.mpr (by omega)
  have h2 := upperPrefixTwiceOdd hnext
  have hrun : shortcutStep^[2] v = Y := by
    change shortcutStep (shortcutStep v) = Y
    omega
  exact ⟨v, by rw [← hv]; exact h9u, hrun, hmove.symm, hv4⟩

private def twoOddPrefixLowerG2 : TriplingShiftedPositiveLanding 4 ((2 : ℤ) ^ 2 * 5 - 3 ^ 2) :=
  ⟨9, 0, 101, 16, by decide, by decide, by decide, by decide⟩

private def twoOddPrefixLowerG4 : TriplingShiftedPositiveLanding 4 ((2 : ℤ) ^ 4 * 5 - 3 ^ 2) :=
  ⟨5, 0, 9, 25, by decide, by decide, by decide, by decide⟩

private theorem triplingAgreement_of_twoOddPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b g A G X : ℕ} (profile : TriplingShiftedPositiveLanding 4 ((2 : ℤ) ^ g * 5 - 3 ^ 2))
    (hb9 : b % 9 = 1) (hg : 2 ≤ g) (hgMax : g ≤ 4) (hA : A + 9 = 2 ^ g * 5) (hAmax : A ≤ 71)
    (ht : profile.clock ≤ 9) (hE : profile.excess = 0)
    (hG : 198 ≤ G) (hx : Odd X) (hZ : 81 * b + A = 2 ^ G * X)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  have hbpos : 0 < b := by omega
  obtain ⟨v, hv, hrun, ha, _⟩ := twoOddPrefixFromShape hbpos (show g + 2 ≤ G by omega) hA hZ
  have hlen : g + 2 + (G - (g + 2)) = G := by omega
  have hsize : 2 ^ (g + 2 + (G - (g + 2))) * X < 2 ^ 8 * b := by
    rw [hlen, ← hZ]
    change 81 * b + A < 256 * b
    omega
  exact triplingAgreement_of_upperPrefixHalvingReturnWithCap hp hW (B := 8) (F := 0)
    profile (d := 0) (Or.inl rfl) (by simp) hg hv hx hrun ha rfl
    (by omega) (by omega) (by omega) hsize hbelow

/-- Two successive odd upper inputs can be followed by a long return within either
of the non-equal initial depth relations of the joint split. -/
def TriplingTwoOddUpperPrefixCovered (b : ℕ) : Prop :=
  ∃ G X : ℕ, 198 ≤ G ∧ Odd X ∧ (81 * b + 11 = 2 ^ G * X ∨ 81 * b + 71 = 2 ^ G * X)

theorem triplingAgreement_of_twoOddUpperPrefixCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb9 : b % 9 = 1) (hcase : TriplingTwoOddUpperPrefixCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨G, X, hG, hx, hh | hh⟩ := hcase
  · exact triplingAgreement_of_twoOddPrefix hp hW twoOddPrefixLowerG2 hb9
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl hG hx hh hbelow
  · exact triplingAgreement_of_twoOddPrefix hp hW twoOddPrefixLowerG4 hb9
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl hG hx hh hbelow

#print axioms triplingAgreement_of_secondaryUpperReturnViaPrefix
#print axioms triplingAgreement_of_twoOddUpperPrefixCovered

end CollatzConjecture
