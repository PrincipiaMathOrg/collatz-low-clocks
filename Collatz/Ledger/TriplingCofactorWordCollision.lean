import Collatz.Ledger.TriplingTwoOddAlternateWord

namespace CollatzConjecture

open Function

private theorem cofactorWordLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j x y : ℕ} (h : shortcutStep^[j] x = y) : P x ↔ P y := by
  subst y
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem cofactorWordUpper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (d : ℕ) {u : ℕ} (hu : 0 < u) :
    P (9 * (2 ^ d * u) - 1) ↔ P (3 ^ (d + 2) * u - 1) := by
  have h := adaptive_odd_shift d (9 * u) (by omega)
  rw [show 2 ^ d * (9 * u) = 9 * (2 ^ d * u) by ring,
    show 3 ^ d * (9 * u) = 3 ^ (d + 2) * u by rw [pow_add]; ring] at h
  exact cofactorWordLabel hp h

/-- Two arbitrary words with the same resulting affine map transfer the upper
label to a cheaper base with the same odd cofactor. -/
theorem triplingAgreement_of_cofactorWordCollision {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d e u : ℕ} {w z : List Bool} (hu : 0 < u) (he : e ≤ d) (hdrop : 6 ∣ d - e)
    (hadm : (2 ^ d * u) % 9 = 1) (hprice : W (2 ^ e * u) < W (2 ^ d * u))
    (hclock : w.length = z.length)
    (hslope : d + w.count true = e + z.count true)
    (hoffset : triplingShortcutWordConstant w + 3 ^ z.count true =
      triplingShortcutWordConstant z + 3 ^ w.count true)
    (hparity : 2 ^ w.length ∣
      3 ^ w.count true * (3 ^ (d + 2) * u - 1) + triplingShortcutWordConstant w)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hmod : (2 : ℕ) ^ (d - e) ≡ 1 [MOD 9] := by
    obtain ⟨k, hk⟩ := hdrop
    rw [hk, pow_mul]
    simpa only [one_pow] using (by decide : Nat.ModEq 9 (2 ^ 6) 1).pow k
  have hsmaller : (2 ^ e * u) % 9 = 1 := by
    have hc := hmod.mul_right (2 ^ e * u)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel he, one_mul] at hc
    change (2 ^ d * u) % 9 = (2 ^ e * u) % 9 at hc
    exact hc.symm.trans hadm
  have hm (v k : ℕ) : 3 ^ v ≤ 3 ^ v * (3 ^ (k + 2) * u) := by
    have ht : 0 < 3 ^ (k + 2) * u := by positivity
    exact Nat.le_mul_of_pos_right _ ht
  have hsame : 3 ^ w.count true * (3 ^ (d + 2) * u - 1) + triplingShortcutWordConstant w =
      3 ^ z.count true * (3 ^ (e + 2) * u - 1) + triplingShortcutWordConstant z := by
    have hE : w.count true + (d + 2) = z.count true + (e + 2) := by omega
    have hs : 3 ^ w.count true * (3 ^ (d + 2) * u) =
        3 ^ z.count true * (3 ^ (e + 2) * u) := by
      simp only [← mul_assoc, ← pow_add, hE]
    have hwle := hm (w.count true) d
    have hzle := hm (z.count true) e
    simp only [Nat.mul_sub, mul_one]
    omega
  obtain ⟨y, hy⟩ := hparity
  have hz : 3 ^ z.count true * (3 ^ (e + 2) * u - 1) + triplingShortcutWordConstant z =
      2 ^ z.length * y := by rw [← hsame, hy, hclock]
  have hl := cofactorWordLabel hp (shortcutFork_halvings d u)
  have hl' := cofactorWordLabel hp (shortcutFork_halvings e u)
  have hupper := (cofactorWordUpper hp d hu).trans
    (cofactorWordLabel hp (shortcutIterate_of_prescribedWord hy))
  have hupper' := (cofactorWordUpper hp e hu).trans
    (cofactorWordLabel hp (shortcutIterate_of_prescribedWord hz))
  have hpaid := hbelow (2 ^ e * u) (by positivity) hsmaller hprice
  exact hl.trans (hl'.symm.trans (hpaid.trans (hupper'.trans hupper.symm)))

/-- One base determines the valid parity word on its whole dyadic progression. -/
theorem triplingCofactorWord_divides_of_modEq {u u₀ d : ℕ} {w : List Bool}
    (hu : 0 < u) (hu₀ : 0 < u₀)
    (h : Nat.ModEq (2 ^ w.length) u u₀)
    (h₀ : 2 ^ w.length ∣
      3 ^ w.count true * (3 ^ (d + 2) * u₀ - 1) + triplingShortcutWordConstant w) :
    2 ^ w.length ∣
      3 ^ w.count true * (3 ^ (d + 2) * u - 1) + triplingShortcutWordConstant w := by
  have ha : 1 ≤ 3 ^ (d + 2) * u := Nat.succ_le_of_lt (by positivity)
  have ha₀ : 1 ≤ 3 ^ (d + 2) * u₀ := Nat.succ_le_of_lt (by positivity)
  have hshift : Nat.ModEq (2 ^ w.length)
      ((3 ^ (d + 2) * u - 1) + 1) ((3 ^ (d + 2) * u₀ - 1) + 1) := by
    simpa only [Nat.sub_add_cancel ha, Nat.sub_add_cancel ha₀] using h.mul_left (3 ^ (d + 2))
  have hsub := Nat.ModEq.add_right_cancel' 1 hshift
  have hsum := (hsub.mul_left (3 ^ w.count true)).add_right (triplingShortcutWordConstant w)
  unfold Nat.ModEq at hsum
  exact Nat.dvd_of_mod_eq_zero (hsum.trans (Nat.mod_eq_zero_of_dvd h₀))

/-- A bounded parity-word search may produce a certificate for the comparison. -/
def TriplingCofactorWordCoveredWith (W : ℕ → ℕ) (clock b : ℕ) : Prop :=
  ∃ d e u : ℕ, d < 40 ∧ e ≤ d ∧ 6 ∣ d - e ∧ Odd u ∧ b = 2 ^ d * u ∧
    W (2 ^ e * u) < W b ∧ ∃ w z : List Bool,
      w.length ≤ clock ∧ w.length = z.length ∧
      d + w.count true = e + z.count true ∧
      triplingShortcutWordConstant w + 3 ^ z.count true =
        triplingShortcutWordConstant z + 3 ^ w.count true ∧
      2 ^ w.length ∣
        3 ^ w.count true * (3 ^ (d + 2) * u - 1) + triplingShortcutWordConstant w

theorem triplingAgreement_of_cofactorWordCoveredWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {clock b : ℕ} (hadm : b % 9 = 1)
    (hcovered : TriplingCofactorWordCoveredWith W clock b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, e, u, _, he, hdrop, hu, rfl, hprice, w, z, _, hclock, hslope, hoffset, hparity⟩ := hcovered
  exact triplingAgreement_of_cofactorWordCollision hp hu.pos he hdrop hadm hprice
    hclock hslope hoffset hparity hbelow

#print axioms triplingAgreement_of_cofactorWordCollision
#print axioms triplingCofactorWord_divides_of_modEq
#print axioms triplingAgreement_of_cofactorWordCoveredWith

end CollatzConjecture
