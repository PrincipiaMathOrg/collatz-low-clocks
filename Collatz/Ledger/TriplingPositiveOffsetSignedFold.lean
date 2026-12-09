import Collatz.Ledger.TriplingSignedOddRunInterval

namespace CollatzConjecture

open Function

namespace TriplingPositiveOffsetSignedFold

structure Certificate where
  seed : ℕ
  cofactor : ℕ

/-- The exit uses `3^p * A + 1` after the sign change. The donor
still starts at `A - 1`, so a preceding odd run can be retimed. -/
def Certificate.Valid (cert : Certificate) (H p : ℕ) : Prop :=
  0 < cert.seed ∧ cert.seed < 2 ^ H ∧ 3 ^ p * cert.seed + 1 = 2 ^ H * cert.cofactor ∧
    shortcutStep^[H] (cert.seed - 1) = 3 * cert.cofactor + 1 ∧
    shortcutSlope H (cert.seed - 1) = 3 ^ (p + 1)

instance (cert : Certificate) (H p : ℕ) : Decidable (cert.Valid H p) := by
  unfold Certificate.Valid
  infer_instance

theorem clock38 : (⟨202761697935, 2572001269⟩ : Certificate).Valid 38 20 := by decide +kernel

theorem ordinaryFold {cert : Certificate} {H p A z : ℕ} (hcert : cert.Valid H p)
    (hphysical : 3 ^ p * A + 1 = 2 ^ H * z) : shortcutStep^[H] (A - 1) = 3 * z + 1 := by
  obtain ⟨hpos, hsmall, hseed, hstep, hslope⟩ := hcert
  have hmod : 3 ^ p * A + 1 ≡ 3 ^ p * cert.seed + 1 [MOD 2 ^ H] := by
    rw [hphysical, hseed]
    change (2 ^ H * z) % (2 ^ H) = (2 ^ H * cert.cofactor) % (2 ^ H)
    simp
  have hcop : Nat.Coprime (2 ^ H) (3 ^ p) := ((by decide : Nat.Coprime 2 3).pow_left H).pow_right p
  have ha := (Nat.ModEq.add_right_cancel' 1 hmod).cancel_left_of_coprime hcop
  change A % (2 ^ H) = cert.seed % (2 ^ H) at ha
  rw [Nat.mod_eq_of_lt hsmall] at ha
  let j := A / 2 ^ H
  have hA : A = cert.seed + 2 ^ H * j := by dsimp [j]; rw [← ha, Nat.mod_add_div]
  have hz : z = cert.cofactor + 3 ^ p * j := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ H by positivity)
    calc
      _ = 3 ^ p * A + 1 := hphysical.symm
      _ = (3 ^ p * cert.seed + 1) + 3 ^ p * (2 ^ H * j) := by rw [hA]; ring
      _ = _ := by rw [hseed]; ring
  rw [show A - 1 = (cert.seed - 1) + 2 ^ H * j by omega, shortcutIterate_add_pow, hstep, hslope, hz, pow_succ]
  ring

private theorem labelOfReplay {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i x y : ℕ} (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- An exit of depth two changes the sign of the constant. At the next
even run, the positive-offset certificate recovers a signed interval donor. -/
theorem shiftedOddRunLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {cert : Certificate} {v w a p H z : ℕ} (hcert : cert.Valid H p) (hp1 : 1 ≤ p)
    (hH : 3 ≤ H) (hw : 0 < w) (hz : Odd z) (hrun : v + 1 = 2 ^ (a + (p - 1)) * w)
    (hmod : (3 ^ (a + (p - 1)) * w) % 8 = 5) (hshift : 3 ^ (a + p) * w + 1 = 2 ^ H * z) :
    P v ↔ P (2 ^ a * w - 1) := by
  let X := 3 ^ (a + (p - 1)) * w
  let s := (X - 1) / 4
  have hXmod : X % 8 = 5 := hmod
  have hX : X = 1 + 2 ^ 2 * s := by dsimp [s]; omega
  have hs : Odd s := Nat.odd_iff.mpr (by dsimp [s]; omega)
  have hthree : 3 * X + 1 = 2 ^ H * z := by
    dsimp [X]
    rw [show a + p = a + (p - 1) + 1 by omega, pow_succ] at hshift
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hshift
  have hscale : 3 * X + 1 = 8 * (2 ^ (H - 3) * z) := calc
    _ = 2 ^ H * z := hthree
    _ = 2 ^ (3 + (H - 3)) * z := congrArg (fun h => (2 : ℕ) ^ h * z) (by omega)
    _ = _ := by rw [pow_add]; ring
  have hshiftStep : shortcutStep s = 2 ^ (H - 3) * z := by
    have hne : ¬ Even s := Nat.not_even_iff_odd.mpr hs
    rw [shortcutStep, ite_eq_right hne]
    omega
  have lower := triplingOrdinaryOddRun_label hp hrun hX
  have hnext : P s ↔ P (2 ^ (H - 3) * z) := by rw [← hshiftStep]; exact hp s
  have toward := lower.trans (hnext.trans (labelOfReplay hp (shortcutFork_halvings (H - 3) z)))
  have hscaled : 3 ^ p * (3 ^ a * w) + 1 = 2 ^ H * z := by
    rw [← hshift, pow_add]; ring
  have hstart := labelOfReplay hp (adaptive_odd_shift a w hw)
  have hlift := labelOfReplay hp (ordinaryFold hcert hscaled)
  have hz2 : 3 * z + 1 = 2 * shortcutStep z := by
    have hne : ¬ Even z := Nat.not_even_iff_odd.mpr hz
    have hz1 := Nat.odd_iff.mp hz
    rw [shortcutStep, ite_eq_right hne]
    omega
  have hlast : P (3 * z + 1) ↔ P z := by
    rw [hz2]
    exact (labelOfReplay hp (shortcutFork_halvings 1 (shortcutStep z))).trans (hp z).symm
  exact toward.trans ((hstart.trans (hlift.trans hlast)).symm)

#print axioms clock38
#print axioms ordinaryFold
#print axioms shiftedOddRunLabel

end TriplingPositiveOffsetSignedFold

def TriplingShiftedOddRunIntervalCovered (b : ℕ) : Prop :=
  ∃ (cert : TriplingPositiveOffsetSignedFold.Certificate) (d D g u v a p H w z m x : ℕ),
    cert.Valid H p ∧ b = 2 ^ d * u ∧ 2 ≤ g ∧ (D = d + 2 ∨ D = d + 3) ∧ 0 < u ∧ 0 < w ∧ Odd z ∧
    1 ≤ p ∧ 3 ≤ H ∧ 3 ^ D * u = 1 + 2 ^ g * v ∧ v + 1 = 2 ^ (a + (p - 1)) * w ∧
    (3 ^ (a + (p - 1)) * w) % 8 = 5 ∧ 3 ^ (a + p) * w + 1 = 2 ^ H * z ∧
    shortcutStep^[m] u = x ∧ 0 < x ∧ 0 < 2 ^ a * w - 1 ∧ 38 * x < b ∧ 38 * (2 ^ a * w - 1) < b

theorem triplingAgreement_of_shiftedOddRunIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingShiftedOddRunIntervalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨cert, d, D, g, u, v, a, p, H, w, z, m, x, hcert, hb, hg, hphase, hu, hw, hz, hp1, hH,
    hphysical, hrun, hmod, hshift, hvisit, hx, hdonor, hlower, hupper⟩ := h
  have hmin := (extendedTriplingWeight_ge b).trans (hW.1 b)
  exact triplingAgreement_of_signedOddRunVisits hp hW hb hg hphase hu hphysical
    (TriplingPositiveOffsetSignedFold.shiftedOddRunLabel hp hcert hp1 hH hw hz hrun hmod hshift)
    hvisit hx hdonor (hlower.trans_le hmin) (hupper.trans_le hmin) hbelow

#print axioms triplingAgreement_of_shiftedOddRunIntervalCovered

end CollatzConjecture
