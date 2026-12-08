import Collatz.Ledger.TriplingPositiveOffsetSignedFold

namespace CollatzConjecture

open Function

namespace TriplingPositiveOffsetSignedFold

set_option maxHeartbeats 1800000

/-- An arbitrary offset changes the divisibility constraint on the signed
reference. The affine replay still starts at `seed - 1`. -/
def Certificate.ValidAt (cert : Certificate) (offset L p : ℕ) : Prop :=
  0 < cert.seed ∧ cert.seed < 2 ^ L ∧ 3 ^ p * cert.seed + offset = 2 ^ L * cert.cofactor ∧
    shortcutStep^[L] (cert.seed - 1) = 3 * cert.cofactor + 1 ∧
    shortcutSlope L (cert.seed - 1) = 3 ^ (p + 1)

instance (cert : Certificate) (offset L p : ℕ) : Decidable (cert.ValidAt offset L p) := by
  unfold Certificate.ValidAt
  infer_instance

theorem ordinaryFoldAt {cert : Certificate} {offset L p A z : ℕ} (hcert : cert.ValidAt offset L p)
    (hphysical : 3 ^ p * A + offset = 2 ^ L * z) : shortcutStep^[L] (A - 1) = 3 * z + 1 := by
  obtain ⟨hpos, hsmall, hseed, hstep, hslope⟩ := hcert
  have hmod : 3 ^ p * A + offset ≡ 3 ^ p * cert.seed + offset [MOD 2 ^ L] := by
    rw [hphysical, hseed]
    change (2 ^ L * z) % (2 ^ L) = (2 ^ L * cert.cofactor) % (2 ^ L)
    simp
  have hcop : Nat.Coprime (2 ^ L) (3 ^ p) := ((by decide : Nat.Coprime 2 3).pow_left L).pow_right p
  have ha := (Nat.ModEq.add_right_cancel' offset hmod).cancel_left_of_coprime hcop
  change A % (2 ^ L) = cert.seed % (2 ^ L) at ha
  rw [Nat.mod_eq_of_lt hsmall] at ha
  let j := A / 2 ^ L
  have hA : A = cert.seed + 2 ^ L * j := by dsimp [j]; rw [← ha, Nat.mod_add_div]
  have hz : z = cert.cofactor + 3 ^ p * j := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ L by positivity)
    calc
      _ = 3 ^ p * A + offset := hphysical.symm
      _ = (3 ^ p * cert.seed + offset) + 3 ^ p * (2 ^ L * j) := by rw [hA]; ring
      _ = _ := by rw [hseed]; ring
  rw [show A - 1 = (cert.seed - 1) + 2 ^ L * j by omega, shortcutIterate_add_pow, hstep, hslope, hz, pow_succ]
  ring

/-- The offset equation forces the initial `h` halvings to end at an odd
integer. The one odd shortcut and the remaining halvings reach `z`. -/
theorem phaseChange {X h L z : ℕ} (hX : 0 < X) (hh : 2 ≤ h) (hL : h + 1 ≤ L)
    (hshift : 3 * X + (2 ^ h - 3) = 2 ^ L * z) :
    ∃ s, X = 1 + 2 ^ h * s ∧ Odd s ∧ shortcutStep^[L] (X - 1) = z := by
  let y := 2 ^ (L - (h + 1)) * z
  have hpow : 3 ≤ (2 : ℕ) ^ h := (by decide : 3 ≤ (2 : ℕ) ^ 2).trans
    (Nat.pow_le_pow_right (by decide) hh)
  have hsplit : (2 : ℕ) ^ L = 2 ^ h * (2 * 2 ^ (L - (h + 1))) := by
    calc
      _ = 2 ^ ((h + 1) + (L - (h + 1))) := congrArg (fun n => (2 : ℕ) ^ n) (by omega)
      _ = _ := by rw [pow_add, pow_succ]; ring
  have he : 3 * (X - 1) + 2 ^ h = 2 ^ h * (2 * y) := by
    calc
      _ = 3 * X + (2 ^ h - 3) := by omega
      _ = 2 ^ L * z := hshift
      _ = _ := by rw [hsplit]; dsimp only [y]; ring
  have hdiv : 2 ^ h ∣ 3 * (X - 1) := by
    have hmod := Nat.mod_eq_zero_of_dvd (show 2 ^ h ∣ 3 * (X - 1) + 2 ^ h from ⟨_, he⟩)
    rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  have hcop : Nat.Coprime (2 ^ h) 3 := (by decide : Nat.Coprime 2 3).pow_left h
  obtain ⟨s, hs⟩ := hcop.dvd_of_dvd_mul_left hdiv
  have hcancel : 3 * s + 1 = 2 * y := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ h by positivity)
    calc
      _ = 3 * (X - 1) + 2 ^ h := by rw [hs]; ring
      _ = _ := he
  have hsodd : Odd s := Nat.odd_iff.mpr (by omega)
  have hstep : shortcutStep s = y := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hsodd)]
    omega
  have hhalves : shortcutStep^[h] (X - 1) = s := by rw [hs]; exact shortcutFork_halvings h s
  refine ⟨s, by omega, hsodd, ?_⟩
  rw [← (show (L - (h + 1)) + (1 + h) = L by omega), iterate_add_apply,
    iterate_add_apply, hhalves, iterate_one, hstep]
  exact shortcutFork_halvings _ _

private theorem depthFoldLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i x y : ℕ} (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- After the first halving exit at depth `h`, the new offset is `2^h - 3`.
The same coefficient drop `p - 1` applies at every certified depth. -/
theorem shiftedOddRunLabelAtDepth {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {cert : Certificate} {v w a p h L z : ℕ} (hcert : cert.ValidAt (2 ^ h - 3) L p)
    (hp1 : 1 ≤ p) (hh : 2 ≤ h) (hL : h + 1 ≤ L) (hw : 0 < w) (hz : Odd z)
    (hrun : v + 1 = 2 ^ (a + (p - 1)) * w) (hshift : 3 ^ (a + p) * w + (2 ^ h - 3) = 2 ^ L * z) :
    P v ↔ P (2 ^ a * w - 1) := by
  let r := a + (p - 1)
  let X := 3 ^ r * w
  have hsame : 3 * X = 3 ^ (a + p) * w := by
    dsimp [X, r]
    rw [show a + p = a + (p - 1) + 1 by omega, pow_succ]
    ring
  have hxshift : 3 * X + (2 ^ h - 3) = 2 ^ L * z := by rw [hsame]; exact hshift
  obtain ⟨_, _, _, hchange⟩ := phaseChange (show 0 < X by dsimp [X]; positivity) hh hL hxshift
  change v + 1 = 2 ^ r * w at hrun
  have hrunStep := adaptive_odd_shift r w hw
  rw [show 2 ^ r * w - 1 = v by omega] at hrunStep
  have htoward := (depthFoldLabel hp hrunStep).trans (depthFoldLabel hp hchange)
  have hscaled : 3 ^ p * (3 ^ a * w) + (2 ^ h - 3) = 2 ^ L * z := by
    rw [← hshift, pow_add]
    ring
  have hstart := depthFoldLabel hp (adaptive_odd_shift a w hw)
  have hlift := depthFoldLabel hp (ordinaryFoldAt hcert hscaled)
  have hz2 : 3 * z + 1 = 2 * shortcutStep z := by
    have hparity := Nat.odd_iff.mp hz
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hz)]
    omega
  have hlast : P (3 * z + 1) ↔ P z := by
    rw [hz2]
    exact (depthFoldLabel hp (shortcutFork_halvings 1 (shortcutStep z))).trans (hp z).symm
  exact htoward.trans ((hstart.trans (hlift.trans hlast)).symm)

structure DepthRow where
  h : ℕ
  clock : ℕ
  p : ℕ
  certificate : Certificate

def depthRow (i : Fin 8) : DepthRow := ![
  ⟨3, 25, 10, ⟨33451011, 58867⟩⟩,
  ⟨4, 22, 10, ⟨1408827, 19834⟩⟩,
  ⟨5, 33, 10, ⟨4173571499, 28690⟩⟩,
  ⟨6, 36, 15, ⟨21613964809, 4513084⟩⟩,
  ⟨7, 23, 10, ⟨5803083, 40849⟩⟩,
  ⟨8, 26, 10, ⟨21610443, 19015⟩⟩,
  ⟨9, 25, 11, ⟨964505, 5092⟩⟩,
  ⟨10, 24, 10, ⟨15791307, 55579⟩⟩] i

theorem depthRow_valid (i : Fin 8) :
    let row := depthRow i
    2 ≤ row.h ∧ row.h + 1 ≤ row.clock ∧ 1 ≤ row.p ∧
      row.certificate.ValidAt (2 ^ row.h - 3) row.clock row.p := by
  fin_cases i <;> decide +kernel

#print axioms ordinaryFoldAt
#print axioms phaseChange
#print axioms shiftedOddRunLabelAtDepth
#print axioms depthRow_valid

end TriplingPositiveOffsetSignedFold

def TriplingShiftedOddRunDepthIntervalCovered (b : ℕ) : Prop :=
  ∃ (i : Fin 8) (d D g u v a w z m x : ℕ),
    let row := TriplingPositiveOffsetSignedFold.depthRow i
    b = 2 ^ d * u ∧ 2 ≤ g ∧ (D = d + 2 ∨ D = d + 3) ∧ 0 < u ∧ 0 < w ∧ Odd z ∧
    3 ^ D * u = 1 + 2 ^ g * v ∧ v + 1 = 2 ^ (a + (row.p - 1)) * w ∧
    3 ^ (a + row.p) * w + (2 ^ row.h - 3) = 2 ^ row.clock * z ∧
    shortcutStep^[m] u = x ∧ 0 < x ∧ 0 < 2 ^ a * w - 1 ∧ 38 * x < b ∧
    (38 * (2 ^ a * w - 1) < b ∨ 38 * (3 ^ D + (2 ^ g - 1)) ≤ 2 ^ (d + g + (row.p - 1)))

theorem triplingAgreement_of_shiftedOddRunDepthIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingShiftedOddRunDepthIntervalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨i, d, D, g, u, v, a, w, z, m, x, hb, hg, hphase, hu, hw, hz,
    hphysical, hrun, hshift, hvisit, hx, hdonor, hlower, hbudget⟩ := h
  obtain ⟨hh, hL, hp1, hcert⟩ := TriplingPositiveOffsetSignedFold.depthRow_valid i
  have hupper : 38 * (2 ^ a * w - 1) < b := by
    rcases hbudget with hd | hc
    · exact hd
    · rw [hb]
      exact triplingSignedOddRunInterval_price_of_coefficient hu hw hphysical hrun hc
  have hmin := (extendedTriplingWeight_ge b).trans (hW.1 b)
  exact triplingAgreement_of_signedOddRunVisits hp hW hb hg hphase hu hphysical
    (TriplingPositiveOffsetSignedFold.shiftedOddRunLabelAtDepth hp hcert hp1 hh hL hw hz hrun hshift)
    hvisit hx hdonor (hlower.trans_le hmin) (hupper.trans_le hmin) hbelow

#print axioms triplingAgreement_of_shiftedOddRunDepthIntervalCovered

end CollatzConjecture
