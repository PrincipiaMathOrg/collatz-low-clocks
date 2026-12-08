import Collatz.Ledger.TriplingUpperPrefixRun
import Collatz.Ledger.TriplingUpperHalvingProfiles

namespace CollatzConjecture

open Function

private theorem upperPrefixZeroLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j x y : ℕ} (h : shortcutStep^[j] x = y) : P x ↔ P y := by
  subst y
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A signed rational reference reaches zero after clearing its ternary denominator. -/
structure TriplingShiftedZeroLanding (M : ℕ) (A : ℤ) where
  clock : ℕ
  seed : ℕ
  offset : ℤ
  seed_lt : seed < 2 ^ clock
  residue : (3 : ℤ) ^ M * seed + A = 2 ^ clock * offset
  destination : (shortcutStep^[clock] seed : ℤ) = offset
  slope : shortcutSlope clock seed = 3 ^ M

/-- Lower replay at a zero anchor leaves only halvings before the common upper cofactor. -/
theorem triplingShiftedZero_lift {M : ℕ} {A : ℤ} {u H X : ℕ}
    (profile : TriplingShiftedZeroLanding M A) (hX : 0 < X)
    (hshape : (3 : ℤ) ^ M * u + A = 2 ^ (profile.clock + H) * X) :
    shortcutStep^[profile.clock] u = 2 ^ H * X := by
  let t := profile.clock
  let Y := (2 : ℕ) ^ H * X
  have hY : 0 < Y := by dsimp [Y]; positivity
  let replay : TriplingShiftedPositiveLanding M (A - (2 : ℤ) ^ t) :=
    ⟨t, 0, profile.seed, profile.offset - 1, profile.seed_lt,
      by calc
        _ = ((3 : ℤ) ^ M * profile.seed + A) - 2 ^ t := by ring
        _ = _ := by rw [profile.residue]; ring,
      by calc
        _ = profile.offset := profile.destination
        _ = _ := by ring,
      by simpa only [Nat.add_zero] using profile.slope⟩
  have hYcast : ((Y - 1 : ℕ) : ℤ) = (2 : ℤ) ^ H * X - 1 := by
    rw [Int.ofNat_sub (show 1 ≤ Y by omega)]
    push_cast [Y]
    rfl
  have hshift : (3 : ℤ) ^ M * u + (A - 2 ^ t) = 2 ^ (replay.clock + 0) * (Y - 1 : ℕ) := calc
    _ = ((3 : ℤ) ^ M * u + A) - 2 ^ t := by ring
    _ = _ := by rw [hshape, hYcast, pow_add (2 : ℤ) profile.clock H]; dsimp [replay, t]; ring
  have h := triplingShiftedPositive_lift replay hshift
  change shortcutStep^[t] u = 1 + 2 ^ 0 * (3 ^ 0 * (Y - 1)) at h
  simp only [pow_zero, one_mul] at h
  change shortcutStep^[t] u = Y
  omega

/-- If the shifted reference induced by an upper prefix reaches zero at matched
odd count, the two actual arms share an ordinary shortcut endpoint. -/
theorem triplingAgreement_of_upperPrefixZeroLanding {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b d D u g v h m z w H X : ℕ}
    (profile : TriplingShiftedZeroLanding (D + m) ((2 : ℤ) ^ g * z - 3 ^ m))
    (hphase : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u) (hg : 2 ≤ g)
    (hu : 3 ^ D * u = 1 + 2 ^ g * v) (hX : 0 < X)
    (hrun : shortcutStep^[h] v = w) (ha : 2 ^ h * w = 3 ^ m * v + z) (hw : w = 2 ^ H * X)
    (hclock : profile.clock ≤ g + h + H) : P b ↔ P (9 * b - 1) := by
  let G := g + h + H
  change profile.clock ≤ G at hclock
  have huPos : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hu
    omega
  have hs := triplingUpperPrefix_shape hu ha hw
  change (3 : ℤ) ^ (D + m) * u + (2 ^ g * z - 3 ^ m) = 2 ^ G * X at hs
  conv at hs => rhs; rw [← Nat.add_sub_of_le hclock]
  have hlow := triplingShiftedZero_lift profile hX hs
  have hL : P b ↔ P X := by
    rw [hb]
    exact (upperPrefixZeroLabel hp (shortcutFork_halvings d u)).trans
      ((upperPrefixZeroLabel hp hlow).trans (upperPrefixZeroLabel hp (shortcutFork_halvings _ X)))
  have hR : P (9 * b - 1) ↔ P X := by
    rw [hb]
    exact (triplingUpperHalving_upperLabel hp huPos hg hphase hu).trans
      ((upperPrefixZeroLabel hp hrun).trans (upperPrefixZeroLabel hp (hw ▸ shortcutFork_halvings H X)))
  exact hL.trans hR.symm

private def zeroPrefix237 : TriplingShiftedZeroLanding (2 + 2) ((2 : ℤ) ^ 2 * 67 - 3 ^ 2) :=
  ⟨7, 109, 71, by decide, by decide, by decide, by decide⟩

/-- A seven-step prefix with two odd inputs gives a free merger at every lift of 237. -/
theorem triplingAgreement_of_upperPrefixMod512 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (hb : b % 512 = 237) : P b ↔ P (9 * b - 1) := by
  let q := b / 512
  let v := 533 + 1152 * q
  let w := 38 + 81 * q
  have hbRep : b = 237 + 512 * q := by simpa [q, hb] using (Nat.mod_add_div b 512).symm
  have hu : 3 ^ 2 * b = 1 + 2 ^ 2 * v := by dsimp [v]; omega
  have ha : 2 ^ 7 * w = 3 ^ 2 * v + 67 := by dsimp [w, v]; omega
  have hrun : shortcutStep^[7] v = w := by
    rw [show v = 533 + 2 ^ 7 * (9 * q) by dsimp [v]; ring, shortcutIterate_add_pow,
      show shortcutStep^[7] 533 = 38 by decide, show shortcutSlope 7 533 = 9 by decide]
    dsimp [w]
    ring
  exact triplingAgreement_of_upperPrefixZeroLanding hp (d := 0) (H := 0) (X := w) zeroPrefix237 (Or.inl rfl)
    (by simp) (by decide) hu (by dsimp [w]; omega) hrun ha (by simp) (by decide)

/-- At the exact replay clock after an arbitrary upper prefix, the actual arms merge
through the next odd step of the upper cofactor. -/
theorem triplingAgreement_of_upperPrefixPositiveClock {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b d D u g v h m z w H X : ℕ}
    (profile : TriplingShiftedPositiveLanding (D + m) ((2 : ℤ) ^ g * z - 3 ^ m))
    (hphase : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u) (hg : 2 ≤ g)
    (hu : 3 ^ D * u = 1 + 2 ^ g * v) (hx : Odd X)
    (hrun : shortcutStep^[h] v = w) (ha : 2 ^ h * w = 3 ^ m * v + z) (hw : w = 2 ^ H * X)
    (hclock : (profile.excess = 0 ∧ g + h + H = profile.clock + 2) ∨
      (profile.excess = 1 ∧ g + h + H = profile.clock)) : P b ↔ P (9 * b - 1) := by
  have huPos : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hu
    omega
  have hxstep : 1 + 3 * X = 2 * shortcutStep X := by
    have := Nat.odd_iff.mp hx
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hx)]
    omega
  have hnext : P (1 + 3 * X) ↔ P X := by
    rw [hxstep, show 2 * shortcutStep X = 2 ^ 1 * shortcutStep X by rw [pow_one]]
    exact (upperPrefixZeroLabel hp (shortcutFork_halvings 1 (shortcutStep X))).trans (hp X).symm
  have hs := triplingUpperPrefix_shape hu ha hw
  have hL : P u ↔ P (1 + 3 * X) := by
    rcases hclock with ⟨hE, hGt⟩ | ⟨hE, hGt⟩
    · rw [hGt] at hs
      have hlow : shortcutStep^[profile.clock] u = 1 + 4 * X := by
        simpa only [hE, pow_zero, one_mul, show (2 : ℕ) ^ 2 = 4 by decide] using
          triplingShiftedPositive_lift profile hs
      have hcycle : shortcutStep^[2] (1 + 4 * X) = 1 + 3 * X := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, shortcutIterate_add_pow,
          show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
      exact (upperPrefixZeroLabel hp hlow).trans (upperPrefixZeroLabel hp hcycle)
    · rw [show g + h + H = profile.clock + 0 by simpa only [Nat.add_zero] using hGt] at hs
      have hlow : shortcutStep^[profile.clock] u = 1 + 3 * X := by
        simpa only [hE, pow_zero, pow_one, one_mul] using triplingShiftedPositive_lift profile hs
      exact upperPrefixZeroLabel hp hlow
  have hR : P (9 * b - 1) ↔ P X := by
    rw [hb]
    exact (triplingUpperHalving_upperLabel hp huPos hg hphase hu).trans
      ((upperPrefixZeroLabel hp hrun).trans (upperPrefixZeroLabel hp (hw ▸ shortcutFork_halvings H X)))
  have hbLabel : P b ↔ P u := by rw [hb]; exact upperPrefixZeroLabel hp (shortcutFork_halvings d u)
  exact hbLabel.trans (hL.trans (hnext.trans hR.symm))

/-- The initial-clock rule is the case of an empty upper prefix. -/
theorem triplingAgreement_of_positiveLandingClock {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b d D u g v t E : ℕ} (profile : TriplingUpperHalvingLanding D t E)
    (hphase : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u) (hg : 2 ≤ g) (hv : Odd v)
    (hu : 3 ^ D * u = 1 + 2 ^ g * v)
    (hclock : (E = 0 ∧ g = t + 2) ∨ (E = 1 ∧ g = t)) : P b ↔ P (9 * b - 1) := by
  let replay : TriplingShiftedPositiveLanding (D + 0) ((2 : ℤ) ^ g * (0 : ℕ) - 3 ^ 0) :=
    ⟨t, E, profile.seed, profile.offset, profile.seed_lt,
      by
        have hs : (3 : ℤ) ^ D * profile.seed = 1 + 2 ^ t * profile.offset := by exact_mod_cast profile.residue
        simp only [Nat.add_zero, Nat.cast_zero, mul_zero, pow_zero, zero_sub]
        rw [hs]
        ring,
      by exact_mod_cast profile.destination, by simpa only [Nat.add_zero] using profile.slope⟩
  exact triplingAgreement_of_upperPrefixPositiveClock hp (h := 0) (m := 0) (z := 0) (w := v) (H := 0) (X := v)
    replay hphase hb hg hu hv rfl (by simp) (by simp) (by simpa only [Nat.add_zero] using hclock)

private def twoOddPrefixClock11 : TriplingShiftedPositiveLanding (2 + 2) ((2 : ℤ) ^ 2 * 5 - 3 ^ 2) :=
  ⟨9, 0, 101, 16, by decide, by decide, by decide, by decide⟩

/-- The two-odd prefix with a later upper clock of seven already merges on this short class. -/
theorem triplingAgreement_of_twoOddUpperPrefixClock11 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hb : b % 4096 = 2149) :
    P b ↔ P (9 * b - 1) := by
  let q := b / 4096
  let v := 4835 + 9216 * q
  let X := 85 + 162 * q
  let w := (2 : ℕ) ^ 7 * X
  have hbRep : b = 2149 + 4096 * q := by simpa [q, hb] using (Nat.mod_add_div b 4096).symm
  have hu : 3 ^ 2 * b = 1 + 2 ^ 2 * v := by dsimp [v]; omega
  have hx : Odd X := Nat.odd_iff.mpr (by dsimp [X]; omega)
  have ha : 2 ^ 2 * w = 3 ^ 2 * v + 5 := by dsimp [w, v, X]; omega
  have hrun : shortcutStep^[2] v = w := by
    rw [show v = 4835 + 2 ^ 2 * (2304 * q) by dsimp [v]; ring, shortcutIterate_add_pow,
      show shortcutStep^[2] 4835 = 10880 by decide, show shortcutSlope 2 4835 = 9 by decide]
    dsimp [w, X]
    ring
  exact triplingAgreement_of_upperPrefixPositiveClock hp (d := 0) (H := 7) (X := X)
    twoOddPrefixClock11 (Or.inl rfl) (by simp) (by decide) hu hx hrun ha rfl (by decide)

/-- The free attachment is independent of the later upper trajectory and uses only
the exact initial upper depth and the certified lower clock and odd count. -/
def TriplingPositiveLandingClockCovered (b : ℕ) : Prop :=
  ∃ d D u g v : ℕ, d ≤ 39 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    2 ≤ g ∧ Odd v ∧ 3 ^ D * u = 1 + 2 ^ g * v ∧
    ((triplingUpperHalvingExcess D = 0 ∧ g = triplingUpperHalvingClock D + 2) ∨
      (triplingUpperHalvingExcess D = 1 ∧ g = triplingUpperHalvingClock D))

def TriplingUpperPrefixFreeCovered (b : ℕ) : Prop :=
  b % 512 = 237 ∨ b % 4096 = 2149 ∨ TriplingPositiveLandingClockCovered b

theorem triplingAgreement_of_upperPrefixFreeCovered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hcase : TriplingUpperPrefixFreeCovered b) :
    P b ↔ P (9 * b - 1) := by
  rcases hcase with hmod | hmod | ⟨d, D, u, g, v, hd, hphase, hb, hg, hv, hu, hc⟩
  · exact triplingAgreement_of_upperPrefixMod512 hp hmod
  · exact triplingAgreement_of_twoOddUpperPrefixClock11 hp hmod
  · obtain ⟨profile⟩ := triplingUpperHalving_landing (show 2 ≤ D by omega) (show D ≤ 42 by omega)
    exact triplingAgreement_of_positiveLandingClock hp profile hphase hb hg hv hu hc

#print axioms triplingShiftedZero_lift
#print axioms triplingAgreement_of_upperPrefixZeroLanding
#print axioms triplingAgreement_of_upperPrefixPositiveClock
#print axioms triplingAgreement_of_twoOddUpperPrefixClock11
#print axioms triplingAgreement_of_positiveLandingClock
#print axioms triplingAgreement_of_upperPrefixFreeCovered

end CollatzConjecture
