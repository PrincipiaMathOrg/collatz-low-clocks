import Collatz.Ledger.TriplingAboveReferenceSigned

namespace CollatzConjecture

open Function

/-- The absolute price available at unit cofactor for a signed start. -/
def triplingAboveReferenceBudget (d depth threes origin : ℕ) : ℕ :=
  2 ^ d * (2 ^ depth * 3 ^ threes - origin)

/-- The signed reference may be any negative representative with the correct
reference depth. Both dyadic and ternary precision are explicit. -/
structure TriplingAboveReferenceProfile where
  ref : ℕ
  D : ℕ
  a : ℕ
  g : ℕ
  origin : ℕ
  companion : ℕ
  minDepth : ℕ
  precision : ℕ
  threes : ℕ
  lowerPhase : ℕ
  upperPhase : ℕ
  refCases : ref = 1 ∨ ref = 3
  originShape : ∃ k, Odd k ∧ origin + ref = 2 ^ a * k
  reference : ∃ z, Odd z ∧ 3 ^ D * ref = 1 + 2 ^ a * z
  companionShape : 3 ^ D * origin + 1 = 2 ^ g * companion
  companionOdd : Odd companion
  ha : 2 ≤ a
  hag : a < g
  hg : g < precision
  lower : TriplingAboveSignedArm origin precision threes lowerPhase
    (triplingAboveReferenceBudget minDepth precision threes origin)
  upper : TriplingAboveSignedArm companion (precision - g) (threes + D) upperPhase
    (triplingAboveReferenceBudget minDepth precision threes origin)
  lowerRange : 10 ≤ lowerPhase
  upperRange : 10 ≤ upperPhase
  window : 1458 * 2 ^ (max lowerPhase upperPhase - 1) <
    triplingAboveReferenceBudget minDepth precision threes origin

namespace TriplingAboveReferenceProfile

def lowerValue (p : TriplingAboveReferenceProfile) (n q : ℕ) : ℕ :=
  (TriplingSignedLift.mk p.origin (p.precision + n) p.threes).value q

def upperValue (p : TriplingAboveReferenceProfile) (n q : ℕ) : ℕ :=
  (TriplingSignedLift.mk p.companion (p.precision - p.g + n) (p.threes + p.D)).value q

private theorem abovePositive {origin k e n q : ℕ} (h : origin < 2 ^ k) (hq : 0 < q) :
    origin < 2 ^ (k + n) * 3 ^ e * q :=
  h.trans_le ((Nat.pow_le_pow_right (by decide) (by omega : k ≤ k + n)).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hq)))

theorem lower_pos (p : TriplingAboveReferenceProfile) {n q : ℕ} (hq : 0 < q) :
    0 < p.lowerValue n q := Nat.sub_pos_of_lt (abovePositive p.lower.positive hq)

private theorem aboveEven {k e q : ℕ} (hk : 1 ≤ k) :
    (2 ^ k * 3 ^ e * q) % 2 = 0 := by
  have hd : 2 ∣ (2 : ℕ) ^ k := Nat.pow_dvd_pow 2 hk
  exact Nat.mod_eq_zero_of_dvd ((hd.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))

theorem upper_shape (p : TriplingAboveReferenceProfile) {n q : ℕ} (hq : 0 < q) :
    3 ^ p.D * p.lowerValue n q = 1 + 2 ^ p.g * p.upperValue n q := by
  let x := (2 : ℕ) ^ (p.precision - p.g + n) * 3 ^ (p.threes + p.D) * q
  have hx : p.companion ≤ x := (abovePositive p.upper.positive hq).le
  have he : p.g + (p.precision - p.g + n) = p.precision + n := by have := p.hg; omega
  have hs : 3 ^ p.D * (2 ^ (p.precision + n) * 3 ^ p.threes * q) = 2 ^ p.g * x := by
    dsimp only [x]
    rw [show (2 : ℕ) ^ (p.precision + n) = 2 ^ p.g * 2 ^ (p.precision - p.g + n) by rw [← pow_add, he],
      pow_add (3 : ℕ) p.threes p.D]
    ring
  have h := p.companionShape
  have hside := Nat.mul_le_mul_left (2 ^ p.g) hx
  change 3 ^ p.D * (2 ^ (p.precision + n) * 3 ^ p.threes * q - p.origin) =
    1 + 2 ^ p.g * (x - p.companion)
  rw [Nat.mul_sub, Nat.mul_sub, hs]
  omega

theorem upper_odd (p : TriplingAboveReferenceProfile) {n q : ℕ} (hq : 0 < q) :
    Odd (p.upperValue n q) := by
  have he : 1 ≤ p.precision - p.g + n := by have := p.hg; omega
  have h := aboveEven (e := p.threes + p.D) (q := q) he
  have hC := Nat.odd_iff.mp p.companionOdd
  have hpos : p.companion ≤ 2 ^ (p.precision - p.g + n) * 3 ^ (p.threes + p.D) * q :=
    (abovePositive p.upper.positive hq).le
  rw [Nat.odd_iff]
  change (2 ^ (p.precision - p.g + n) * 3 ^ (p.threes + p.D) * q - p.companion) % 2 = 1
  omega

theorem lower_shape (p : TriplingAboveReferenceProfile) {n q : ℕ} (hq : 0 < q) :
    p.lowerValue n q % 4 = p.ref ∧ ∃ t, Odd t ∧ p.lowerValue n q = p.ref + 2 ^ p.a * t := by
  obtain ⟨l, hlOdd, hl⟩ := p.originShape
  let x := (2 : ℕ) ^ (p.precision + n - p.a) * 3 ^ p.threes * q
  let t := x - l
  have ha : p.a + 1 ≤ p.precision := by have hg := p.hg; have hag := p.hag; omega
  have hd : p.a + (p.precision + n - p.a) = p.precision + n := by omega
  have hpow : 2 ^ (p.precision + n) * 3 ^ p.threes * q = 2 ^ p.a * x := calc
    _ = 2 ^ (p.a + (p.precision + n - p.a)) * 3 ^ p.threes * q := by rw [hd]
    _ = _ := by dsimp only [x]; rw [pow_add]; ring
  have hpos : p.origin < 2 ^ (p.precision + n) * 3 ^ p.threes * q :=
    abovePositive p.lower.positive hq
  have hfour : 4 ≤ (2 : ℕ) ^ p.a :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) p.ha
  have href : p.ref < 4 := by rcases p.refCases with h | h <;> omega
  have hlx : l ≤ x := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (2 ^ p.a) (show x + 1 ≤ l by omega)
    rw [mul_add, mul_one, ← hpow, ← hl] at hmul
    omega
  have heven : x % 2 = 0 := aboveEven (by omega)
  have hOdd : Odd t := by
    rw [Nat.odd_iff]
    have := Nat.odd_iff.mp hlOdd
    dsimp only [t]
    omega
  have hu : p.lowerValue n q = p.ref + 2 ^ p.a * t := by
    change 2 ^ (p.precision + n) * 3 ^ p.threes * q - p.origin = p.ref + 2 ^ p.a * (x - l)
    rw [hpow, Nat.mul_sub, ← hl]
    have hmul := Nat.mul_le_mul_left (2 ^ p.a) hlx
    rw [← hl] at hmul
    omega
  have h4 : (4 : ℕ) ∣ 2 ^ p.a := Nat.pow_dvd_pow 2 p.ha
  refine ⟨?_, t, hOdd, hu⟩
  rw [hu, Nat.add_mod, Nat.mod_eq_zero_of_dvd (h4.trans (dvd_mul_right _ _)), add_zero,
    Nat.mod_mod, Nat.mod_eq_of_lt href]

end TriplingAboveReferenceProfile

private theorem aboveGeneralLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a b : ℕ} (hr : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem aboveGeneralBudgetScale (p : TriplingAboveReferenceProfile) {d n q : ℕ}
    (hd : p.minDepth ≤ d) (hq : 0 < q) :
    triplingAboveReferenceBudget p.minDepth p.precision p.threes p.origin * (2 ^ n * q) ≤
      2 ^ d * p.lowerValue n q := by
  let x := (2 : ℕ) ^ n * q
  have hx : 0 < x := by dsimp only [x]; positivity
  change (2 ^ p.minDepth * (2 ^ p.precision * 3 ^ p.threes - p.origin)) * x ≤
    2 ^ d * (2 ^ (p.precision + n) * 3 ^ p.threes * q - p.origin)
  have he : 2 ^ (p.precision + n) * 3 ^ p.threes * q = (2 ^ p.precision * 3 ^ p.threes) * x := by
    dsimp only [x]
    rw [pow_add]
    ring
  rw [he, mul_assoc, Nat.sub_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd)
    (Nat.sub_le_sub_left (Nat.le_mul_of_pos_right p.origin hx) _)

private theorem aboveGeneralWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {i j n q budget b : ℕ} (hi : 10 ≤ i) (hj : 10 ≤ j) (hq : 0 < q)
    (hrate : 1458 * 2 ^ (max i j - 1) < budget)
    (hb : budget * (2 ^ n * q) ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ (i + n) * q - 1) ↔ P (3 ^ (j + n) * q - 1) := by
  have hcost (k : ℕ) (hk : k ≤ max i j) (hk' : 1 ≤ k) :
      1458 * 2 ^ (k + n - 1) * q < b := by
    have hpos : 0 < (2 : ℕ) ^ n * q := by positivity
    have hp' : 1458 * 2 ^ (k - 1) < budget :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))).trans_lt hrate
    have hl := (Nat.mul_lt_mul_of_pos_right hp' hpos).trans_le hb
    rw [show k + n - 1 = (k - 1) + n by omega, pow_add]
    rw [show 1458 * (2 ^ (k - 1) * 2 ^ n) * q = (1458 * 2 ^ (k - 1)) * (2 ^ n * q) by ring]
    exact hl
  rcases le_total i j with hh | hh
  · exact triplingNegativePhase_lightWindow hp hW (by omega) hq
      (Or.inr ⟨by omega, hcost j (le_max_right _ _) (by omega)⟩) hbelow
  · exact (triplingNegativePhase_lightWindow hp hW (by omega) hq
      (Or.inr ⟨by omega, hcost i (le_max_left _ _) (by omega)⟩) hbelow).symm

/-- Any verified pair of affordable signed arms closes the original
comparison, uniformly in the remaining positive cofactor. -/
theorem triplingAgreement_of_aboveReferenceProfile {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    (p : TriplingAboveReferenceProfile) {b d n q : ℕ}
    (hd : p.minDepth ≤ d) (hD : p.D = d + 2 ∨ p.D = d + 3) (hq : 0 < q)
    (hb : b = 2 ^ d * p.lowerValue n q) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  have hm : triplingAboveReferenceBudget p.minDepth p.precision p.threes p.origin * (2 ^ n * q) ≤ b := by
    rw [hb]
    exact aboveGeneralBudgetScale p hd hq
  have hleft : P b ↔ P (p.lowerValue n q) := by rw [hb]; exact aboveGeneralLabel hp (shortcutFork_halvings d _)
  have hright : P (9 * b - 1) ↔ P (p.upperValue n q) := by
    rw [hb]
    exact triplingUpperHalving_upperLabel hp (p.lower_pos hq) (p.ha.trans p.hag.le) hD (p.upper_shape hq)
  have hL : P (p.lowerValue n q) ↔ P (3 ^ (p.lowerPhase + n) * q - 1) :=
    triplingAboveSignedArm_return hp hW p.lower hq hm hbelow
  have hR : P (p.upperValue n q) ↔ P (3 ^ (p.upperPhase + n) * q - 1) :=
    triplingAboveSignedArm_return hp hW p.upper hq hm hbelow
  exact hleft.trans (hL.trans ((aboveGeneralWindow hp hW p.lowerRange p.upperRange hq p.window hm hbelow).trans
    (hR.symm.trans hright.symm)))

/-- Transfer the already-verified odd-reference rows without checking them again. -/
def TriplingAboveReferenceSignedRow.asProfile (p : TriplingAboveReferenceSignedRow) : TriplingAboveReferenceProfile where
  ref := 3
  D := p.D
  a := p.a
  g := p.g
  origin := p.origin
  companion := p.companion
  minDepth := p.minDepth
  precision := p.precision
  threes := 0
  lowerPhase := p.lowerPhase
  upperPhase := p.upperPhase
  refCases := Or.inr rfl
  originShape := ⟨1, by decide, by simpa only [mul_one] using p.originShape⟩
  reference := p.reference
  companionShape := p.companionShape
  companionOdd := p.companionOdd
  ha := p.ha
  hag := p.hag
  hg := p.hg
  lower := by
    unfold triplingAboveReferenceBudget
    rw [pow_zero, mul_one]
    exact p.lower
  upper := by
    unfold triplingAboveReferenceBudget
    rw [pow_zero, mul_one, zero_add]
    exact p.upper
  lowerRange := p.lowerRange
  upperRange := p.upperRange
  window := by
    unfold triplingAboveReferenceBudget
    rw [pow_zero, mul_one]
    exact p.window

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
set_option exponentiation.threshold 700 in
/-- The even upper phases and the ternary-deep depth-one odd phase. -/
def triplingAboveReferenceNewProfiles : List TriplingAboveReferenceProfile :=
[
  { ref := 1, D := 6, a := 3, g := 4, origin := 7, companion := 319,
    minDepth := 4, precision := 25, threes := 0, lowerPhase := 18, upperPhase := 14,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨91, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 5, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 21 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusSeventeen, 20, 10, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 17 7
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 8, a := 5, g := 7, origin := 31, companion := 1589,
    minDepth := 5, precision := 31, threes := 0, lowerPhase := 18, upperPhase := 20,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨205, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusSeventeen, 15, 9, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 21 7
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusFive, 24, 10, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 22 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 10, a := 3, g := 5, origin := 7, companion := 12917,
    minDepth := 7, precision := 63, threes := 0, lowerPhase := 56, upperPhase := 38,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨7381, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 5, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 59 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusOne, 58, 28, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 12, a := 4, g := 5, origin := 15, companion := 249113,
    minDepth := 9, precision := 76, threes := 0, lowerPhase := 71, upperPhase := 64,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨33215, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusOne, 7, 2, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    upper := ⟨.minusFive, 71, 35, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 67 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 14, a := 3, g := 4, origin := 7, companion := 2092549,
    minDepth := 11, precision := 108, threes := 0, lowerPhase := 101, upperPhase := 98,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨597871, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 5, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 104 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusSeventeen, 104, 55, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 104 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 16, a := 6, g := 8, origin := 63, companion := 10593529,
    minDepth := 13, precision := 108, threes := 0, lowerPhase := 97, upperPhase := 92,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨672605, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 13, 6, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 99 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusSeventeen, 100, 51, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 93 9
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 18, a := 3, g := 8, origin := 7, companion := 10593529,
    minDepth := 15, precision := 108, threes := 0, lowerPhase := 101, upperPhase := 98,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨48427561, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 5, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 104 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusSeventeen, 100, 51, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 104 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 20, a := 4, g := 7, origin := 15, companion := 408607547,
    minDepth := 17, precision := 91, threes := 0, lowerPhase := 86, upperPhase := 55,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨217924025, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusOne, 7, 2, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    upper := ⟨.minusOne, 84, 35, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 22, a := 3, g := 4, origin := 7, companion := 13729213579,
    minDepth := 19, precision := 147, threes := 0, lowerPhase := 140, upperPhase := 91,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨3922632451, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 5, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 143 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusOne, 143, 69, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 24, a := 5, g := 6, origin := 31, companion := 136801806733,
    minDepth := 21, precision := 237, threes := 0, lowerPhase := 224, upperPhase := 222,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨8825923015, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusSeventeen, 15, 9, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 227 7
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusSeventeen, 231, 125, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 225 7
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 26, a := 3, g := 5, origin := 7, companion := 556033149947,
    minDepth := 23, precision := 147, threes := 0, lowerPhase := 140, upperPhase := 91,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨317733228541, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 5, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 143 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusOne, 142, 65, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 28, a := 4, g := 5, origin := 15, companion := 10723496463263,
    minDepth := 25, precision := 255, threes := 0, lowerPhase := 250, upperPhase := 233,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨1429799528435, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusOne, 7, 2, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    upper := ⟨.minusFive, 250, 132, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 235 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 30, a := 3, g := 4, origin := 7, companion := 90077370291409,
    minDepth := 27, precision := 246, threes := 0, lowerPhase := 239, upperPhase := 226,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨25736391511831, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 5, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 242 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusFive, 242, 125, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 229 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 32, a := 7, g := 9, origin := 127, companion := 459635867156609,
    minDepth := 29, precision := 220, threes := 0, lowerPhase := 209, upperPhase := 202,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨14476720225405, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusOne, 18, 7, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    upper := ⟨.minusSeventeen, 211, 105, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 203 9
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 34, a := 3, g := 6, origin := 7, companion := 1824066748401031,
    minDepth := 31, precision := 231, threes := 0, lowerPhase := 224, upperPhase := 144,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨2084647712458321, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 5, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 227 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusOne, 225, 110, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 36, a := 4, g := 6, origin := 15, companion := 35178430147734169,
    minDepth := 33, precision := 263, threes := 0, lowerPhase := 258, upperPhase := 241,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨9380914706062445, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusOne, 7, 2, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    upper := ⟨.minusFive, 257, 129, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 244 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 38, a := 3, g := 4, origin := 7, companion := 590997626481934039,
    minDepth := 35, precision := 250, threes := 0, lowerPhase := 243, upperPhase := 156,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨168856464709124011, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 5, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 246 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusOne, 246, 118, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 40, a := 5, g := 10, origin := 31, companion := 368054325420668743,
    minDepth := 37, precision := 249, threes := 0, lowerPhase := 236, upperPhase := 154,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨379927045595529025, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusSeventeen, 15, 9, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 239 7
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusOne, 239, 114, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 1, D := 42, a := 3, g := 5, origin := 7, companion := 23935403872518328577,
    minDepth := 39, precision := 380, threes := 0, lowerPhase := 373, upperPhase := 238,
    refCases := Or.inl rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨13677373641439044901, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 5, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 376 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusOne, 375, 196, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { ref := 3, D := 3, a := 4, g := 5, origin := 13, companion := 11,
    minDepth := 1, precision := 10, threes := 7, lowerPhase := 12, upperPhase := 11,
    refCases := Or.inr rfl, originShape := ⟨1, by decide, by decide⟩,
    reference := ⟨5, by decide, by decide⟩, companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 14 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusOne, 5, 1, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide }
]

/-- The joint signed selector uses both representatives of an odd cofactor modulo four. -/
def triplingAboveReferenceGeneralProfiles : List TriplingAboveReferenceProfile :=
  triplingAboveReferenceSignedRows.map TriplingAboveReferenceSignedRow.asProfile ++ triplingAboveReferenceNewProfiles

def TriplingAboveReferenceGeneralCovered (b : ℕ) : Prop :=
  ∃ p ∈ triplingAboveReferenceGeneralProfiles, ∃ d n q,
    p.minDepth ≤ d ∧ (p.D = d + 2 ∨ p.D = d + 3) ∧ Odd q ∧ b = 2 ^ d * p.lowerValue n q

theorem triplingAgreement_of_aboveReferenceGeneralCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingAboveReferenceGeneralCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨p, _, d, n, q, hd, hD, hq, hb⟩ := h
  exact triplingAgreement_of_aboveReferenceProfile hp hW p hd hD hq.pos hb hbelow

#print axioms TriplingAboveReferenceProfile.upper_shape
#print axioms TriplingAboveReferenceProfile.upper_odd
#print axioms TriplingAboveReferenceProfile.lower_shape
#print axioms triplingAgreement_of_aboveReferenceProfile
#print axioms triplingAboveReferenceNewProfiles
#print axioms triplingAgreement_of_aboveReferenceGeneralCovered

end CollatzConjecture
