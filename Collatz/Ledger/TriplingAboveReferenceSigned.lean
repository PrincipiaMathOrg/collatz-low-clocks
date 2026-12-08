import Collatz.Ledger.TriplingG2G4OddRun

namespace CollatzConjecture

open Function

/-- A projected signed arm already lies at minus one, or reaches that phase
through a protected mixed-cycle comparison. The prices are at unit cofactor. -/
inductive TriplingAboveSignedFinish (s : TriplingSignedBasin) (h p phase budget : ℕ) : Prop where
  | direct (hs : s = .minusOne) (hphase : phase = h + p)
  | mixed (m : TriplingOddRunMixer s) (H Q : ℕ)
      (hbin : 5 ≤ H) (hter : 4 ≤ Q) (hrun : 3 ≤ p)
      (hl : m.lowerClock ≤ H) (hr : m.upperClock ≤ H)
      (hidx : s.index h p = s.index (H - m.lowerClock) (Q + m.lowerOdds))
      (hphase : phase = H - m.upperClock + (Q + 2 + m.upperOdds))
      (hprice : 2 ^ H * 3 ^ Q < budget)

structure TriplingAboveSignedArm (origin start extra phase budget : ℕ) where
  basin : TriplingSignedBasin
  clock : ℕ
  odds : ℕ
  replay : TriplingSignedClock origin basin.offset clock odds
  clockFits : clock ≤ start
  positive : origin < 2 ^ start
  finish : TriplingAboveSignedFinish basin (start - clock) (extra + odds) phase budget

private theorem aboveSigned_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Padding the binary precision adds the same amount to the normalized
minus-one phase, and scales each comparison budget by the same factor. -/
theorem triplingAboveSignedArm_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {origin start extra phase budget b n q : ℕ} (arm : TriplingAboveSignedArm origin start extra phase budget)
    (hq : 0 < q) (hbudget : budget * (2 ^ n * q) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((TriplingSignedLift.mk origin (start + n) extra).value q) ↔ P (3 ^ (phase + n) * q - 1) := by
  let h := start - arm.clock
  let p := extra + arm.odds
  let landed : TriplingSignedLift := ⟨arm.basin.offset, h + n, p⟩
  have hpos : origin < (TriplingSignedLift.mk origin (start + n) extra).stride := by
    change origin < 2 ^ (start + n) * 3 ^ extra
    exact arm.positive.trans_le
      ((Nat.pow_le_pow_right (by decide) (by omega : start ≤ start + n)).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))
  have hbin : start + n = arm.clock + (h + n) := by
    dsimp only [h]
    have hh := arm.clockFits
    omega
  have hreplay : TriplingSignedLanding ⟨origin, start + n, extra⟩ landed arm.clock arm.odds :=
    ⟨hpos, hbin, rfl, arm.replay⟩
  refine (aboveSigned_label hp (triplingSignedLanding_replay hreplay hq)).trans ?_
  have hf : TriplingAboveSignedFinish arm.basin h p phase budget := arm.finish
  cases hf with
  | direct hs hphase =>
      have hcase : landed.offset = 1 := by simp only [landed, hs, TriplingSignedBasin.offset]
      have hstep := adaptive_odd_shift (h + n) (3 ^ p * q) (by positivity)
      have he : 3 ^ (h + n) * (3 ^ p * q) = 3 ^ (phase + n) * q := calc
        _ = 3 ^ ((h + n) + p) * q := by rw [pow_add (3 : ℕ) (h + n) p, mul_assoc]
        _ = _ := congrArg (fun j : ℕ => 3 ^ j * q) (by omega)
      rw [he] at hstep
      have hland : landed.value q = 2 ^ (h + n) * (3 ^ p * q) - 1 := by
        unfold TriplingSignedLift.value
        rw [hcase]
        simp only [landed, TriplingSignedLift.stride, mul_assoc]
      rw [hland]
      exact aboveSigned_label hp hstep
  | mixed m H Q hH hQ hp3 hl hr hi hphase hprice =>
      have hprice' : 2 ^ (H + n) * 3 ^ Q * q < b := by
        have ha : 0 < (2 : ℕ) ^ n * q := by positivity
        have hlt := (Nat.mul_lt_mul_of_pos_right hprice ha).trans_le hbudget
        rw [show (2 : ℕ) ^ (H + n) * 3 ^ Q * q = (2 ^ H * 3 ^ Q) * (2 ^ n * q) by
          rw [pow_add]; ring]
        exact hlt
      have hmixL : H + n - m.lowerClock = H - m.lowerClock + n := by omega
      have hmixR : H + n - m.upperClock = H - m.upperClock + n := by omega
      have hi' : arm.basin.index (h + n) p =
          arm.basin.index (H + n - m.lowerClock) (Q + m.lowerOdds) := calc
        _ = arm.basin.index h p + arm.basin.odds * n := by unfold TriplingSignedBasin.index; ring
        _ = arm.basin.index (H - m.lowerClock) (Q + m.lowerOdds) + arm.basin.odds * n := by rw [hi]
        _ = _ := by rw [hmixL]; unfold TriplingSignedBasin.index; ring
      have hphase' : H + n - m.upperClock + (Q + 2 + m.upperOdds) = phase + n := by
        omega
      have hmix := triplingOddRunMixer_link hp hW m (by omega : 5 ≤ H + n) hQ hq
        (by omega) (by omega) hprice' hbelow
      rw [hphase'] at hmix
      exact (triplingSignedBasin_label hp arm.basin hq hp3 (by omega) hi').trans hmix

private def aboveSignedBudget (d depth origin : ℕ) : ℕ :=
  2 ^ d * (2 ^ depth - origin)

/-- A signed reference and two affordable arm profiles for the branch
where the upper run exceeds the reference run. -/
structure TriplingAboveReferenceSignedRow where
  D : ℕ
  a : ℕ
  g : ℕ
  origin : ℕ
  companion : ℕ
  minDepth : ℕ
  precision : ℕ
  lowerPhase : ℕ
  upperPhase : ℕ
  originShape : origin + 3 = 2 ^ a
  reference : ∃ z, Odd z ∧ 3 ^ D * 3 = 1 + 2 ^ a * z
  companionShape : 3 ^ D * origin + 1 = 2 ^ g * companion
  companionOdd : Odd companion
  ha : 2 ≤ a
  hag : a < g
  hg : g < precision
  lower : TriplingAboveSignedArm origin precision 0 lowerPhase (aboveSignedBudget minDepth precision origin)
  upper : TriplingAboveSignedArm companion (precision - g) D upperPhase (aboveSignedBudget minDepth precision origin)
  lowerRange : 10 ≤ lowerPhase
  upperRange : 10 ≤ upperPhase
  window : 1458 * 2 ^ (max lowerPhase upperPhase - 1) < aboveSignedBudget minDepth precision origin

private theorem aboveSigned_budgetScale {d dmin depth origin n q : ℕ} (hdd : dmin ≤ d) (hq : 0 < q) :
    aboveSignedBudget dmin depth origin * (2 ^ n * q) ≤ 2 ^ d * (2 ^ (depth + n) * q - origin) := by
  let x := (2 : ℕ) ^ n * q
  have hx : 0 < x := by dsimp only [x]; positivity
  have he : 2 ^ (depth + n) * q = 2 ^ depth * x := by rw [pow_add, mul_assoc]
  rw [he]
  change (2 ^ dmin * (2 ^ depth - origin)) * x ≤ 2 ^ d * (2 ^ depth * x - origin)
  rw [mul_assoc, Nat.sub_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hdd)
    (Nat.sub_le_sub_left (Nat.le_mul_of_pos_right origin hx) _)

private theorem aboveSigned_cancelCompanion {A B C x y k : ℕ}
    (hscale : A * x = k * y) (hconstant : A * B + 1 = k * C) (hC : C ≤ y) :
    A * (x - B) = 1 + k * (y - C) := by
  rw [Nat.mul_sub, hscale, Nat.mul_sub]
  have hle := Nat.mul_le_mul_left k hC
  omega

private theorem aboveSigned_window {P : ℕ → Prop} {W : ℕ → ℕ}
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

theorem triplingAgreement_of_aboveReferenceSignedRow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    (row : TriplingAboveReferenceSignedRow) {b d n q : ℕ}
    (hd : row.minDepth ≤ d) (hD : row.D = d + 2 ∨ row.D = d + 3) (hq : 0 < q)
    (hb : b = 2 ^ d * (2 ^ (row.precision + n) * q - row.origin))
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let u := 2 ^ (row.precision + n) * q - row.origin
  let v := 2 ^ (row.precision - row.g + n) * 3 ^ row.D * q - row.companion
  change b = 2 ^ d * u at hb
  have hu : 0 < u := by
    dsimp only [u]
    apply Nat.sub_pos_of_lt
    exact row.lower.positive.trans_le
      ((Nat.pow_le_pow_right (by decide) (by omega : row.precision ≤ row.precision + n)).trans
        (Nat.le_mul_of_pos_right _ hq))
  have hfactor : 3 ^ row.D * u = 1 + 2 ^ row.g * v := by
    have hs : row.g + (row.precision - row.g + n) = row.precision + n := by
      have hh := row.hg
      omega
    have hscale : 3 ^ row.D * (2 ^ (row.precision + n) * q) =
        2 ^ row.g * (2 ^ (row.precision - row.g + n) * 3 ^ row.D * q) := by
      rw [show 2 ^ (row.precision + n) = 2 ^ row.g * 2 ^ (row.precision - row.g + n) by
        rw [← pow_add, hs]]
      ring
    have hc : row.companion ≤ 2 ^ (row.precision - row.g + n) * 3 ^ row.D * q := by
      exact row.upper.positive.le.trans
        ((Nat.pow_le_pow_right (by decide) (by omega :
          row.precision - row.g ≤ row.precision - row.g + n)).trans
          ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hq)))
    exact aboveSigned_cancelCompanion hscale row.companionShape hc
  have hm : aboveSignedBudget row.minDepth row.precision row.origin * (2 ^ n * q) ≤ b := by
    rw [hb]
    exact aboveSigned_budgetScale hd hq
  have hleft : P b ↔ P u := by rw [hb]; exact aboveSigned_label hp (shortcutFork_halvings d u)
  have hright : P (9 * b - 1) ↔ P v := by
    rw [hb]
    exact triplingUpperHalving_upperLabel hp hu (row.ha.trans row.hag.le) hD hfactor
  have hL : P u ↔ P (3 ^ (row.lowerPhase + n) * q - 1) := by
    simpa only [u, TriplingSignedLift.value, TriplingSignedLift.stride, pow_zero, mul_one] using
      triplingAboveSignedArm_return hp hW row.lower hq hm hbelow
  have hR : P v ↔ P (3 ^ (row.upperPhase + n) * q - 1) :=
    triplingAboveSignedArm_return hp hW row.upper hq hm hbelow
  exact hleft.trans (hL.trans ((aboveSigned_window hp hW row.lowerRange row.upperRange hq row.window hm hbelow).trans
    (hR.symm.trans hright.symm)))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
set_option exponentiation.threshold 600 in
/-- Certified alternate signed profiles for the shallow odd-reference bands. -/
def triplingAboveReferenceSignedRows : List TriplingAboveReferenceSignedRow :=
[
  { D := 5, a := 3, g := 6, origin := 5, companion := 19,
    minDepth := 3, precision := 17, lowerPhase := 10, upperPhase := 10,
    originShape := by decide, reference := ⟨91, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 4, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 12 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusFive, 5, 2, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 13 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 7, a := 5, g := 6, origin := 29, companion := 991,
    minDepth := 4, precision := 34, lowerPhase := 28, upperPhase := 22,
    originShape := by decide, reference := ⟨205, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusOne, 8, 2, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    upper := ⟨.minusSeventeen, 28, 14, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 27 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 9, a := 3, g := 4, origin := 5, companion := 6151,
    minDepth := 6, precision := 53, lowerPhase := 46, upperPhase := 32,
    originShape := by decide, reference := ⟨7381, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 4, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 48 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusOne, 49, 23, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 11, a := 4, g := 6, origin := 13, companion := 35983,
    minDepth := 8, precision := 36, lowerPhase := 28, upperPhase := 24,
    originShape := by decide, reference := ⟨33215, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 31 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusSeventeen, 30, 12, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 27 7
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 13, a := 3, g := 5, origin := 5, companion := 249113,
    minDepth := 10, precision := 76, lowerPhase := 69, upperPhase := 65,
    originShape := by decide, reference := ⟨597871, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 4, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 71 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusFive, 71, 35, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 67 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 15, a := 6, g := 7, origin := 61, companion := 6838151,
    minDepth := 12, precision := 101, lowerPhase := 87, upperPhase := 60,
    originShape := by decide, reference := ⟨672605, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusSeventeen, 16, 9, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 90 7
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusOne, 94, 45, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 17, a := 3, g := 4, origin := 5, companion := 40356301,
    minDepth := 14, precision := 91, lowerPhase := 84, upperPhase := 56,
    originShape := by decide, reference := ⟨48427561, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 4, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 86 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusOne, 87, 39, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 19, a := 4, g := 5, origin := 13, companion := 472168721,
    minDepth := 16, precision := 136, lowerPhase := 128, upperPhase := 121,
    originShape := by decide, reference := ⟨217924025, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 131 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusFive, 131, 66, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 124 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 21, a := 3, g := 7, origin := 5, companion := 408607547,
    minDepth := 18, precision := 91, lowerPhase := 84, upperPhase := 56,
    originShape := by decide, reference := ⟨3922632451, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 4, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 86 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusOne, 84, 35, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 23, a := 5, g := 7, origin := 29, companion := 21329313953,
    minDepth := 20, precision := 92, lowerPhase := 86, upperPhase := 55,
    originShape := by decide, reference := ⟨8825923015, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusOne, 8, 2, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    upper := ⟨.minusOne, 85, 32, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 25, a := 3, g := 4, origin := 5, companion := 264777690451,
    minDepth := 22, precision := 152, lowerPhase := 145, upperPhase := 137,
    originShape := by decide, reference := ⟨317733228541, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 4, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 147 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusFive, 148, 71, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 139 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 27, a := 4, g := 7, origin := 13, companion := 774474744569,
    minDepth := 24, precision := 185, lowerPhase := 177, upperPhase := 170,
    originShape := by decide, reference := ⟨1429799528435, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 180 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusSeventeen, 178, 90, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 170 10
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 29, a := 3, g := 5, origin := 5, companion := 10723496463263,
    minDepth := 26, precision := 255, lowerPhase := 248, upperPhase := 235,
    originShape := by decide, reference := ⟨25736391511831, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 4, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 250 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusFive, 250, 132, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 238 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 31, a := 7, g := 8, origin := 125, companion := 301598338029271,
    minDepth := 28, precision := 174, lowerPhase := 162, upperPhase := 157,
    originShape := by decide, reference := ⟨14476720225405, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 14, 6, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 164 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusSeventeen, 166, 77, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 159 8
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 33, a := 3, g := 4, origin := 5, companion := 1737206427048601,
    minDepth := 30, precision := 228, lowerPhase := 221, upperPhase := 214,
    originShape := by decide, reference := ⟨2084647712458321, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 4, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 223 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusSeventeen, 224, 112, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 214 10
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 35, a := 4, g := 5, origin := 13, companion := 20325315196468631,
    minDepth := 32, precision := 269, lowerPhase := 261, upperPhase := 255,
    originShape := by decide, reference := ⟨9380914706062445, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 3, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 264 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusSeventeen, 264, 135, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 258 7
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 37, a := 3, g := 6, origin := 5, companion := 35178430147734169,
    minDepth := 34, precision := 263, lowerPhase := 256, upperPhase := 242,
    originShape := by decide, reference := ⟨168856464709124011, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 4, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 258 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusFive, 257, 129, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 244 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 39, a := 5, g := 6, origin := 29, companion := 1836314053711723621,
    minDepth := 36, precision := 221, lowerPhase := 215, upperPhase := 208,
    originShape := by decide, reference := ⟨379927045595529025, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusOne, 8, 2, by decide, by decide, by decide,
      (.direct rfl (by decide))⟩,
    upper := ⟨.minusSeventeen, 215, 100, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 214 4
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide },
  { D := 41, a := 3, g := 4, origin := 5, companion := 11397811367865870751,
    minDepth := 38, precision := 228, lowerPhase := 221, upperPhase := 214,
    originShape := by decide, reference := ⟨13677373641439044901, by decide, by decide⟩,
    companionShape := by decide, companionOdd := by decide,
    ha := by decide, hag := by decide, hg := by decide,
    lower := ⟨.minusFive, 6, 4, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerFive 223 5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    upper := ⟨.minusSeventeen, 224, 104, by decide, by decide, by decide,
      (.mixed triplingOddRunMixerSeventeen 214 10
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))⟩,
    lowerRange := by decide, upperRange := by decide, window := by decide }
]

/-- The extra precision is measured about the signed reference three minus
the binary depth of the positive reference. -/
def TriplingAboveReferenceSignedCovered (b : ℕ) : Prop :=
  ∃ row ∈ triplingAboveReferenceSignedRows, ∃ d n q, row.minDepth ≤ d ∧
    (row.D = d + 2 ∨ row.D = d + 3) ∧ Odd q ∧
    b = 2 ^ d * (2 ^ (row.precision + n) * q - row.origin)

theorem triplingAgreement_of_aboveReferenceSignedCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingAboveReferenceSignedCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨row, _, d, n, q, hd, hD, hq, hb⟩ := h
  exact triplingAgreement_of_aboveReferenceSignedRow hp hW row hd hD hq.pos hb hbelow

#print axioms triplingAboveSignedArm_return
#print axioms triplingAgreement_of_aboveReferenceSignedRow
#print axioms triplingAboveReferenceSignedRows
#print axioms triplingAgreement_of_aboveReferenceSignedCovered

end CollatzConjecture
