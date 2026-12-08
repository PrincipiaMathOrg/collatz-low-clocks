import Collatz.Ledger.TriplingG2G4OddRun

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option exponentiation.threshold 800

/-- The actual clock-five seed is determined by the exact upper depth four. -/
def triplingG2G4OddRunSeed (D : ℕ) : ℕ :=
  ((List.range 32).find? fun r => (3 ^ (D + 2) * r + 11) % 32 == 16).getD 0

private def clockFiveOdds (D : ℕ) : ℕ := shortcutOddCount 5 (triplingG2G4OddRunSeed D)

private def clockFiveOffset (D : ℕ) : ℕ :=
  32 * shortcutStep^[5] (triplingG2G4OddRunSeed D) - 3 ^ clockFiveOdds D * triplingG2G4OddRunSeed D

private def clockFiveTernary (D : ℕ) : ℕ := D + 2 - clockFiveOdds D

private def clockFiveAnchor (D : ℕ) : ℕ := (3 ^ clockFiveTernary D * clockFiveOffset D - 11) / 16

private def clockFiveDataValid (D : ℕ) : Prop :=
  triplingG2G4OddRunSeed D < 32 ∧
  (3 ^ (D + 2) * triplingG2G4OddRunSeed D + 11) % 32 = 16 ∧
  32 * shortcutStep^[5] (triplingG2G4OddRunSeed D) = 3 ^ clockFiveOdds D * triplingG2G4OddRunSeed D + clockFiveOffset D ∧
  clockFiveOdds D ≤ D + 2 ∧
  16 * clockFiveAnchor D + 11 = 3 ^ clockFiveTernary D * clockFiveOffset D ∧ clockFiveOffset D ≤ 211

private instance (D : ℕ) : Decidable (clockFiveDataValid D) := by
  unfold clockFiveDataValid
  infer_instance

set_option maxHeartbeats 3000000 in
private theorem clockFiveDataChecked : ∀ D : Fin 43, 2 ≤ D.val → clockFiveDataValid D.val := by decide

private def checkedClockFive (D : ℕ) (hlo : 2 ≤ D) (hhi : D ≤ 42) : TriplingG2G4ClockFiveProfile D :=
  let h := clockFiveDataChecked ⟨D, by omega⟩ hlo
  ⟨triplingG2G4OddRunSeed D, clockFiveOdds D, clockFiveOffset D, clockFiveAnchor D,
    h.1, h.2.1, h.2.2.1, shortcutSlope_eq_three_pow _ _, h.2.2.2.1, h.2.2.2.2.1⟩

/-- A signed landing and its binary shortening specify a whole short-halving band. -/
structure TriplingG2G4OddRunRow where
  depth : ℕ
  lowerHalvings : ℕ
  basin : TriplingSignedBasin
  clock : ℕ
  odds : ℕ
  binaryLoss : ℕ
  ternaryPower : ℕ

namespace TriplingG2G4OddRunRow

def seed (r : TriplingG2G4OddRunRow) : ℕ := triplingG2G4OddRunSeed r.depth

def reference (r : TriplingG2G4OddRunRow) : ℕ :=
  clockFiveAnchor r.depth + 2 ^ (r.lowerHalvings + 1) * 3 ^ clockFiveTernary r.depth

private def mixedValid (r : TriplingG2G4OddRunRow) (s : TriplingSignedBasin) (m : TriplingOddRunMixer s) : Prop :=
  4 ≤ r.ternaryPower ∧ 3 ^ r.ternaryPower ≤ 729 * 2 ^ r.binaryLoss ∧
  r.ternaryPower + 2 + m.upperOdds ≤ r.binaryLoss + m.upperClock ∧
  3 ≤ clockFiveTernary r.depth + r.odds ∧
  s.odds * r.clock + s.clock * (r.ternaryPower + m.lowerOdds) =
    s.odds * (r.lowerHalvings + 1 + r.binaryLoss + m.lowerClock) +
      s.clock * (clockFiveTernary r.depth + r.odds)

def Valid (r : TriplingG2G4OddRunRow) : Prop :=
  2 ≤ r.depth ∧ r.depth ≤ 42 ∧ TriplingSignedClock r.reference r.basin.offset r.clock r.odds ∧
  match r.basin with
  | .minusOne => r.lowerHalvings + 1 + (clockFiveTernary r.depth + r.odds) ≤ r.clock
  | .minusFive => r.mixedValid .minusFive triplingOddRunMixerFive
  | .minusSeventeen => r.mixedValid .minusSeventeen triplingOddRunMixerSeventeen

instance (r : TriplingG2G4OddRunRow) : Decidable r.Valid := by
  unfold Valid
  cases r.basin <;> simp only [mixedValid] <;> infer_instance

def phaseLoss (r : TriplingG2G4OddRunRow) : ℕ :=
  match r.basin with
  | .minusOne => r.clock - (r.lowerHalvings + 1 + (clockFiveTernary r.depth + r.odds))
  | .minusFive => r.binaryLoss + 11 - (r.ternaryPower + 4)
  | .minusSeventeen => r.binaryLoss + 17 - (r.ternaryPower + 7)

def mixerMinimum (r : TriplingG2G4OddRunRow) : ℕ :=
  match r.basin with
  | .minusOne => 0
  | .minusFive => r.binaryLoss + 11
  | .minusSeventeen => r.binaryLoss + 17

def minimumOddLength (r : TriplingG2G4OddRunRow) (d : ℕ) : ℕ :=
  max (d + r.lowerHalvings + 8)
    (max (r.clock - (r.lowerHalvings + 1)) (max (10 + r.phaseLoss) r.mixerMinimum))

def SlopeFits (r : TriplingG2G4OddRunRow) (d : ℕ) : Prop :=
  3 ^ clockFiveOdds r.depth * 729 + 1 ≤ 2 ^ (d + r.lowerHalvings + 5)

instance (r : TriplingG2G4OddRunRow) (d : ℕ) : Decidable (r.SlopeFits d) := by
  unfold SlopeFits
  infer_instance

def depths (r : TriplingG2G4OddRunRow) : List ℕ :=
  (List.range 40).filter fun d => decide ((r.depth = d + 2 ∨ r.depth = d + 3) ∧ r.SlopeFits d)

end TriplingG2G4OddRunRow

private theorem wideOddRunPrice {D d u S j t : ℕ} (p : TriplingG2G4ClockFiveProfile D)
    (hC : p.offset ≤ 211) (hseed : u % 32 = p.seed)
    (hy : shortcutStep^[5] u = 2 ^ S * (2 ^ j * t - 1)) (ht : 0 < t)
    (hslope : 3 ^ p.odds * 729 + 1 ≤ 2 ^ (d + S + 5)) (hj : d + S + 8 ≤ j) :
    729 * (2 ^ j * t) < 2 ^ d * u := by
  refine triplingG2G4OddRun_numericalBudget p hseed hy ht hslope ?_
  have hsmall : (2 : ℕ) ^ (S + 5) + p.offset < 2 ^ (S + 8) := by
    rw [pow_add (2 : ℕ) S 5, pow_add (2 : ℕ) S 8]
    have hpos : 0 < (2 : ℕ) ^ S := by positivity
    norm_num
    omega
  calc
    _ < 2 ^ d * 2 ^ (S + 8) := Nat.mul_lt_mul_of_pos_left hsmall (by positivity)
    _ = 2 ^ (d + S + 8) := by rw [show d + S + 8 = d + (S + 8) by omega, pow_add (2 : ℕ) d (S + 8)]
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    _ ≤ _ := Nat.le_mul_of_pos_right _ ht

private theorem wideOddRunWindow {b j t loss : ℕ}
    (hj : 10 + loss ≤ j) (hprice : 729 * (2 ^ j * t) < b) :
    TriplingOddRunWindowBudget b j (j - loss) t := by
  right
  have hle : j - loss ≤ j := Nat.sub_le _ _
  rw [min_eq_right hle, max_eq_left hle]
  refine ⟨by omega, ?_⟩
  have hpow : (2 : ℕ) ^ j = 2 ^ (j - 1) * 2 := by
    have h1 : 1 ≤ j := by omega
    conv => lhs; rw [← Nat.sub_add_cancel h1, pow_succ]
  rw [hpow] at hprice
  convert hprice using 1; ring

private theorem wideOddRunMixerPrice {b j p t loss : ℕ} (hj : loss ≤ j)
    (hslope : 3 ^ p ≤ 729 * 2 ^ loss) (hprice : 729 * (2 ^ j * t) < b) :
    2 ^ (j - loss) * 3 ^ p * t < b := by
  apply lt_of_le_of_lt _ hprice
  calc
    _ ≤ 2 ^ (j - loss) * (729 * 2 ^ loss) * t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hslope)
    _ = 729 * ((2 ^ (j - loss) * 2 ^ loss) * t) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hj]

private theorem wideOddRunIndex {s : TriplingSignedBasin} (m : TriplingOddRunMixer s)
    {S j q r ℓ L p : ℕ} (hl : ℓ ≤ S + j + 1) (hm : L + m.lowerClock ≤ j)
    (hmatch : s.odds * ℓ + s.clock * (p + m.lowerOdds) =
      s.odds * (S + 1 + L + m.lowerClock) + s.clock * (q + r)) :
    s.index (S + j + 1 - ℓ) (q + r) = s.index (j - L - m.lowerClock) (p + m.lowerOdds) := by
  have hlEq : S + j + 1 - ℓ + ℓ = S + j + 1 := Nat.sub_add_cancel hl
  have hmEq : j - L - m.lowerClock + (L + m.lowerClock) = j := by omega
  have hlK := congrArg (fun n => s.odds * n) hlEq
  have hmK := congrArg (fun n => s.odds * n) hmEq
  simp only [TriplingSignedBasin.index, Nat.mul_add, Nat.sub_sub] at hmatch hlK hmK ⊢
  omega

private theorem wideOddRunMixedRow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    (r : TriplingG2G4OddRunRow) {s : TriplingSignedBasin} (m : TriplingOddRunMixer s)
    {d u j t : ℕ} (hlo : 2 ≤ r.depth) (hhi : r.depth ≤ 42)
    (hc : TriplingSignedClock r.reference s.offset r.clock r.odds) (hm : r.mixedValid s m)
    (h5 : 5 ≤ m.upperClock) (hl : m.lowerClock ≤ m.upperClock)
    (hmin : r.mixerMinimum = r.binaryLoss + m.upperClock)
    (hphaseLoss : r.phaseLoss = r.binaryLoss + m.upperClock - (r.ternaryPower + 2 + m.upperOdds))
    (hphase : r.depth = d + 2 ∨ r.depth = d + 3) (hu : 0 < u) (hseed : u % 32 = r.seed)
    (hy : shortcutStep^[5] u = 2 ^ r.lowerHalvings * (2 ^ j * t - 1)) (ht : 0 < t)
    (hj : r.minimumOddLength d ≤ j) (hprice : 729 * (2 ^ j * t) < 2 ^ d * u)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hp4, hcoef, hloss, htern, hmatch⟩ := hm
  have hrest := (le_max_right _ _).trans hj
  have hprec₀ := (le_max_left _ _).trans hrest
  have hprec : r.clock ≤ r.lowerHalvings + j + 1 := by omega
  have hmixer := (le_max_right _ _).trans ((le_max_right _ _).trans hrest)
  rw [hmin] at hmixer
  have hphaseJ := (le_max_left _ _).trans ((le_max_right _ _).trans hrest)
  have hw := wideOddRunWindow (loss := r.phaseLoss) hphaseJ hprice
  have hmix := wideOddRunMixerPrice (p := r.ternaryPower) (loss := r.binaryLoss) (by omega) hcoef hprice
  have hindex := wideOddRunIndex m hprec (by omega) hmatch
  have hphaseMatch : j - r.binaryLoss - m.upperClock + (r.ternaryPower + 2 + m.upperOdds) = j - r.phaseLoss := by
    rw [hphaseLoss]
    omega
  exact triplingAgreement_of_g2G4MixedOddRun hp hW (checkedClockFive r.depth hlo hhi) m hphase hu hseed hy ht
    hc hprec htern (by omega) hp4 (by omega) (by omega) hindex hmix (by rwa [hphaseMatch]) hbelow

/-- A row with positive slope slack proves all odd-run lengths above its derived clock. -/
theorem triplingAgreement_of_g2G4OddRunRow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    (r : TriplingG2G4OddRunRow) (hvalid : r.Valid) {d u j t : ℕ}
    (hphase : r.depth = d + 2 ∨ r.depth = d + 3) (hu : 0 < u) (hseed : u % 32 = r.seed)
    (hy : shortcutStep^[5] u = 2 ^ r.lowerHalvings * (2 ^ j * t - 1)) (ht : 0 < t)
    (hfit : r.SlopeFits d) (hj : r.minimumOddLength d ≤ j)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hlo, hhi, hc, hcheck⟩ := hvalid
  let p := checkedClockFive r.depth hlo hhi
  obtain ⟨_, _, _, _, _, hC⟩ := clockFiveDataChecked ⟨r.depth, by omega⟩ hlo
  have hprice := wideOddRunPrice (d := d) p hC hseed hy ht hfit ((le_max_left _ _).trans hj)
  cases hs : r.basin with
  | minusOne =>
    have hneg : r.lowerHalvings + 1 + (clockFiveTernary r.depth + r.odds) ≤ r.clock := by simpa only [hs] using hcheck
    have hrest := (le_max_right _ _).trans hj
    have hprec₀ := (le_max_left _ _).trans hrest
    have hprec : r.clock ≤ r.lowerHalvings + j + 1 := by omega
    have hphaseJ := (le_max_left _ _).trans ((le_max_right _ _).trans hrest)
    have hwin := wideOddRunWindow (loss := r.phaseLoss) hphaseJ hprice
    have hLose : r.phaseLoss = r.clock - (r.lowerHalvings + 1 + (clockFiveTernary r.depth + r.odds)) := by
      simp only [TriplingG2G4OddRunRow.phaseLoss, hs]
    have hphaseMatch : r.lowerHalvings + j + 1 - r.clock + (p.ternaryExponent + r.odds) = j - r.phaseLoss := by
      change r.lowerHalvings + j + 1 - r.clock + (clockFiveTernary r.depth + r.odds) = _
      rw [hLose]
      omega
    exact triplingAgreement_of_g2G4MinusOneOddRun hp hW p hphase hu hseed hy ht
      (by
        change TriplingSignedClock r.reference 1 r.clock r.odds
        simpa only [hs, TriplingSignedBasin.offset] using hc)
      hprec (by rwa [hphaseMatch]) hbelow
  | minusFive =>
    exact wideOddRunMixedRow hp hW r triplingOddRunMixerFive hlo hhi (by simpa only [hs] using hc)
      (by simpa only [hs] using hcheck) (by decide) (by decide)
      (by simp only [TriplingG2G4OddRunRow.mixerMinimum, hs]; rfl)
      (by simp only [TriplingG2G4OddRunRow.phaseLoss, hs]; rfl)
      hphase hu hseed hy ht hj hprice hbelow
  | minusSeventeen =>
    exact wideOddRunMixedRow hp hW r triplingOddRunMixerSeventeen hlo hhi (by simpa only [hs] using hc)
      (by simpa only [hs] using hcheck) (by decide) (by decide)
      (by simp only [TriplingG2G4OddRunRow.mixerMinimum, hs]; rfl)
      (by simp only [TriplingG2G4OddRunRow.phaseLoss, hs]; rfl)
      hphase hu hseed hy ht hj hprice hbelow

/-- Signed clocks and mixer choices for lower halving count zero. -/
def triplingG2G4OddRunRowsZero : List TriplingG2G4OddRunRow := [
  ⟨10, 0, .minusSeventeen, 92, 49, 9, 9⟩,
  ⟨12, 0, .minusSeventeen, 132, 73, 5, 6⟩,
  ⟨13, 0, .minusSeventeen, 65, 31, 4, 5⟩,
  ⟨14, 0, .minusOne, 130, 67, 0, 0⟩,
  ⟨15, 0, .minusOne, 130, 67, 0, 0⟩,
  ⟨16, 0, .minusSeventeen, 125, 65, 9, 8⟩,
  ⟨17, 0, .minusSeventeen, 125, 65, 9, 7⟩,
  ⟨18, 0, .minusSeventeen, 73, 29, 1, 4⟩,
  ⟨19, 0, .minusFive, 135, 68, 10, 4⟩,
  ⟨20, 0, .minusOne, 190, 99, 0, 0⟩,
  ⟨21, 0, .minusFive, 127, 61, 11, 5⟩,
  ⟨22, 0, .minusSeventeen, 240, 131, 3, 4⟩,
  ⟨23, 0, .minusSeventeen, 240, 131, 3, 4⟩,
  ⟨24, 0, .minusSeventeen, 125, 57, 9, 8⟩,
  ⟨25, 0, .minusSeventeen, 125, 57, 9, 7⟩,
  ⟨26, 0, .minusSeventeen, 325, 180, 11, 9⟩,
  ⟨27, 0, .minusSeventeen, 249, 133, 12, 9⟩,
  ⟨28, 0, .minusSeventeen, 151, 69, 2, 4⟩,
  ⟨29, 0, .minusSeventeen, 214, 109, 10, 8⟩,
  ⟨30, 0, .minusFive, 229, 115, 14, 4⟩,
  ⟨31, 0, .minusFive, 229, 115, 14, 4⟩,
  ⟨32, 0, .minusSeventeen, 293, 155, 12, 9⟩,
  ⟨33, 0, .minusSeventeen, 293, 155, 12, 8⟩,
  ⟨34, 0, .minusOne, 291, 148, 0, 0⟩,
  ⟨35, 0, .minusSeventeen, 165, 72, 5, 5⟩,
  ⟨36, 0, .minusSeventeen, 281, 143, 11, 9⟩,
  ⟨37, 0, .minusSeventeen, 214, 101, 10, 8⟩,
  ⟨38, 0, .minusSeventeen, 286, 144, 5, 5⟩,
  ⟨39, 0, .minusSeventeen, 286, 144, 5, 5⟩,
  ⟨40, 0, .minusSeventeen, 293, 147, 12, 9⟩,
  ⟨41, 0, .minusSeventeen, 293, 147, 12, 8⟩,
  ⟨42, 0, .minusFive, 295, 144, 17, 4⟩]

/-- Signed clocks and mixer choices for lower halving count one. -/
def triplingG2G4OddRunRowsOne : List TriplingG2G4OddRunRow := [
  ⟨10, 1, .minusFive, 36, 12, 3, 4⟩,
  ⟨12, 1, .minusOne, 129, 68, 0, 0⟩,
  ⟨13, 1, .minusSeventeen, 132, 73, 4, 5⟩,
  ⟨14, 1, .minusSeventeen, 87, 42, 3, 5⟩,
  ⟨15, 1, .minusSeventeen, 87, 42, 3, 5⟩,
  ⟨16, 1, .minusFive, 94, 44, 7, 4⟩,
  ⟨17, 1, .minusFive, 62, 24, 8, 5⟩,
  ⟨18, 1, .minusOne, 105, 46, 0, 0⟩,
  ⟨19, 1, .minusSeventeen, 205, 113, 11, 9⟩,
  ⟨20, 1, .minusFive, 144, 71, 9, 4⟩,
  ⟨21, 1, .minusOne, 190, 99, 0, 0⟩,
  ⟨22, 1, .minusSeventeen, 171, 87, 10, 9⟩,
  ⟨23, 1, .minusSeventeen, 171, 87, 10, 9⟩,
  ⟨24, 1, .minusFive, 189, 96, 12, 4⟩,
  ⟨25, 1, .minusSeventeen, 168, 84, 7, 6⟩,
  ⟨26, 1, .minusOne, 227, 115, 0, 0⟩,
  ⟨27, 1, .minusSeventeen, 205, 105, 11, 9⟩,
  ⟨28, 1, .minusOne, 148, 64, 0, 0⟩,
  ⟨29, 1, .minusSeventeen, 151, 69, 12, 10⟩,
  ⟨30, 1, .minusFive, 187, 88, 13, 5⟩,
  ⟨31, 1, .minusFive, 187, 88, 13, 5⟩,
  ⟨32, 1, .minusFive, 162, 71, 12, 5⟩,
  ⟨33, 1, .minusSeventeen, 271, 141, 11, 8⟩,
  ⟨34, 1, .minusFive, 223, 106, 13, 4⟩,
  ⟨35, 1, .minusOne, 282, 143, 0, 0⟩,
  ⟨36, 1, .minusFive, 247, 120, 16, 5⟩,
  ⟨37, 1, .minusSeventeen, 281, 143, 10, 8⟩,
  ⟨38, 1, .minusFive, 366, 193, 21, 4⟩,
  ⟨39, 1, .minusFive, 366, 193, 21, 4⟩,
  ⟨40, 1, .minusFive, 273, 133, 18, 5⟩,
  ⟨41, 1, .minusFive, 241, 113, 16, 4⟩,
  ⟨42, 1, .minusFive, 223, 98, 13, 4⟩]

def triplingG2G4OddRunRows : List TriplingG2G4OddRunRow := triplingG2G4OddRunRowsZero ++ triplingG2G4OddRunRowsOne

set_option maxHeartbeats 12000000 in
private theorem oddRunRowsZeroChecked : triplingG2G4OddRunRowsZero.all (fun r => decide r.Valid) = true := by decide

set_option maxHeartbeats 12000000 in
private theorem oddRunRowsOneChecked : triplingG2G4OddRunRowsOne.all (fun r => decide r.Valid) = true := by decide

theorem triplingG2G4OddRunRow_valid {r : TriplingG2G4OddRunRow} (hr : r ∈ triplingG2G4OddRunRows) : r.Valid := by
  rcases List.mem_append.mp hr with h0 | h1
  · exact of_decide_eq_true (List.all_eq_true.mp oddRunRowsZeroChecked r h0)
  · exact of_decide_eq_true (List.all_eq_true.mp oddRunRowsOneChecked r h1)

theorem triplingG2G4OddRunRows_depthCount :
    (triplingG2G4OddRunRowsZero.map fun r => r.depths.length).sum = 62 ∧
    (triplingG2G4OddRunRowsOne.map fun r => r.depths.length).sum = 63 := by decide

/-- The two lowest lower-halving orders contain 125 certified odd-run bands. -/
def TriplingG2G4OddRunBandsCovered (b : ℕ) : Prop :=
  ∃ r ∈ triplingG2G4OddRunRows, ∃ d u j t : ℕ, b = 2 ^ d * u ∧ d ∈ r.depths ∧
    u % 32 = r.seed ∧ Odd t ∧ shortcutStep^[5] u = 2 ^ r.lowerHalvings * (2 ^ j * t - 1) ∧
    r.minimumOddLength d ≤ j

theorem triplingAgreement_of_g2G4OddRunBandsCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb : 0 < b) (hc : TriplingG2G4OddRunBandsCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨r, hr, d, u, j, t, rfl, hd, hseed, ht, hy, hj⟩ := hc
  have hu : 0 < u := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hb
    omega
  have ⟨_, hp'⟩ := List.mem_filter.mp hd
  obtain ⟨hphase, hfit⟩ := of_decide_eq_true hp'
  exact triplingAgreement_of_g2G4OddRunRow hp hW r (triplingG2G4OddRunRow_valid hr)
    hphase hu hseed hy ht.pos hfit hj hbelow

#print axioms triplingAgreement_of_g2G4OddRunRow
#print axioms triplingG2G4OddRunRow_valid
#print axioms triplingG2G4OddRunRows_depthCount
#print axioms triplingAgreement_of_g2G4OddRunBandsCovered

end CollatzConjecture
