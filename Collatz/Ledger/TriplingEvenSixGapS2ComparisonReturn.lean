import Collatz.Ledger.TriplingEvenSixGapS2Reset

namespace CollatzConjecture

open Function

set_option maxHeartbeats 2400000

inductive TriplingUpperArm where
  | gapTwo (z : ℕ)
  | comparison (c : ℕ)

def TriplingUpperArm.value : TriplingUpperArm → ℕ
  | .gapTwo z => 9 * z + 2
  | .comparison c => 9 * c - 1

def triplingOddComparisonReturn (c : ℕ) : ℕ × TriplingUpperArm :=
  if c % 4 = 3 then (2, .gapTwo ((3 * c - 1) / 4))
  else if c % 8 = 5 then (3, .comparison ((3 * c + 1) / 8))
  else if c % 16 = 1 then (4, .gapTwo (3 * (c - 1) / 16))
  else if c % 32 = 9 then (5, .comparison ((3 * c + 5) / 32))
  else if c % 64 = 25 then (6, .gapTwo ((3 * c - 11) / 64))
  else (6, .comparison ((c + 7) / 64))

private theorem comparisonReturn_affine {c a n k : ℕ} (hc : c = a + 2 ^ n * k) (ha : 0 < a) :
    shortcutStep^[n] (9 * c - 1) =
      shortcutStep^[n] (9 * a - 1) + shortcutSlope n (9 * a - 1) * (9 * k) := by
  have hmul : 9 * (2 ^ n * k) = 2 ^ n * (9 * k) := by ring
  rw [show 9 * c - 1 = 9 * a - 1 + 2 ^ n * (9 * k) by rw [hc, Nat.mul_add, hmul]; omega,
    shortcutIterate_add_pow]

/-- The closing word after the full initial odd run returns to one of the two
upper-arm shapes. The six rows exhaust the odd cofactor. -/
theorem triplingOddComparisonReturn_replay {c : ℕ} (hc : Odd c) :
    shortcutStep^[(triplingOddComparisonReturn c).1] (9 * c - 1) =
      (triplingOddComparisonReturn c).2.value := by
  have hparity := Nat.odd_iff.mp hc
  by_cases h4 : c % 4 = 3
  · simp only [triplingOddComparisonReturn, if_pos h4, TriplingUpperArm.value]
    rw [comparisonReturn_affine (a := 3) (k := c / 4) (by omega) (by decide),
      show shortcutStep^[2] (9 * 3 - 1) = 20 by decide,
      show shortcutSlope 2 (9 * 3 - 1) = 3 by decide]
    omega
  by_cases h8 : c % 8 = 5
  · simp only [triplingOddComparisonReturn, if_neg h4, if_pos h8, TriplingUpperArm.value]
    rw [comparisonReturn_affine (a := 5) (k := c / 8) (by omega) (by decide),
      show shortcutStep^[3] (9 * 5 - 1) = 17 by decide,
      show shortcutSlope 3 (9 * 5 - 1) = 3 by decide]
    omega
  by_cases h16 : c % 16 = 1
  · simp only [triplingOddComparisonReturn, if_neg h4, if_neg h8, if_pos h16, TriplingUpperArm.value]
    rw [comparisonReturn_affine (a := 1) (k := c / 16) (by omega) (by decide),
      show shortcutStep^[4] (9 * 1 - 1) = 2 by decide,
      show shortcutSlope 4 (9 * 1 - 1) = 3 by decide]
    omega
  by_cases h32 : c % 32 = 9
  · simp only [triplingOddComparisonReturn, if_neg h4, if_neg h8, if_neg h16, if_pos h32,
      TriplingUpperArm.value]
    rw [comparisonReturn_affine (a := 9) (k := c / 32) (by omega) (by decide),
      show shortcutStep^[5] (9 * 9 - 1) = 8 by decide,
      show shortcutSlope 5 (9 * 9 - 1) = 3 by decide]
    omega
  by_cases h64 : c % 64 = 25
  · simp only [triplingOddComparisonReturn, if_neg h4, if_neg h8, if_neg h16, if_neg h32,
      if_pos h64, TriplingUpperArm.value]
    rw [comparisonReturn_affine (a := 25) (k := c / 64) (by omega) (by decide),
      show shortcutStep^[6] (9 * 25 - 1) = 11 by decide,
      show shortcutSlope 6 (9 * 25 - 1) = 3 by decide]
    omega
  · have hrem : c % 64 = 57 := by omega
    simp only [triplingOddComparisonReturn, if_neg h4, if_neg h8, if_neg h16, if_neg h32,
      if_neg h64, TriplingUpperArm.value]
    rw [comparisonReturn_affine (a := 57) (k := c / 64) (by omega) (by decide),
      show shortcutStep^[6] (9 * 57 - 1) = 8 by decide,
      show shortcutSlope 6 (9 * 57 - 1) = 1 by decide]
    omega

/-- The comparison arm has an arbitrary initial odd run. The return clock
and arm after that run are exact at every binary width. -/
theorem triplingComparisonReturn_replay {c u h : ℕ} (hc : c = 2 ^ h * u) (hu : Odd u) :
    let terminal := triplingOddComparisonReturn (3 ^ h * u)
    shortcutStep^[terminal.1 + h] (9 * c - 1) = terminal.2.value := by
  have hstep := adaptive_odd_shift h (9 * u) (Nat.mul_pos (by decide) hu.pos)
  rw [show 2 ^ h * (9 * u) = 9 * c by rw [hc]; ring,
    show 3 ^ h * (9 * u) = 9 * (3 ^ h * u) by ring] at hstep
  dsimp only
  rw [iterate_add_apply, hstep]
  exact triplingOddComparisonReturn_replay (((by decide : Odd (3 : ℕ)).pow).mul hu)

def triplingComparisonExpansion (c : ℕ) : ℕ := (81 * c + 8) / 64

/-- This comparison return is expanding, with a signed affine coordinate
that prescribes any finite number of consecutive laps. -/
theorem triplingComparisonExpansion_step {c : ℕ} (hc : c % 64 = 56) :
    shortcutStep^[6] (9 * c - 1) = 9 * triplingComparisonExpansion c - 1 ∧
      c < triplingComparisonExpansion c ∧
      64 * (17 * triplingComparisonExpansion c + 8) = 81 * (17 * c + 8) := by
  let k := c / 64
  have hc' : c = 56 + 64 * k := by dsimp only [k]; omega
  have hq : triplingComparisonExpansion c = 71 + 81 * k := by
    unfold triplingComparisonExpansion
    omega
  refine ⟨?_, by omega, by omega⟩
  rw [comparisonReturn_affine (a := 56) (k := k) (by omega) (by decide),
    show shortcutStep^[6] (9 * 56 - 1) = 638 by decide,
    show shortcutSlope 6 (9 * 56 - 1) = 81 by decide, hq]
  omega

private theorem comparisonExpansion_residue {c : ℕ} (h : 64 ∣ 17 * c + 8) : c % 64 = 56 := by
  have hm := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h 49)
  rw [show 49 * (17 * c + 8) = c + 392 + 64 * (13 * c) by ring] at hm
  omega

private theorem comparisonExpansion_prefix {c i : ℕ} (hc : c % 64 = 56) (hi : i < 6) :
    27 * (9 * c - 1) ≤ 32 * shortcutStep^[i] (9 * c - 1) := by
  let k := c / 64
  have hform : 9 * c - 1 = 503 + 2 ^ i * (2 ^ (6 - i) * (9 * k)) := by
    have he : 9 * c - 1 = 503 + 2 ^ 6 * (9 * k) := by dsimp only [k]; omega
    have hp : (2 : ℕ) ^ i * (2 ^ (6 - i) * (9 * k)) = 2 ^ 6 * (9 * k) := by
      rw [← mul_assoc, ← pow_add, show i + (6 - i) = 6 by omega]
    rw [he, hp]
  rw [hform, shortcutIterate_add_pow]
  have hbase : 27 * 503 ≤ 32 * shortcutStep^[i] 503 := by interval_cases i <;> decide
  have hslope : 27 * (2 : ℕ) ^ i ≤ 32 * shortcutSlope i 503 := by interval_cases i <;> decide
  simpa only [Nat.mul_add, Nat.mul_assoc] using
    Nat.add_le_add hbase (Nat.mul_le_mul_right (2 ^ (6 - i) * (9 * k)) hslope)

/-- A powered divisibility condition guarantees every intermediate expanding
comparison return and a lower bound for every visitor along the prefix. -/
theorem triplingComparisonExpansion_iterates {c n : ℕ} (hdiv : 64 ^ n ∣ 17 * c + 8) :
    let q := triplingComparisonExpansion^[n] c
    shortcutStep^[6 * n] (9 * c - 1) = 9 * q - 1 ∧
      64 ^ n * (17 * q + 8) = 81 ^ n * (17 * c + 8) ∧
      ∀ i ≤ 6 * n, 27 * (9 * c - 1) ≤ 32 * shortcutStep^[i] (9 * c - 1) := by
  induction n generalizing c with
  | zero =>
    simp only [mul_zero, iterate_zero, id_eq, pow_zero, one_mul, true_and]
    intro i hi
    have hz : i = 0 := by omega
    simp only [hz, iterate_zero, id_eq]
    omega
  | succ n ih =>
    obtain ⟨a, ha⟩ := hdiv
    have hroot : 17 * c + 8 = 64 * (64 ^ n * a) := by rw [ha, pow_succ]; ring
    have hres := comparisonExpansion_residue (show 64 ∣ 17 * c + 8 from ⟨_, hroot⟩)
    obtain ⟨hstep, hlt, hmetric⟩ := triplingComparisonExpansion_step hres
    let q := triplingComparisonExpansion c
    have hdiv' : 64 ^ n ∣ 17 * q + 8 := by
      refine ⟨81 * a, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64)
      rw [show 64 * (17 * q + 8) = 81 * (17 * c + 8) from hmetric, hroot]
      ring
    obtain ⟨hr, hpow, hprefix⟩ := ih hdiv'
    dsimp only
    rw [iterate_succ_apply (f := triplingComparisonExpansion)]
    refine ⟨?_, ?_, ?_⟩
    · rw [show 6 * (n + 1) = 6 * n + 6 by ring, iterate_add_apply, hstep]
      exact hr
    · calc
        _ = 64 * (64 ^ n * (17 * triplingComparisonExpansion^[n] q + 8)) := by rw [pow_succ]; ring
        _ = 64 * (81 ^ n * (17 * q + 8)) := by rw [hpow]
        _ = 81 ^ n * (64 * (17 * q + 8)) := by ring
        _ = _ := by rw [show 64 * (17 * q + 8) = _ from hmetric, pow_succ]; ring
    · intro i hi
      by_cases hs : i < 6
      · exact comparisonExpansion_prefix hres hs
      · rw [show i = (i - 6) + 6 by omega, iterate_add_apply, hstep]
        exact (show 27 * (9 * c - 1) ≤ 27 * (9 * q - 1) by dsimp only [q]; omega).trans
          (hprefix (i - 6) (by omega))

/-- The width-one quarter entry is an ordinary forward step sequence. -/
theorem triplingGapTwoUpper_quarterReturn {z : ℕ} (hz : z % 8 = 2) :
    shortcutStep^[3] (9 * z + 2) = 9 * ((3 * z + 2) / 8) - 1 := by
  let k := z / 8
  have hs : 9 * z + 2 = 20 + 2 ^ 3 * (9 * k) := by dsimp only [k]; omega
  rw [hs, shortcutIterate_add_pow, show shortcutStep^[3] 20 = 8 by decide,
    show shortcutSlope 3 20 = 3 by decide]
  dsimp only [k]
  omega

private theorem comparisonExpansion_doubleResidue {c : ℕ} (hdiv : 64 ^ 2 ∣ 17 * c + 8) :
    c % 4096 = 2168 := by
  have hm := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdiv 241)
  change (241 * (17 * c + 8)) % 4096 = 0 at hm
  rw [show 241 * (17 * c + 8) = c + 1928 + 4096 * c by ring] at hm
  omega

/-- The usual lower arm reaches this affine visitor on every two-lap
expansion cylinder. Its interval price is strictly below the helper base. -/
theorem triplingComparisonExpansion_lowerReplay {c : ℕ} (hdiv : 64 ^ 2 ∣ 17 * c + 8) :
    let y := 43 + 81 * (c / 4096)
    0 < y ∧ shortcutStep^[12] c = y ∧ 38 * y < c := by
  have hres := comparisonExpansion_doubleResidue hdiv
  refine ⟨by positivity, ?_, by omega⟩
  rw [show c = 2168 + 2 ^ 12 * (c / 4096) by omega, shortcutIterate_add_pow,
    show shortcutStep^[12] 2168 = 43 by decide, show shortcutSlope 12 2168 = 81 by decide]
  omega

private theorem comparisonExpansion_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a b : ℕ} (hr : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Buying the comparison against the original induction sends the lower
arm into the interval even when the upper arm has an expanding prefix. -/
theorem triplingAgreement_of_comparisonExpansion {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (hdiv : 64 ^ 2 ∣ 17 * c + 8) (hc9 : c % 9 = 1) (hprice : W c < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * c - 1) ↔ P 1 := by
  obtain ⟨hy, hr, hraw⟩ := triplingComparisonExpansion_lowerReplay hdiv
  have hc : 0 < c := by omega
  have hbuy := hbelow c hc hc9 hprice
  have hcb := (extendedTriplingWeight_ge c).trans (hW.1 c)
  exact hbuy.symm.trans ((comparisonExpansion_label hp hr).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hy (hraw.trans_le (hcb.trans hprice.le))))

def TriplingEvenSixGapS2ComparisonExpansionCoveredWith (W : ℕ → ℕ) (b t : ℕ) : Prop :=
  ∃ r j w l a : ℕ, t = 4 * r + 2 ∧ 729 * r + 364 = 2 ^ (6 + 3 * j + 2) * w ∧
    Odd w ∧ 3 ^ (4 + 2 * j) * w = 1 + 2 ^ l * a ∧ 1 ≤ l ∧ Odd a ∧
    let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
    let c := (3 * z + 2) / 8
    z % 8 = 2 ∧ 64 ^ 2 ∣ 17 * c + 8 ∧ W c < W b

private theorem comparisonQuarterBase_admissible {z : ℕ} (hz : z % 8 = 2) (hz3 : z % 3 = 2) :
    ((3 * z + 2) / 8) % 9 = 1 := by
  let k := z / 8
  have hz' : z = 8 * k + 2 := by dsimp only [k]; omega
  have hk : k % 3 = 0 := by rw [hz'] at hz3; omega
  rw [show (3 * z + 2) / 8 = 3 * k + 1 by omega]
  omega

theorem triplingAgreement_of_evenSixGapS2ComparisonExpansionCoveredWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (h : TriplingEvenSixGapS2ComparisonExpansionCoveredWith W b t)
    (hbudget : 32 * t - 1 ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (243 * t - 7) ↔ P (243 * t - 1) := by
  obtain ⟨r, j, w, l, a, rfl, hv, hw, hx, hl, ha, hz, hdiv, hprice⟩ := h
  let z := triplingEvenSixGapS2ResetBase (3 ^ l * a)
  let c := (3 * z + 2) / 8
  change z % 8 = 2 at hz
  obtain ⟨hlow, hupp, hz3, _, hbase⟩ := triplingEvenSixGapS2_outer hp hv hw hx hl ha
  have hc9 : c % 9 = 1 := comparisonQuarterBase_admissible hz hz3
  have hright := hupp.trans ((comparisonExpansion_label hp (triplingGapTwoUpper_quarterReturn hz)).trans
    (triplingAgreement_of_comparisonExpansion hp hW hdiv hc9 hprice hbelow))
  have hWb := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hsize : 38 * w < 44 * (8 ^ j * w) :=
    (Nat.mul_lt_mul_of_pos_right (by decide : 38 < 44) hw.pos).trans_le
      (Nat.mul_le_mul_left 44 (Nat.le_mul_of_pos_left _ (by positivity)))
  have hleft := hlow.trans (TriplingInitialInterval38.initial_interval hp hW hbelow hw.pos
    (hsize.trans_le (hbase.trans (hbudget.trans hWb))))
  exact (triplingEvenSixGapNegative_coordinates hp r).mpr (hleft.trans hright.symm)

private theorem comparisonExpansion_firstCore {w a z : ℕ} (hx : 81 * w = 1 + 2 * a)
    (he : z = (3 * a - 1) / 4) (hphase : (3 * a) % 4 = 1) (hz : z % 8 = 2) :
    64 * ((3 * z + 2) / 8) = 729 * w + 1 := by omega

private theorem comparisonExpansion_firstTernary {w c : ℕ} (hc : 64 * c = 729 * w + 1) :
    c % 81 = 19 := by
  have he : (19 * (64 * c)) % 81 = (19 * (729 * w + 1)) % 81 := by rw [hc]
  omega

private theorem comparisonExpansion_firstPrice {r w c : ℕ} (hv : 729 * r + 364 = 256 * w)
    (hc : 64 * c = 729 * w + 1) (hw : 0 < w) : c < 32 * (4 * r + 2) - 1 := by omega

private theorem comparisonExpansion_avoids {c m M r R : ℕ}
    (h : c % m = r) (hm : m ∣ M) (hne : R % m ≠ r) : c % M ≠ R := by
  intro he
  have hmod := congrArg (fun n : ℕ => n % m) he
  change (c % M) % m = R % m at hmod
  rw [Nat.mod_mod_of_dvd _ hm, h] at hmod
  exact hne hmod.symm

private theorem comparisonExpansion_light {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (hres4096 : c % 4096 = 2168) (hres81 : c % 81 = 19) : W c ≤ c := by
  have hmodT₁ : c % 4782969 ≠ 1 := comparisonExpansion_avoids hres81 (by decide) (by decide)
  have hmodT₂ : c % 4782969 ≠ 4782952 := comparisonExpansion_avoids hres81 (by decide) (by decide)
  have hmodB₁ : c % 1099511627776 ≠ 1099511627759 :=
    comparisonExpansion_avoids hres4096 (by decide) (by decide)
  have hmodB₂ : c % 1099511627776 ≠ 1099511627768 :=
    comparisonExpansion_avoids hres4096 (by decide) (by decide)
  have hmodB₃ : c % 1099511627776 ≠ 1099511627775 :=
    comparisonExpansion_avoids hres4096 (by decide) (by decide)
  have hmodB₄ : c % 1099511627776 ≠ 0 := comparisonExpansion_avoids hres4096 (by decide) (by decide)
  have hmod13 : c % 8192 ≠ 2031 := comparisonExpansion_avoids hres4096 (by decide) (by decide)
  have hreserve : c % 262144 ≠ 194543 := comparisonExpansion_avoids hres4096 (by decide) (by decide)
  have hmod4 : c % 4 ≠ 1 := by omega
  have hmod16 : c % 16 ≠ 1 := by omega
  exact hW.2.2 c (by simp [extendedTriplingWeight, hmod13, hmod16,
    hmodT₁, hmodT₂, hmodB₁, hmodB₂, hmodB₃, hmodB₄]) (Or.inl hmod4) hreserve

/-- For the phase-one reset at the first primary and secondary widths, the
required comparison is light and strictly below the raw six-gap budget. -/
theorem triplingEvenSixGapS2ComparisonExpansionCoveredWith_of_first {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) {b r w a : ℕ}
    (hv : 729 * r + 364 = 256 * w) (hw : Odd w) (hx : 81 * w = 1 + 2 * a) (ha : Odd a)
    (hphase : (3 * a) % 4 = 1) (hbudget : 32 * (4 * r + 2) - 1 ≤ b)
    (hz : triplingEvenSixGapS2ResetBase (3 * a) % 8 = 2)
    (hdiv : 64 ^ 2 ∣ 17 * ((3 * triplingEvenSixGapS2ResetBase (3 * a) + 2) / 8) + 8) :
    TriplingEvenSixGapS2ComparisonExpansionCoveredWith W b (4 * r + 2) := by
  let z := triplingEvenSixGapS2ResetBase (3 * a)
  let c := (3 * z + 2) / 8
  refine ⟨r, 0, w, 1, a, rfl, hv, hw, hx, by decide, ha, hz, hdiv, ?_⟩
  change W c < W b
  have he : z = (3 * a - 1) / 4 := by simp [z, triplingEvenSixGapS2ResetBase, hphase]
  have hcore : 64 * c = 729 * w + 1 := comparisonExpansion_firstCore hx he hphase hz
  have hlight : W c ≤ c := comparisonExpansion_light hW (comparisonExpansion_doubleResidue hdiv)
    (comparisonExpansion_firstTernary hcore)
  have hlt := comparisonExpansion_firstPrice hv hcore hw.pos
  exact hlight.trans_lt (hlt.trans_le (hbudget.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))

#print axioms triplingOddComparisonReturn_replay
#print axioms triplingComparisonReturn_replay
#print axioms triplingComparisonExpansion_step
#print axioms triplingComparisonExpansion_iterates
#print axioms triplingGapTwoUpper_quarterReturn
#print axioms triplingComparisonExpansion_lowerReplay
#print axioms triplingAgreement_of_comparisonExpansion
#print axioms triplingAgreement_of_evenSixGapS2ComparisonExpansionCoveredWith
#print axioms triplingEvenSixGapS2ComparisonExpansionCoveredWith_of_first

end CollatzConjecture
