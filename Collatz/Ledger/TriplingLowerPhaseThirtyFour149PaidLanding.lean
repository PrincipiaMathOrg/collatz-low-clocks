import Collatz.Ledger.TriplingLowerPhaseThirtyFour149ShortSecondaryFree

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

private theorem paidLanding_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem paidLanding_price {W : ℕ → ℕ} {b j p u m z : ℕ}
    (hj : j = 2 ^ p * u) (hpos : 0 < j) (hz : (z - 1) / 2 - 1 ≤ p / 2 + m)
    (hprice : 33554432 * (3 ^ m * j) < W b) :
    1048576 * triplingPositiveSmallPhaseBase u (z - 1) < W b := by
  have hbinary : (3 : ℕ) ^ (p / 2) ≤ 2 ^ p := calc
    _ ≤ 4 ^ (p / 2) := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (2 * (p / 2)) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hscale : 3 ^ ((z - 1) / 2 - 1) * u ≤ 3 ^ m * j := calc
    _ ≤ 3 ^ (p / 2 + m) * u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hz)
    _ = 3 ^ m * (3 ^ (p / 2) * u) := by rw [pow_add]; ring
    _ ≤ _ := by rw [hj]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbinary)
  have hfactor : (if (z - 1) % 2 = 0 then 12 else 24) ≤ (24 : ℕ) := by split_ifs <;> decide
  have hbase : triplingPositiveSmallPhaseBase u (z - 1) ≤ 1 + 24 * (3 ^ m * j) :=
    Nat.add_le_add_left (Nat.mul_le_mul hfactor hscale) _
  have hs : 0 < 3 ^ m * j := by positivity
  exact (Nat.mul_le_mul_left _ hbase).trans_lt ((show
    1048576 * (1 + 24 * (3 ^ m * j)) ≤ 33554432 * (3 ^ m * j) by omega).trans_lt hprice)

private def paidLandingPhase (r p m : ℕ) : ℕ :=
  if r = 2 ∧ p = 0 then 2 * m - 3 else (if r = 2 then p - 1 else p) + 2 * m - 2

private theorem paidLanding_phaseLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {r p m u : ℕ} (hr : r = 1 ∨ r = 2) (hm : 5 ≤ m) (hu : Odd u) :
    P (r + 3 ^ m * (2 ^ p * u)) ↔
      P (triplingMixedPhaseLabel u (paidLandingPhase r p m / 2) (paidLandingPhase r p m % 2)) := by
  by_cases hshifted : r = 2 ∧ p = 0
  · obtain ⟨rfl, rfl⟩ := hshifted
    rw [show paidLandingPhase 2 0 m = 2 * m - 3 by simp [paidLandingPhase],
      show (2 * m - 3) / 2 = m - 2 by omega, show (2 * m - 3) % 2 = 1 by omega]
    simp only [pow_zero, one_mul, triplingMixedPhaseLabel, one_ne_zero, ite_false,
      show m - 2 + 2 = m by omega]
  · let n := if r = 2 then p - 1 else p
    rw [show paidLandingPhase r p m = n + 2 * m - 2 by simp only [paidLandingPhase, hshifted, ite_false, n]]
    have hf : P (r + 3 ^ m * (2 ^ p * u)) ↔ P (1 + 2 ^ n * (3 ^ m * u)) := by
      rcases hr with rfl | rfl
      · have hnp : n = p := by simp [n]
        rw [hnp, show 3 ^ m * (2 ^ p * u) = 2 ^ p * (3 ^ m * u) by ring]
      · have hnp : n + 1 = p := by dsimp [n]; omega
        have he : 2 + 3 ^ m * (2 ^ p * u) = 2 ^ 1 * (1 + 2 ^ n * (3 ^ m * u)) := by
          rw [← hnp, pow_succ]
          ring
        rw [he]
        exact paidLanding_label hp (shortcutFork_halvings _ _)
    have hm' := triplingRationalBridgePhase hp (n := n) (E := m)
      (i := (n + 2 * m - 2) / 2) hu (by omega)
    rw [show n % 2 = (n + 2 * m - 2) % 2 by omega] at hm'
    exact hf.trans hm'

private theorem paidLanding_phaseBounds {r p m : ℕ} (hm : 5 ≤ m) :
    4 ≤ paidLandingPhase r p m ∧ (paidLandingPhase r p m - 1) / 2 - 1 ≤ p / 2 + m := by
  unfold paidLandingPhase
  split_ifs <;> omega

/-- Unequal replay clocks leave two different powers of two in the tails.
Both cycle endpoints still use the same odd cofactor in the paid window. -/
theorem triplingPositive_dyadicCycleEndpoints_of_price {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b j A B r s f g : ℕ} (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2)
    (hA : 5 ≤ A) (hB : 5 ≤ B)
    (hprice : 33554432 * max (3 ^ A * (2 ^ f * j)) (3 ^ B * (2 ^ g * j)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (r + 3 ^ A * (2 ^ f * j)) ↔ P (s + 3 ^ B * (2 ^ g * j)) := by
  by_cases hj : j = 0
  · have hcycle : P 1 ↔ P 2 := by simpa only [show shortcutStep 1 = 2 by decide] using hp 1
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · simp [hj]
    · simpa only [hj, mul_zero, add_zero] using hcycle
    · simpa only [hj, mul_zero, add_zero] using hcycle.symm
    · simp [hj]
  have hjpos := Nat.pos_of_ne_zero hj
  obtain ⟨p, u, hpart, hu⟩ := adaptive_exists_odd_part j hjpos
  let a := paidLandingPhase r (p + f) A
  let z := paidLandingPhase s (p + g) B
  have hfp : 2 ^ f * j = 2 ^ (p + f) * u := by rw [hpart, pow_add]; ring
  have hgp : 2 ^ g * j = 2 ^ (p + g) * u := by rw [hpart, pow_add]; ring
  obtain ⟨ha, hab⟩ := paidLanding_phaseBounds (r := r) (p := p + f) hA
  obtain ⟨hz, hzb⟩ := paidLanding_phaseBounds (r := s) (p := p + g) hB
  have hstart := paidLanding_phaseLabel hp (p := p + f) hr hA hu
  have hend := paidLanding_phaseLabel hp (p := p + g) hs hB hu
  rw [← hfp] at hstart
  rw [← hgp] at hend
  have hmid : P (triplingMixedPhaseLabel u (a / 2) (a % 2)) ↔ P (triplingMixedPhaseLabel u (z / 2) (z % 2)) := by
    rcases lt_trichotomy a z with h | h | h
    · have hb := (Nat.mul_le_mul_left 33554432 (le_max_right (3 ^ A * (2 ^ f * j)) _)).trans_lt hprice
      have hc := paidLanding_price hgp (by positivity) hzb hb
      exact triplingPositive_smallPhaseCapWindow hp hW.2.1 hu ha h hc hbelow
    · rw [h]
    · have hb := (Nat.mul_le_mul_left 33554432 (le_max_left _ (3 ^ B * (2 ^ g * j)))).trans_lt hprice
      have hc := paidLanding_price hfp (by positivity) hab hb
      exact (triplingPositive_smallPhaseCapWindow hp hW.2.1 hu hz h hc hbelow).symm
  exact hstart.trans (hmid.trans hend.symm)

/-- If two lifted paths enter the positive cycle with different slopes, a
paid phase window compares them whenever the larger scaled tail fits. -/
theorem triplingPositive_scaledCycleEndpoints_of_price {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b j A B r : ℕ} (hr : r = 1 ∨ r = 2) (hA : 5 ≤ A) (hB : 5 ≤ B)
    (hprice : 33554432 * (3 ^ max A B * j) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (r + 3 ^ A * j) ↔ P (r + 3 ^ B * j) := by
  have hmax : max (3 ^ A * j) (3 ^ B * j) = 3 ^ max A B * j := by
    rcases le_total A B with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))]
  have hh := triplingPositive_dyadicCycleEndpoints_of_price hp hW (j := j) (f := 0) (g := 0) hr hr hA hB
    (by simpa only [pow_zero, one_mul, hmax] using hprice) hbelow
  simpa only [pow_zero, one_mul] using hh

def TriplingShortSecondaryPaidReference (b E x k : ℕ) : Prop :=
  let a := x % 2 ^ k
  let A := shortcutOddCount k a
  let B := shortcutOddCount k (3 ^ E * a + 2) + E
  ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ shortcutStep^[k] a = r ∧ shortcutStep^[k] (3 ^ E * a + 2) = r ∧
    5 ≤ A ∧ 5 ≤ B ∧ 33554432 * (3 ^ max A B * (x / 2 ^ k)) < b

theorem triplingShortSecondary_agreement_of_paidReference {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b E x k : ℕ} (h : TriplingShortSecondaryPaidReference b E x k)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (3 ^ E * x + 2) := by
  let a := x % 2 ^ k
  let j := x / 2 ^ k
  let A := shortcutOddCount k a
  let B := shortcutOddCount k (3 ^ E * a + 2) + E
  obtain ⟨r, hr, hL, hR, hA, hB, hprice⟩ := h
  change shortcutStep^[k] a = r at hL
  change shortcutStep^[k] (3 ^ E * a + 2) = r at hR
  have hx : x = a + 2 ^ k * j := (Nat.mod_add_div _ _).symm
  have hl : shortcutStep^[k] x = r + 3 ^ A * j := by
    rw [hx, shortcutIterate_add_pow, hL, shortcutSlope_eq_three_pow]
  have hy : 3 ^ E * x + 2 = (3 ^ E * a + 2) + 2 ^ k * (3 ^ E * j) := by rw [hx]; ring
  have hh : shortcutStep^[k] (3 ^ E * x + 2) = r + 3 ^ B * j := by
    rw [hy, shortcutIterate_add_pow, hR, shortcutSlope_eq_three_pow]
    dsimp [B]
    rw [pow_add, mul_assoc]
  have hm := triplingPositive_scaledCycleEndpoints_of_price hp hW hr hA hB
    (hprice.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))) hbelow
  exact (paidLanding_label hp hl).trans (hm.trans (paidLanding_label hp hh).symm)

def TriplingShortSecondaryPaidReferenceAtClocks (b E x kL kR : ℕ) : Prop :=
  let k := max kL kR
  let a := x % 2 ^ k
  let j := x / 2 ^ k
  let A := shortcutOddCount kL a
  let B := shortcutOddCount kR (3 ^ E * a + 2) + E
  ∃ r s : ℕ, (r = 1 ∨ r = 2) ∧ (s = 1 ∨ s = 2) ∧
    shortcutStep^[kL] a = r ∧ shortcutStep^[kR] (3 ^ E * a + 2) = s ∧ 5 ≤ A ∧ 5 ≤ B ∧
    33554432 * max (3 ^ A * (2 ^ (k - kL) * j)) (3 ^ B * (2 ^ (k - kR) * j)) < b

theorem triplingShortSecondary_agreement_of_paidReferenceAtClocks {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b E x kL kR : ℕ} (h : TriplingShortSecondaryPaidReferenceAtClocks b E x kL kR)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (3 ^ E * x + 2) := by
  let k := max kL kR
  let a := x % 2 ^ k
  let j := x / 2 ^ k
  let A := shortcutOddCount kL a
  let B := shortcutOddCount kR (3 ^ E * a + 2) + E
  obtain ⟨r, s, hr, hs, hL, hR, hA, hB, hprice⟩ := h
  change shortcutStep^[kL] a = r at hL
  change shortcutStep^[kR] (3 ^ E * a + 2) = s at hR
  have hx : x = a + 2 ^ k * j := (Nat.mod_add_div _ _).symm
  have hk (l : ℕ) (hl : l ≤ k) : (2 : ℕ) ^ k = 2 ^ l * 2 ^ (k - l) := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  have hxL : x = a + 2 ^ kL * (2 ^ (k - kL) * j) := by
    rw [hx, hk kL (le_max_left _ _), mul_assoc]
  have hy : 3 ^ E * x + 2 = (3 ^ E * a + 2) + 2 ^ kR * (2 ^ (k - kR) * (3 ^ E * j)) := by
    rw [hx, hk kR (le_max_right _ _)]
    ring
  have hl : shortcutStep^[kL] x = r + 3 ^ A * (2 ^ (k - kL) * j) := by
    rw [hxL, shortcutIterate_add_pow, hL, shortcutSlope_eq_three_pow]
  have hh : shortcutStep^[kR] (3 ^ E * x + 2) = s + 3 ^ B * (2 ^ (k - kR) * j) := by
    rw [hy, shortcutIterate_add_pow, hR, shortcutSlope_eq_three_pow]
    dsimp only [B]
    rw [pow_add]
    ring
  have hm := triplingPositive_dyadicCycleEndpoints_of_price hp hW hr hs hA hB
    (hprice.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))) hbelow
  exact (paidLanding_label hp hl).trans (hm.trans (paidLanding_label hp hh).symm)

/-- The original width budget pays the tail for every lift when the
phase and replay clocks satisfy this coefficient inequality. -/
theorem triplingShortSecondary_paidFunding {b E h w x k M : ℕ}
    (hshape : 3 ^ (h - 1) * w = 4 ^ (E - 1) * x + 1) (hbudget : 2 ^ h * w ≤ b)
    (hcoef : 33554432 * 3 ^ M * 3 ^ (h - 1) ≤ (2 : ℕ) ^ (h + 2 * (E - 1) + k)) :
    33554432 * (3 ^ M * (x / 2 ^ k)) < b := by
  let q := x / 2 ^ k
  have hq : 2 ^ k * q ≤ x := Nat.mul_div_le _ _
  have hroot : (2 : ℕ) ^ (h + 2 * (E - 1) + k) = (2 ^ h * 4 ^ (E - 1)) * 2 ^ k := by
    rw [pow_add, pow_add, show (4 : ℕ) = 2 ^ 2 by decide, pow_mul]
  have hshort : (4 : ℕ) ^ (E - 1) * x < 3 ^ (h - 1) * w := by omega
  have hr : 33554432 * (3 ^ M * q) * 3 ^ (h - 1) < b * 3 ^ (h - 1) := calc
    _ = (33554432 * 3 ^ M * 3 ^ (h - 1)) * q := by ring
    _ ≤ (2 : ℕ) ^ (h + 2 * (E - 1) + k) * q := Nat.mul_le_mul_right _ hcoef
    _ ≤ (2 ^ h * 4 ^ (E - 1)) * x := by rw [hroot, mul_assoc]; exact Nat.mul_le_mul_left _ hq
    _ < 2 ^ h * (3 ^ (h - 1) * w) := by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hshort (by positivity)
    _ ≤ _ := by
      rw [show 2 ^ h * (3 ^ (h - 1) * w) = (2 ^ h * w) * 3 ^ (h - 1) by ring]
      exact Nat.mul_le_mul_right _ hbudget
  exact Nat.lt_of_mul_lt_mul_right hr

theorem triplingShortSecondary_paidFundingAt1653 {b h w x : ℕ}
    (hh : h ≤ 473) (hshape : 3 ^ (h - 1) * w = 16 * x + 1) (hbudget : 2 ^ h * w ≤ b) :
    33554432 * (3 ^ 856 * (x / 2 ^ 1653)) < b := by
  refine triplingShortSecondary_paidFunding (E := 3) (show 3 ^ (h - 1) * w = 4 ^ (3 - 1) * x + 1 from hshape) hbudget ?_
  let d := 473 - h
  have h0 : (2 : ℕ) ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) _
  change 33554432 * 3 ^ 856 * 3 ^ (h - 1) ≤ (2 : ℕ) ^ (h + 4 + 1653)
  by_cases hpos : h = 0
  · subst h
    decide
  have h3 : (h - 1) + d = 472 := by dsimp [d]; omega
  have h2 : h + 4 + 1653 + d = 2130 := by dsimp [d]; omega
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ d) ?_ (by positivity)
  calc
    _ ≤ (33554432 * 3 ^ 856 * 3 ^ (h - 1)) * 3 ^ d := Nat.mul_le_mul_left _ h0
    _ = 33554432 * 3 ^ 856 * 3 ^ 472 := by rw [mul_assoc (33554432 * 3 ^ 856), ← pow_add, h3]
    _ ≤ (2 : ℕ) ^ 2130 := by decide
    _ = _ := by rw [← pow_add, h2]

private theorem paidLanding_twoCycle (n : ℕ) :
    shortcutStep^[2 * n] 2 = 2 ∧ shortcutOddCount (2 * n) 2 = n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.mul_succ]
      constructor
      · rw [Nat.add_comm (2 * n) 2, iterate_add_apply, ih.1]
        decide
      · rw [shortcutOddCount_add, ih.1, ih.2, show shortcutOddCount 2 2 = 1 by decide]

/-- A fully checked unequal-clock progression. The first reference is 2;
the other reaches 2 in thirteen shortcuts before repeating the cycle. -/
theorem triplingShortSecondary_paidReferenceAtTwo {b h w x : ℕ}
    (hres : x % 2 ^ 853 = 2) (hh : 2 ≤ h) (hh' : h ≤ 249)
    (hshape : 3 ^ (h - 1) * w = 16 * x + 1) (hbudget : 2 ^ h * w ≤ b) :
    TriplingShortSecondaryPaidReferenceAtClocks b 3 x 800 853 := by
  let q := x / 2 ^ 853
  have hleft : shortcutStep^[800] 2 = 2 ∧ shortcutOddCount 800 2 = 400 := paidLanding_twoCycle 400
  have hprefix : shortcutStep^[13] (3 ^ 3 * 2 + 2) = 2 ∧ shortcutOddCount 13 (3 ^ 3 * 2 + 2) = 5 := by decide
  have hr0 : shortcutStep^[840] 2 = 2 ∧ shortcutOddCount 840 2 = 420 := paidLanding_twoCycle 420
  have hright : shortcutStep^[853] (3 ^ 3 * 2 + 2) = 2 ∧ shortcutOddCount 853 (3 ^ 3 * 2 + 2) = 425 := by
    constructor
    · rw [show (853 : ℕ) = 840 + 13 by decide, iterate_add_apply, hprefix.1, hr0.1]
    · rw [show (853 : ℕ) = 13 + 840 by decide, shortcutOddCount_add, hprefix.1, hprefix.2, hr0.2]
  have hprice : 33554432 * (3 ^ 434 * q) < b := by
    refine triplingShortSecondary_paidFunding (E := 3) (show 3 ^ (h - 1) * w = 4 ^ (3 - 1) * x + 1 from hshape) hbudget ?_
    let d := 249 - h
    have h0 : (2 : ℕ) ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) _
    change 33554432 * 3 ^ 434 * 3 ^ (h - 1) ≤ (2 : ℕ) ^ (h + 4 + 853)
    have h3 : (h - 1) + d = 248 := by dsimp [d]; omega
    have h2 : h + 4 + 853 + d = 1106 := by dsimp [d]; omega
    refine Nat.le_of_mul_le_mul_right (c := 2 ^ d) ?_ (by positivity)
    calc
      _ ≤ (33554432 * 3 ^ 434 * 3 ^ (h - 1)) * 3 ^ d := Nat.mul_le_mul_left _ h0
      _ = 33554432 * 3 ^ 434 * 3 ^ 248 := by rw [mul_assoc (33554432 * 3 ^ 434), ← pow_add, h3]
      _ ≤ (2 : ℕ) ^ 1106 := by decide
      _ = _ := by rw [← pow_add, h2]
  unfold TriplingShortSecondaryPaidReferenceAtClocks
  dsimp only
  rw [show max (800 : ℕ) 853 = 853 by decide, hres, hleft.2, hright.2]
  refine ⟨2, 2, Or.inr rfl, Or.inr rfl, hleft.1, hright.1, by decide, by decide, ?_⟩
  change 33554432 * max (3 ^ 400 * (2 ^ 53 * q)) (3 ^ 428 * (2 ^ 0 * q)) < b
  have htail : max (3 ^ 400 * (2 ^ 53 * q)) (3 ^ 428 * (2 ^ 0 * q)) ≤ 3 ^ 434 * q := by
    refine max_le ?_ ?_
    · rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide : 3 ^ 400 * 2 ^ 53 ≤ (3 : ℕ) ^ 434)
    · simp only [pow_zero, one_mul]
      exact Nat.mul_le_mul_right _ (by decide : 3 ^ 428 ≤ (3 : ℕ) ^ 434)
  exact (Nat.mul_le_mul_left _ htail).trans_lt hprice

def TriplingLowerPhaseThirtyFour149PaidLandingCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w E x kL kR : ℕ,
    δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 2 ≤ h ∧
    triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧ Odd w ∧
    (E = 2 ∨ E = 3) ∧ 3 ^ (h - 1) * w = 4 ^ (E - 1) * x + 1 ∧
    TriplingShortSecondaryPaidReferenceAtClocks b E x kL kR

theorem triplingAgreement_of_lowerPhaseThirtyFour149PaidLandingCovered
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingLowerPhaseThirtyFour149PaidLandingCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, E, x, kL, kR, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, he, hshape, href⟩ := h
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  obtain ⟨hl, hr⟩ := triplingLowerPhaseThirtyFour149_shortSecondaryLabels hp hW
    hδ ht.pos hh hw hR he hshape hbudget hbelow
  exact hl.trans ((triplingShortSecondary_agreement_of_paidReferenceAtClocks hp hW href hbelow).symm.trans hr.symm)

#print axioms triplingPositive_scaledCycleEndpoints_of_price
#print axioms triplingPositive_dyadicCycleEndpoints_of_price
#print axioms triplingShortSecondary_agreement_of_paidReference
#print axioms triplingShortSecondary_agreement_of_paidReferenceAtClocks
#print axioms triplingShortSecondary_paidFunding
#print axioms triplingShortSecondary_paidFundingAt1653
#print axioms triplingShortSecondary_paidReferenceAtTwo
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149PaidLandingCovered

end CollatzConjecture
