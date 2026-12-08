import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingAdjacentStableContracting
import Collatz.Ledger.TriplingLowSecondaryEvenGapRestart

namespace CollatzConjecture

open Function

/-- The smaller upper representative has an exact budget after contracting. -/
theorem triplingContracting_intervalDonorMetric {x r : ℕ} (hx : 0 < x)
    (hdiv : 8 ^ r ∣ 5 * x - 1) :
    let y := triplingContractingStep^[r] x
    5 * (8 ^ r * (4 * y - 1)) + 8 ^ r + 4 * 3 ^ r = 20 * 3 ^ r * x := by
  let y := triplingContractingStep^[r] x
  obtain ⟨hy, _, hmetric⟩ := triplingContractingStep_iterateMetric hx hdiv
  change 0 < y at hy
  change 8 ^ r * (5 * y - 1) = 3 ^ r * (5 * x - 1) at hmetric
  change 5 * (8 ^ r * (4 * y - 1)) + 8 ^ r + 4 * 3 ^ r = 20 * 3 ^ r * x
  have hy' : 5 * (4 * y - 1) + 1 = 4 * (5 * y - 1) := by omega
  have hx' : (5 * x - 1) + 1 = 5 * x := by omega
  calc
    _ = 8 ^ r * (5 * (4 * y - 1) + 1) + 4 * 3 ^ r := by ring
    _ = 4 * (8 ^ r * (5 * y - 1)) + 4 * 3 ^ r := by rw [hy']; ring
    _ = (4 * 3 ^ r) * ((5 * x - 1) + 1) := by rw [hmetric]; ring
    _ = _ := by rw [hx']; ring

/-- The exact strict price test expressed using the parent budget and the entry. -/
theorem triplingContractingInterval_price_iff {C B x r : ℕ} (hx : 0 < x)
    (hdiv : 8 ^ r ∣ 5 * x - 1) :
    C * (4 * (triplingContractingStep^[r] x) - 1) < B ↔
      20 * C * 3 ^ r * x < 5 * 8 ^ r * B + C * (8 ^ r + 4 * 3 ^ r) := by
  let y := triplingContractingStep^[r] x
  have hmetric := triplingContracting_intervalDonorMetric hx hdiv
  change 5 * (8 ^ r * (4 * y - 1)) + 8 ^ r + 4 * 3 ^ r = 20 * 3 ^ r * x at hmetric
  have hs : 5 * 8 ^ r * (C * (4 * y - 1)) + C * (8 ^ r + 4 * 3 ^ r) =
      20 * C * 3 ^ r * x := by
    calc
      _ = C * (5 * (8 ^ r * (4 * y - 1)) + 8 ^ r + 4 * 3 ^ r) := by ring
      _ = C * (20 * 3 ^ r * x) := by rw [hmetric]
      _ = _ := by ring
  change C * (4 * y - 1) < B ↔ _
  rw [← hs]
  constructor
  · intro h
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (by positivity)) _
  · intro h
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right h)

theorem triplingContractingInterval_price_of_scaled {C B x r : ℕ} (hC : 0 < C)
    (hx : 0 < x) (hdiv : 8 ^ r ∣ 5 * x - 1) (hprice : (4 * C) * 3 ^ r * x ≤ 8 ^ r * B) :
    C * (4 * (triplingContractingStep^[r] x) - 1) < B := by
  apply (triplingContractingInterval_price_iff hx hdiv).mpr
  have hs : 20 * C * 3 ^ r * x ≤ 5 * 8 ^ r * B := by
    calc
      _ = 5 * ((4 * C) * 3 ^ r * x) := by ring
      _ ≤ 5 * (8 ^ r * B) := Nat.mul_le_mul_left 5 hprice
      _ = _ := by ring
  have hgap : 0 < C * (8 ^ r + 4 * 3 ^ r) := by positivity
  omega

/-- The paired return enters the initial interval using only the original parent price. -/
theorem triplingAgreement_of_contractingIntervalPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x r : ℕ} (hx : 0 < x) (hdiv : 8 ^ r ∣ 5 * x - 1)
    (hprice : 38 * (4 * (triplingContractingStep^[r] x) - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  let y := triplingContractingStep^[r] x
  have hy : 0 < y := (triplingContractingStep_iterateMetric hx hdiv).1
  have hle : y ≤ 4 * y - 1 := by omega
  have hsmall := (Nat.mul_le_mul_left 38 hle).trans_lt hprice
  have hL := TriplingInitialInterval38.initial_interval hp hW hbelow hy hsmall
  have hR := TriplingInitialInterval38.initial_interval hp hW hbelow (hy.trans_le hle) hprice
  have hstep := (hp (4 * y - 1)).trans (hp (shortcutStep (4 * y - 1)))
  change P (4 * y - 1) ↔ P (shortcutStep^[2] (4 * y - 1)) at hstep
  rw [show shortcutStep^[2] (4 * y - 1) = 9 * y - 1 from adaptive_odd_shift 2 y hy] at hstep
  exact (triplingAgreement_iff_contractingSteps hp hx hdiv).mpr
    (hL.trans (hR.symm.trans hstep))

theorem triplingAgreement_of_contractingIntervalScaledPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x r : ℕ} (hx : 0 < x) (hdiv : 8 ^ r ∣ 5 * x - 1)
    (hprice : 152 * 3 ^ r * x ≤ 8 ^ r * W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) :=
  triplingAgreement_of_contractingIntervalPrice hp hW hx hdiv
    (triplingContractingInterval_price_of_scaled (by decide : 0 < 38) hx hdiv hprice) hbelow

def TriplingContractingIntervalCovered (b x : ℕ) : Prop :=
  ∃ r : ℕ, 0 < x ∧ 8 ^ r ∣ 5 * x - 1 ∧
    38 * (4 * (triplingContractingStep^[r] x) - 1) < b

theorem triplingAgreement_of_contractingIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (h : TriplingContractingIntervalCovered b x)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  obtain ⟨r, hx, hdiv, hprice⟩ := h
  have hb := (extendedTriplingWeight_ge b).trans (hW.1 b)
  exact triplingAgreement_of_contractingIntervalPrice hp hW hx hdiv (hprice.trans_le hb) hbelow

theorem triplingContractingIntervalCovered_of_scaledPrice {b x r : ℕ} (hx : 0 < x)
    (hdiv : 8 ^ r ∣ 5 * x - 1) (hprice : 152 * 3 ^ r * x ≤ 8 ^ r * b) :
    TriplingContractingIntervalCovered b x :=
  ⟨r, hx, hdiv, triplingContractingInterval_price_of_scaled (by decide : 0 < 38) hx hdiv hprice⟩

private theorem contractingInterval_scale_up {b x r s : ℕ} (hrs : r ≤ s)
    (h : 152 * 3 ^ r * x ≤ 8 ^ r * b) : 152 * 3 ^ s * x ≤ 8 ^ s * b := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hrs
  calc
    _ = 3 ^ i * (152 * 3 ^ r * x) := by rw [pow_add]; ring
    _ ≤ 3 ^ i * (8 ^ r * b) := Nat.mul_le_mul_left _ h
    _ ≤ 8 ^ i * (8 ^ r * b) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 8) i)
    _ = _ := by rw [pow_add]; ring

theorem triplingContractingIntervalCovered_of_four {b x r : ℕ} (hx : 0 < x) (hr : 4 ≤ r)
    (hdiv : 8 ^ r ∣ 5 * x - 1) (hprice : 1539 * x ≤ 512 * b) :
    TriplingContractingIntervalCovered b x := by
  apply triplingContractingIntervalCovered_of_scaledPrice hx hdiv
  apply contractingInterval_scale_up (r := 4) hr
  calc
    _ = 8 * (1539 * x) := by ring
    _ ≤ 8 * (512 * b) := Nat.mul_le_mul_left 8 hprice
    _ = _ := by ring

theorem triplingContractingIntervalCovered_of_five {b x r : ℕ} (hx : 0 < x) (hr : 5 ≤ r)
    (hdiv : 8 ^ r ∣ 5 * x - 1) (hprice : 4617 * x ≤ 4096 * b) :
    TriplingContractingIntervalCovered b x := by
  apply triplingContractingIntervalCovered_of_scaledPrice hx hdiv
  apply contractingInterval_scale_up (r := 5) hr
  calc
    _ = 8 * (4617 * x) := by ring
    _ ≤ 8 * (4096 * b) := Nat.mul_le_mul_left 8 hprice
    _ = _ := by ring

theorem triplingContractingIntervalCovered_of_six {b x r : ℕ} (hx : 0 < x) (hr : 6 ≤ r)
    (hdiv : 8 ^ r ∣ 5 * x - 1) (hprice : 13851 * x ≤ 32768 * b) :
    TriplingContractingIntervalCovered b x := by
  apply triplingContractingIntervalCovered_of_scaledPrice hx hdiv
  apply contractingInterval_scale_up (r := 6) hr
  calc
    _ = 8 * (13851 * x) := by ring
    _ ≤ 8 * (32768 * b) := Nat.mul_le_mul_left 8 hprice
    _ = _ := by ring

theorem triplingContractingIntervalCovered_of_sixDouble {b x r : ℕ} (hx : 0 < x) (hr : 6 ≤ r)
    (hdiv : 8 ^ r ∣ 5 * x - 1) (hprice : x ≤ 2 * b) : TriplingContractingIntervalCovered b x :=
  triplingContractingIntervalCovered_of_six hx hr hdiv (by omega)

def TriplingLowClockContractingIntervalCovered (b : ℕ) : Prop :=
  TriplingLowClockContractingEntry TriplingContractingIntervalCovered b

theorem triplingAgreement_of_lowClockContractingIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb9 : b % 9 = 1) (h : TriplingLowClockContractingIntervalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_lowClockContractingEntry hp hW
    (fun hpair hbelow' => triplingAgreement_of_contractingIntervalCovered hp hW hpair hbelow')
    hb9 h hbelow

theorem triplingLowClockContractingIntervalCovered_clockTwo (k : ℕ)
    (hdiv : 8 ^ 5 ∣ 5 * (14 + 27 * k) - 1) :
    TriplingLowClockContractingIntervalCovered (37 + 72 * k) :=
  Or.inl ⟨k, rfl, triplingContractingIntervalCovered_of_five
    (by omega) le_rfl hdiv (by omega)⟩

theorem triplingLowClockContractingIntervalCovered_clockFour (k : ℕ)
    (hentry : TriplingLowSecondaryQuarterFits (73 + 288 * k) (55 + 216 * k))
    (hdiv : 8 ^ 5 ∣ 5 * (62 + 243 * k) - 1) :
    TriplingLowClockContractingIntervalCovered (73 + 288 * k) :=
  Or.inr (Or.inl ⟨k, rfl, hentry, triplingContractingIntervalCovered_of_five
    (by omega) le_rfl hdiv (by omega)⟩)

set_option maxHeartbeats 1000000 in
theorem triplingLowClockContractingIntervalCovered_phaseSix {d u v z r : ℕ}
    (hshape : 729 * u = 1 + 8 * v) (hv : Odd v)
    (hentry : shortcutStep v = 8 * (6 * z + 1)) (hz : Odd z)
    (hr : (d = 3 ∧ 5 ≤ r) ∨ (d = 4 ∧ 4 ≤ r))
    (hdiv : 8 ^ r ∣ 5 * shortcutStep z - 1) :
    TriplingLowClockContractingIntervalCovered (2 ^ d * u) := by
  let x := shortcutStep z
  have hmetric : 512 * x = 2187 * u + 133 := by
    have hv' := Nat.odd_iff.mp hv
    have hz' := Nat.odd_iff.mp hz
    simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)] at hentry
    have hvform : v = 32 * z + 5 := by clear * - hentry hv'; omega
    have hxform : x = (3 * z + 1) / 2 := by
      simp only [x, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hz)]
    have hzform : 2 * x = 3 * z + 1 := by clear * - hxform hz'; omega
    have huform : 729 * u = 256 * z + 41 := by clear * - hshape hvform; omega
    clear * - huform hzform
    omega
  have hx : 0 < x := by clear * - hmetric; omega
  have hu : 0 < u := by clear * - hshape; omega
  have hterminal : TriplingContractingIntervalCovered (2 ^ d * u) x := by
    rcases hr with ⟨rfl, hfive⟩ | ⟨rfl, hfour⟩
    · apply triplingContractingIntervalCovered_of_five hx hfive hdiv
      change 4617 * x ≤ 4096 * (8 * u)
      clear * - hmetric hu
      omega
    · apply triplingContractingIntervalCovered_of_four hx hfour hdiv
      change 1539 * x ≤ 512 * (16 * u)
      clear * - hmetric hu
      omega
  exact Or.inr (Or.inr ⟨d, u, v, z, rfl, hr.imp And.left And.left, hshape, hv, hentry, hz, hterminal⟩)

set_option maxHeartbeats 1000000 in
/-- The gap-two entry consumes six dyadic digits before the contracting run. -/
theorem triplingAgreement_of_evenGapRestartIntervalPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b Z r : ℕ} (hzpos : 2 ≤ Z) (hbits : 64 * 8 ^ r ∣ 5 * Z - 8)
    (hprice : 38 * (4 * (triplingContractingStep^[r] ((3 * Z + 8) / 64)) - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P Z ↔ P (9 * Z + 2) := by
  have h64 : 64 ∣ 5 * Z - 8 := (dvd_mul_right 64 _).trans hbits
  have hz : Z % 64 = 40 := by clear * - hzpos h64; omega
  let x := (3 * Z + 8) / 64
  have hform : Z = 40 + 64 * (Z / 64) := by clear * - hz; omega
  have hx : x = 2 + 3 * (Z / 64) := by clear * - hform; dsimp only [x]; omega
  have hmetric : 64 * (5 * x - 1) = 3 * (5 * Z - 8) := by clear * - hx hform; omega
  obtain ⟨k, hk⟩ := hbits
  have hprefix : 8 ^ r ∣ 5 * x - 1 := by
    refine ⟨3 * k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) ?_⟩
    rw [hmetric, hk]
    ring
  exact (triplingAgreement_iff_evenGapRestart hp hz).mpr
    (triplingAgreement_of_contractingIntervalPrice hp hW (by clear * - hx; omega) hprefix hprice hbelow)

set_option maxHeartbeats 1000000 in
/-- Use the first affordable contracted endpoint, allowing zero further contractions. -/
theorem triplingAgreement_of_lowSecondaryWidthOneEvenIntervalPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h t w r : ℕ} (hh : 1 ≤ h) (ht : Odd t) (hw : w = 2 ^ h * t - 1)
    (hphase : (3 ^ h * t) % 8 = 1) (hbits : 2 ^ (8 + 3 * r) ∣ 5 * (3 ^ h * t) - 37)
    (hprice : 38 * (4 * (triplingContractingStep^[r] ((3 * (3 ^ h * t) + 29) / 256)) - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + 2 * w) ↔ P w := by
  let q := 3 ^ h * t
  let Z := (q - 1) / 4
  change q % 8 = 1 at hphase
  have hq3 : 3 ∣ q := (Nat.pow_dvd_pow 3 hh).trans (dvd_mul_right _ _)
  have hqpos : 0 < q := Nat.mul_pos (by positivity) ht.pos
  have hphase4 : q % 4 = 1 := by clear * - hphase; omega
  have hq : q = 4 * Z + 1 := by clear * - hphase4; dsimp only [Z]; omega
  have hZ : 2 ≤ Z := by clear * - hq3 hqpos hq; omega
  have hscale : 5 * q - 37 = 4 * (5 * Z - 8) := by clear * - hq hZ; omega
  have hfactor : (2 : ℕ) ^ (8 + 3 * r) = 4 * (64 * 8 ^ r) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 4 * 64 by decide,
      show (2 : ℕ) ^ 3 = 8 by decide, mul_assoc]
  change 2 ^ (8 + 3 * r) ∣ 5 * q - 37 at hbits
  obtain ⟨k, hk⟩ := hbits
  have hprefix : 64 * 8 ^ r ∣ 5 * Z - 8 := by
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ?_⟩
    rw [← hscale, hk, hfactor]
    ring
  have hcoord : (3 * Z + 8) / 64 = (3 * q + 29) / 256 := by clear * - hq; omega
  exact (triplingAgreement_iff_lowSecondaryWidthOneGapTwo hp hh ht hw hphase4).mpr
    (triplingAgreement_of_evenGapRestartIntervalPrice hp hW hZ hprefix
      (by rw [hcoord]; exact hprice) hbelow)

def TriplingLowSecondaryWidthOneEvenIntervalCovered (b : ℕ) : Prop :=
  ∃ d δ g s u v w h t r : ℕ, d < 40 ∧ δ < 2 ∧ 2 ≤ g ∧ g ≤ 4 ∧ b = 2 ^ d * u ∧
    Odd v ∧ 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v ∧ 3 * v + 1 = 2 ^ (s + 1) * w ∧
    (triplingLowSecondaryProfile d δ g).clock ≤ s + g + 1 ∧
    (triplingLowSecondaryProfile d δ g).length g s = 1 ∧ 1 ≤ h ∧ Odd t ∧ w = 2 ^ h * t - 1 ∧
    (3 ^ h * t) % 8 = 1 ∧ 2 ^ (8 + 3 * r) ∣ 5 * (3 ^ h * t) - 37 ∧
    38 * (4 * (triplingContractingStep^[r] ((3 * (3 ^ h * t) + 29) / 256)) - 1) < b

theorem triplingAgreement_of_lowSecondaryWidthOneEvenIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingLowSecondaryWidthOneEvenIntervalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, δ, g, s, u, v, w, h, t, r, hd, hδ, hg, hg', rfl, hv, hupper, hsteps, hclock,
    hwidth, hh, ht, hw, hphase, hbits, hprice⟩ := h
  have hb := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 _)
  exact (triplingAgreement_iff_lowClockSecondaryWidthOne hp hd hδ hg hg' hv hupper hsteps hclock hwidth).mpr
    (triplingAgreement_of_lowSecondaryWidthOneEvenIntervalPrice hp hW hh ht hw hphase hbits
      (hprice.trans_le hb) hbelow)

#print axioms triplingContracting_intervalDonorMetric
#print axioms triplingContractingInterval_price_iff
#print axioms triplingContractingInterval_price_of_scaled
#print axioms triplingAgreement_of_contractingIntervalPrice
#print axioms triplingAgreement_of_contractingIntervalScaledPrice
#print axioms triplingAgreement_of_lowClockContractingIntervalCovered
#print axioms triplingLowClockContractingIntervalCovered_clockTwo
#print axioms triplingLowClockContractingIntervalCovered_clockFour
#print axioms triplingLowClockContractingIntervalCovered_phaseSix
#print axioms triplingAgreement_of_evenGapRestartIntervalPrice
#print axioms triplingAgreement_of_lowSecondaryWidthOneEvenIntervalPrice
#print axioms triplingAgreement_of_lowSecondaryWidthOneEvenIntervalCovered

end CollatzConjecture
