import Collatz.Ledger.TriplingResonantPhaseThree
import Collatz.Ledger.TriplingAdjacentStableContracting
import Collatz.Community.Ledger.TriplingInitialInterval64

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000

private theorem phaseThreePaired_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The relative pair can use the initial interval belonging to the original
induction parent. Its own rank and admissibility do not enter the comparison. -/
theorem triplingAgreement_of_pairInInitialInterval64 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (hx : 0 < x) (hprice : 64 * (4 * x - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  have hle : x ≤ 4 * x - 1 := by omega
  have hl := TriplingInitialInterval64.initial_interval hp hW hbelow hx
    ((Nat.mul_le_mul_left 64 hle).trans_lt hprice)
  have hr := TriplingInitialInterval64.initial_interval hp hW hbelow (hx.trans_le hle) hprice
  exact hl.trans (hr.symm.trans (phaseThreePaired_label hp (adaptive_odd_shift 2 x hx)))

theorem triplingAgreement_iff_phaseThreePairedShorten {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {d L r q : ℕ} (hd : d = 0 ∨ d = 1) (hr : 2 ≤ r) :
    let b := 2 ^ d * (3 + 32 * (2 ^ (2 * L + r) * q))
    let a := 1 + 2 ^ r * (9 * (3 ^ L * q))
    (P b ↔ P (9 * b - 1)) ↔ (P a ↔ P (9 * a - 1)) := by
  obtain ⟨hl, hh⟩ := triplingResonantPhaseThree_labels hp hd (2 ^ (2 * L + r) * q)
  obtain ⟨hlo, hhi⟩ := triplingResonantPhaseThree_shorten hp hr L (9 * q)
  dsimp only at hl hh hlo hhi ⊢
  rw [show 1 + 2 ^ (2 * L + r) * (9 * q) = 1 + 9 * (2 ^ (2 * L + r) * q) by ring,
    show 3 ^ L * (9 * q) = 9 * (3 ^ L * q) by ring] at hlo hhi
  exact iff_congr (hl.trans hlo) (hh.trans hhi)

def triplingPhaseThreeEvenCoordinate (L q : ℕ) : ℕ := (1 + 27 * (3 ^ L * q)) / 2

def triplingPhaseThreeOddCoordinate (L q : ℕ) : ℕ := (1 + 81 * (3 ^ L * q)) / 2

private theorem phaseThreePaired_oddForm {L q : ℕ} (hq : Odd q) :
    3 ^ L * q = 2 * ((3 ^ L * q) / 2) + 1 := by
  have hm := Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow (n := L)).mul hq)
  omega

/-- Even precision lands in the full clock-two contracting comparison. -/
theorem triplingAgreement_iff_phaseThreeEvenPrecision {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {d L q : ℕ} (hd : d = 0 ∨ d = 1) (hq : Odd q) :
    let b := 2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q))
    let x := triplingPhaseThreeEvenCoordinate L q
    (P b ↔ P (9 * b - 1)) ↔ (P x ↔ P (9 * x - 1)) := by
  let k := (3 ^ L * q) / 2
  have hk : 3 ^ L * q = 2 * k + 1 := phaseThreePaired_oddForm hq
  have ha : 1 + 2 ^ 2 * (9 * (3 ^ L * q)) = 37 + 72 * k := by rw [hk]; ring
  have hx : triplingPhaseThreeEvenCoordinate L q = 14 + 27 * k := by
    unfold triplingPhaseThreeEvenCoordinate
    rw [hk]
    omega
  have h := triplingAgreement_iff_phaseThreePairedShorten hp (L := L) (r := 2) (q := q) hd le_rfl
  dsimp only at h ⊢
  rw [ha] at h
  rw [hx]
  exact h.trans (triplingAgreement_iff_contractingClockTwoDepthZero hp k)

/-- Odd precision gives a pair at adjacent dyadic exponents around minus one. -/
theorem triplingAgreement_iff_phaseThreeOddPrecision {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {d L q : ℕ} (hd : d = 0 ∨ d = 1) (hq : Odd q) :
    let b := 2 ^ d * (3 + 32 * (2 ^ (2 * L + 3) * q))
    let y := triplingPhaseThreeOddCoordinate L q
    (P b ↔ P (9 * b - 1)) ↔ (P (2 * y + 1) ↔ P y) := by
  let X := 3 ^ L * q
  let y := triplingPhaseThreeOddCoordinate L q
  let a := 1 + 2 ^ 3 * (9 * X)
  have hx : X = 2 * (X / 2) + 1 := phaseThreePaired_oddForm hq
  have hy : 2 * y = 1 + 81 * X := by
    change 2 * ((1 + 81 * X) / 2) = 1 + 81 * X
    omega
  have hl : shortcutStep^[3] a = 2 * y + 1 := by
    dsimp only [a]
    rw [shortcutIterate_add_pow, show shortcutStep^[3] 1 = 2 by decide,
      show shortcutSlope 3 1 = 9 by decide]
    omega
  have hh : 9 * a - 1 = 2 ^ 4 * y := by change 9 * (1 + 2 ^ 3 * (9 * X)) - 1 = _; omega
  have hr : shortcutStep^[4] (9 * a - 1) = y := by
    rw [hh]
    exact shortcutFork_halvings 4 y
  have h := triplingAgreement_iff_phaseThreePairedShorten hp (L := L) (r := 3) (q := q) hd (by decide)
  exact h.trans (iff_congr (phaseThreePaired_label hp hl)
    (phaseThreePaired_label hp hr))

theorem triplingAgreement_of_phaseThreeOddRunFree {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {d L q H w : ℕ} (hd : d = 0 ∨ d = 1) (hq : Odd q)
    (hfactor : triplingPhaseThreeOddCoordinate L q + 1 = 2 ^ H * w) (hw : Odd w)
    (hphase : (3 ^ H * w) % 4 = 3) :
    let b := 2 ^ d * (3 + 32 * (2 ^ (2 * L + 3) * q))
    P b ↔ P (9 * b - 1) := by
  let y := triplingPhaseThreeOddCoordinate L q
  change y + 1 = 2 ^ H * w at hfactor
  have hy : y = 2 ^ H * w - 1 := by omega
  have htwo : 2 * y + 1 = 2 ^ (H + 1) * w - 1 := by
    rw [pow_succ, show (2 ^ H * 2) * w = 2 * (2 ^ H * w) by ring, ← hfactor]
    omega
  have hl := phaseThreePaired_label hp (adaptive_odd_shift H w hw.pos)
  have hh := phaseThreePaired_label hp (adaptive_odd_shift (H + 1) w hw.pos)
  rw [← hy] at hl
  rw [← htwo, show 3 ^ (H + 1) * w = 3 * (3 ^ H * w) by rw [pow_succ]; ring] at hh
  exact (triplingAgreement_iff_phaseThreeOddPrecision hp hd hq).mpr
    (hh.trans ((adaptive_free_phase hp hphase).symm.trans hl.symm))

/-- Any certified contraction prefix can spend the original parent's
interval at its endpoint. This includes prefixes of length zero. -/
theorem triplingAgreement_of_phaseThreeEvenRunPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d L q r : ℕ} (hd : d = 0 ∨ d = 1) (hq : Odd q)
    (hprefix : 8 ^ r ∣ 5 * triplingPhaseThreeEvenCoordinate L q - 1)
    (hprice : 64 * (4 * triplingContractingStep^[r] (triplingPhaseThreeEvenCoordinate L q) - 1) <
      W (2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q))))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q)))) :
    let b := 2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q))
    P b ↔ P (9 * b - 1) := by
  have hqpos := hq.pos
  have hpos : 0 < 3 ^ L * q := by positivity
  have hx : 0 < triplingPhaseThreeEvenCoordinate L q := by
    unfold triplingPhaseThreeEvenCoordinate
    omega
  have hy := (triplingContractingStep_iterateMetric hx hprefix).1
  exact (triplingAgreement_iff_phaseThreeEvenPrecision hp hd hq).mpr
    ((triplingAgreement_iff_contractingSteps hp hx hprefix).mpr
      (triplingAgreement_of_pairInInitialInterval64 hp hW hy hprice hbelow))

def TriplingPhaseThreePairedRunCovered (b : ℕ) : Prop :=
  ∃ d L q : ℕ, (d = 0 ∨ d = 1) ∧ Odd q ∧
    ((b = 2 ^ d * (3 + 32 * (2 ^ (2 * L + 3) * q)) ∧ ∃ H w : ℕ, Odd w ∧
      triplingPhaseThreeOddCoordinate L q + 1 = 2 ^ H * w ∧ (3 ^ H * w) % 4 = 3) ∨
     (b = 2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q)) ∧ ∃ r : ℕ,
      8 ^ r ∣ 5 * triplingPhaseThreeEvenCoordinate L q - 1 ∧
      64 * (4 * triplingContractingStep^[r] (triplingPhaseThreeEvenCoordinate L q) - 1) < b))

theorem triplingAgreement_of_phaseThreePairedRunCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingPhaseThreePairedRunCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, L, q, hd, hq, ⟨rfl, H, w, hw, hfactor, hphase⟩ | ⟨rfl, r, hprefix, hprice⟩⟩ := h
  · exact triplingAgreement_of_phaseThreeOddRunFree hp hd hq hfactor hw hphase
  · exact triplingAgreement_of_phaseThreeEvenRunPrice hp hW hd hq hprefix
      (hprice.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))) hbelow

private theorem phaseThreePaired_evenCoordinate_le {L q : ℕ} (hq : Odd q) :
    9 * triplingPhaseThreeEvenCoordinate L q ≤ 3 + 32 * (2 ^ (2 * L + 2) * q) := by
  have h3 : (3 : ℕ) ^ L ≤ 4 ^ L := Nat.pow_le_pow_left (by decide) _
  have hp := Nat.mul_le_mul_right q h3
  have hqpos := hq.pos
  have hpos : 0 < (3 : ℕ) ^ L * q := by positivity
  have hpow : (2 : ℕ) ^ (2 * L + 2) = 4 * 4 ^ L := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [hpow]
  unfold triplingPhaseThreeEvenCoordinate
  have he : (3 + 32 * (4 * 4 ^ L * q)) = 3 + 128 * (4 ^ L * q) := by ring
  rw [he]
  omega

/-- Four initial contractions at depth zero, or three at depth one,
already place both normalized arms in the original numerical interval. -/
theorem triplingPhaseThreePairedRunCovered_of_evenPrefix {d L q : ℕ} (hq : Odd q)
    (h : (d = 0 ∧ 8 ^ 4 ∣ 5 * triplingPhaseThreeEvenCoordinate L q - 1) ∨
         (d = 1 ∧ 8 ^ 3 ∣ 5 * triplingPhaseThreeEvenCoordinate L q - 1)) :
    TriplingPhaseThreePairedRunCovered (2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q))) := by
  let x := triplingPhaseThreeEvenCoordinate L q
  let u := 3 + 32 * (2 ^ (2 * L + 2) * q)
  have hu : 9 * x ≤ u := phaseThreePaired_evenCoordinate_le hq
  have hx : 0 < x := by
    have hqpos := hq.pos
    have hpos : 0 < (3 : ℕ) ^ L * q := by positivity
    dsimp [x, triplingPhaseThreeEvenCoordinate]
    omega
  rcases h with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · refine ⟨0, L, q, Or.inl rfl, hq, Or.inr ⟨rfl, 4, hr, ?_⟩⟩
    let y := triplingContractingStep^[4] x
    obtain ⟨hy, _, he⟩ := triplingContractingStep_iterateMetric hx hr
    change 4096 * (5 * y - 1) = 81 * (5 * x - 1) at he
    change 0 < y at hy
    change 64 * (4 * y - 1) < 2 ^ 0 * u
    rw [pow_zero, one_mul]
    omega
  · refine ⟨1, L, q, Or.inr rfl, hq, Or.inr ⟨rfl, 3, hr, ?_⟩⟩
    let y := triplingContractingStep^[3] x
    obtain ⟨hy, _, he⟩ := triplingContractingStep_iterateMetric hx hr
    change 512 * (5 * y - 1) = 27 * (5 * x - 1) at he
    change 0 < y at hy
    change 64 * (4 * y - 1) < 2 ^ 1 * u
    rw [pow_one]
    omega

#print axioms triplingAgreement_of_pairInInitialInterval64
#print axioms triplingAgreement_iff_phaseThreePairedShorten
#print axioms triplingAgreement_iff_phaseThreeEvenPrecision
#print axioms triplingAgreement_iff_phaseThreeOddPrecision
#print axioms triplingAgreement_of_phaseThreeOddRunFree
#print axioms triplingAgreement_of_phaseThreeEvenRunPrice
#print axioms triplingAgreement_of_phaseThreePairedRunCovered
#print axioms triplingPhaseThreePairedRunCovered_of_evenPrefix

end CollatzConjecture
