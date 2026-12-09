import Collatz.Ledger.TriplingResonantPhaseThreeInterval
import Collatz.Ledger.TriplingResonantPhaseThreePairedRuns
import Collatz.Ledger.TriplingContractingComparison

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000

private theorem paidCofactorReference_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem paidCofactorReference_pairs (r m : ℕ) :
    shortcutStep^[2 * r] (1 + 4 ^ r * m) = 1 + 3 ^ r * m := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, iterate_add_apply,
      show 1 + 4 ^ (r + 1) * m = 1 + 2 ^ 2 * (4 ^ r * m) by rw [pow_succ]; ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
      show shortcutSlope 2 1 = 3 by decide,
      show 3 * (4 ^ r * m) = 4 ^ r * (3 * m) by ring, ih, pow_succ]
    ring

/-- A protected paid inverse supplies the tripling comparison at an odd
cofactor in the ternary class seven, independently of its binary phase. -/
theorem triplingAgreement_of_paidCofactorTriple {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b k : ℕ}
    (hprice : W (19 + 144 * k) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (7 + 54 * k) ↔ P (3 * (7 + 54 * k)) := by
  let w := 7 + 54 * k
  let c := 19 + 144 * k
  have hw : Odd w := Nat.odd_iff.mpr (by dsimp [w]; omega)
  have h3w : Odd (3 * w) := (by decide : Odd (3 : ℕ)).mul hw
  have hl : shortcutStep^[4] c = shortcutStep w := by
    rw [show c = 19 + 2 ^ 4 * (9 * k) by dsimp [c]; ring, shortcutIterate_add_pow,
      show shortcutStep^[4] 19 = 11 by decide, show shortcutSlope 4 19 = 9 by decide]
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hw)]
    dsimp [w]
    omega
  have hr : shortcutStep^[4] (9 * c - 1) = shortcutStep (3 * w) := by
    rw [show 9 * c - 1 = 170 + 2 ^ 4 * (81 * k) by dsimp [c]; omega, shortcutIterate_add_pow,
      show shortcutStep^[4] 170 = 32 by decide, show shortcutSlope 4 170 = 3 by decide]
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr h3w)]
    dsimp [w]
    omega
  have hpaid := hbelow c (by dsimp [c]; omega) (by dsimp [c]; omega) hprice
  exact (hp w).trans ((paidCofactorReference_label hp hl).symm.trans
    (hpaid.trans ((paidCofactorReference_label hp hr).trans (hp (3 * w)).symm)))

theorem triplingAgreement_of_paidCofactorTripleSecond {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b k : ℕ}
    (hprice : W (262 + 288 * k) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (49 + 54 * k) ↔ P (3 * (49 + 54 * k)) := by
  let w := 49 + 54 * k
  let c := 262 + 288 * k
  have hw : Odd w := Nat.odd_iff.mpr (by dsimp [w]; omega)
  have h3w : Odd (3 * w) := (by decide : Odd (3 : ℕ)).mul hw
  have hl : shortcutStep^[5] c = shortcutStep w := by
    rw [show c = 262 + 2 ^ 5 * (9 * k) by dsimp [c]; ring, shortcutIterate_add_pow,
      show shortcutStep^[5] 262 = 74 by decide, show shortcutSlope 5 262 = 9 by decide]
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hw)]
    dsimp [w]
    omega
  have hr : shortcutStep^[5] (9 * c - 1) = shortcutStep (3 * w) := by
    rw [show 9 * c - 1 = 2357 + 2 ^ 5 * (81 * k) by dsimp [c]; omega, shortcutIterate_add_pow,
      show shortcutStep^[5] 2357 = 221 by decide, show shortcutSlope 5 2357 = 3 by decide]
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr h3w)]
    dsimp [w]
    omega
  have hpaid := hbelow c (by dsimp [c]; omega) (by dsimp [c]; omega) hprice
  exact (hp w).trans ((paidCofactorReference_label hp hl).symm.trans
    (hpaid.trans ((paidCofactorReference_label hp hr).trans (hp (3 * w)).symm)))

/-- The upper arm can use a positive integer reference word before its
positive contractions. Both resulting visitors spend the original budget. -/
theorem triplingAgreement_of_cofactorReferenceIntervalFromTriple {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b w a e n s m t C R : ℕ} (hwo : Odd w) (htriple : P w ↔ P (3 * w))
    (hleft : 9 * w + 1 = 2 ^ (e + 1) * (1 + 4 ^ n * m))
    (hright : 9 * (3 ^ a * w) - 1 = 2 ^ (e + 1) * (R + 2 ^ C * (4 ^ s * t)))
    (href : shortcutStep^[C] R = 1)
    (hprice : 64 * max (1 + 3 ^ n * m) (1 + 3 ^ s * (shortcutSlope C R * t)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 ^ a * w) ↔ P (9 * (2 ^ a * w) - 1) := by
  let l := 1 + 4 ^ n * m
  let u := R + 2 ^ C * (4 ^ s * t)
  change 9 * w + 1 = 2 ^ (e + 1) * l at hleft
  change 9 * (3 ^ a * w) - 1 = 2 ^ (e + 1) * u at hright
  have hwpos := hwo.pos
  have h3w : Odd (3 * w) := (by decide : Odd (3 : ℕ)).mul hwo
  have h3step : shortcutStep (3 * w) = 2 ^ e * l := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr h3w)]
    rw [pow_succ, show 2 ^ e * 2 * l = 2 * (2 ^ e * l) by ring] at hleft
    omega
  have hl : P (2 ^ a * w) ↔ P l := by
    exact (paidCofactorReference_label hp (shortcutFork_halvings a w)).trans
      (htriple.trans ((hp (3 * w)).trans
        (by rw [h3step]; exact paidCofactorReference_label hp (shortcutFork_halvings e l))))
  have hup := adaptive_odd_shift a (9 * w) (by positivity : 0 < 9 * w)
  rw [show 2 ^ a * (9 * w) = 9 * (2 ^ a * w) by ring,
    show 3 ^ a * (9 * w) = 9 * (3 ^ a * w) by ring, hright] at hup
  have hr : P (9 * (2 ^ a * w) - 1) ↔ P u :=
    (paidCofactorReference_label hp hup).trans (paidCofactorReference_label hp (shortcutFork_halvings (e + 1) u))
  have hc : shortcutStep^[C] u = 1 + 4 ^ s * (shortcutSlope C R * t) := by
    dsimp [u]
    rw [shortcutIterate_add_pow, href]
    ring
  have hj : shortcutStep^[2 * s + C] u = 1 + 3 ^ s * (shortcutSlope C R * t) := by
    rw [iterate_add_apply, hc, paidCofactorReference_pairs]
  have hpair := triplingAgreement_of_replayedInterval64 hp hW (paidCofactorReference_pairs n m) hj
    (by positivity) (by positivity) hprice hbelow
  exact hl.trans (hpair.trans hr.symm)

theorem triplingAgreement_of_paidCofactorReferenceInterval {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b k a e n s m t C R : ℕ}
    (hleft : 9 * (7 + 54 * k) + 1 = 2 ^ (e + 1) * (1 + 4 ^ n * m))
    (hright : 9 * (3 ^ a * (7 + 54 * k)) - 1 = 2 ^ (e + 1) * (R + 2 ^ C * (4 ^ s * t)))
    (href : shortcutStep^[C] R = 1) (hpaid : W (19 + 144 * k) < W b)
    (hprice : 64 * max (1 + 3 ^ n * m) (1 + 3 ^ s * (shortcutSlope C R * t)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 ^ a * (7 + 54 * k)) ↔ P (9 * (2 ^ a * (7 + 54 * k)) - 1) :=
  triplingAgreement_of_cofactorReferenceIntervalFromTriple hp hW (Nat.odd_iff.mpr (by omega))
    (triplingAgreement_of_paidCofactorTriple hp hpaid hbelow) hleft hright href hprice hbelow

theorem triplingAgreement_of_cofactorEightIntervalFromTriple {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b w r m : ℕ} (hwo : Odd w) (htriple : P w ↔ P (3 * w))
    (hshape : 9 * w + 1 = 2 * (1 + 4 ^ (r + 4) * m))
    (hprice : 64 * (1 + 6 * (3 ^ (r + 4) * m)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (8 * w) ↔ P (9 * (8 * w) - 1) := by
  have hw : 9 * w + 1 = 2 * (1 + 4 ^ (r + 4) * m) := hshape
  have hR : 9 * (3 ^ 3 * w) - 1 = 2 ^ (0 + 1) * (13 + 2 ^ 7 * (4 ^ r * (54 * m))) := by
    have he : 9 * (3 ^ 3 * w) - 1 = 27 * (9 * w + 1) - 28 := by norm_num; omega
    have h1 : 4 ^ (r + 4) * m = 256 * (4 ^ r * m) := by rw [pow_add]; norm_num; ring
    have h2 : 2 ^ 7 * (4 ^ r * (54 * m)) = 6912 * (4 ^ r * m) := by norm_num; ring
    rw [he, hw, h1, h2]
    norm_num
    omega
  have hl : 9 * w + 1 = 2 ^ (0 + 1) * (1 + 4 ^ (r + 4) * m) := hshape
  have ha : 3 ^ r * (shortcutSlope 7 13 * (54 * m)) = 6 * (3 ^ (r + 4) * m) := by
    rw [show shortcutSlope 7 13 = 9 by decide, pow_add (3 : ℕ) r 4]
    norm_num
    ring
  have hle : 1 + 3 ^ (r + 4) * m ≤ 1 + 6 * (3 ^ (r + 4) * m) := by omega
  have hc : 64 * max (1 + 3 ^ (r + 4) * m) (1 + 3 ^ r * (shortcutSlope 7 13 * (54 * m))) < W b := by
    rwa [ha, max_eq_right hle]
  exact triplingAgreement_of_cofactorReferenceIntervalFromTriple hp hW (a := 3) (e := 0) (n := r + 4)
    (s := r) (t := 54 * m) (C := 7) (R := 13) hwo htriple hl hR (by decide) hc hbelow

theorem triplingAgreement_of_paidCofactorEightInterval {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b k r m : ℕ} (hshape : 9 * (7 + 54 * k) + 1 = 2 * (1 + 4 ^ (r + 4) * m))
    (hpaid : W (19 + 144 * k) < W b) (hprice : 64 * (1 + 6 * (3 ^ (r + 4) * m)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (8 * (7 + 54 * k)) ↔ P (9 * (8 * (7 + 54 * k)) - 1) :=
  triplingAgreement_of_cofactorEightIntervalFromTriple hp hW (Nat.odd_iff.mpr (by omega))
    (triplingAgreement_of_paidCofactorTriple hp hpaid hbelow) hshape hprice hbelow

def TriplingPaidCofactorEightIntervalCovered (b x : ℕ) : Prop :=
  ∃ k r m : ℕ, x = 8 * (7 + 54 * k) ∧
    9 * (7 + 54 * k) + 1 = 2 * (1 + 4 ^ (r + 4) * m) ∧
    extendedTriplingWeight (19 + 144 * k) = 19 + 144 * k ∧
    19 + 144 * k < b ∧ 64 * (1 + 6 * (3 ^ (r + 4) * m)) < b

private theorem paidCofactorReference_price {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (h8 : c % 8 = 3 ∨ c % 8 = 6) (he : extendedTriplingWeight c = c)
    (hcost : c < b) : W c < W b := by
  have hreserve : c % 262144 ≠ 194543 := by
    intro heq
    have h := Nat.mod_mod_of_dvd c (by decide : 8 ∣ 262144)
    rw [heq] at h
    omega
  have hw := hW.2.2 c he (Or.inl (by omega)) hreserve
  exact hw.trans_lt (hcost.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))

theorem triplingAgreement_of_paidCofactorEightIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (hc : TriplingPaidCofactorEightIntervalCovered b x)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  obtain ⟨k, r, m, rfl, hshape, he, hcost, hprice⟩ := hc
  have hb := (extendedTriplingWeight_ge b).trans (hW.1 b)
  exact triplingAgreement_of_paidCofactorEightInterval hp hW hshape
    (paidCofactorReference_price hW (Or.inl (by omega)) he hcost) (hprice.trans_le hb) hbelow

def TriplingLowClockPaidCofactorIntervalCovered (b : ℕ) : Prop :=
  TriplingLowClockContractingEntry TriplingPaidCofactorEightIntervalCovered b

theorem triplingAgreement_of_lowClockPaidCofactorIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hadm : b % 9 = 1) (h : TriplingLowClockPaidCofactorIntervalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_lowClockContractingEntry hp hW
    (fun ht hb => triplingAgreement_of_paidCofactorEightIntervalCovered hp hW ht hb) hadm h hbelow

def TriplingPhaseThreeSecondCofactorIntervalCovered (b : ℕ) : Prop :=
  ∃ d L q k r m : ℕ, (d = 0 ∨ d = 1) ∧ Odd q ∧ b = 2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q)) ∧
    triplingPhaseThreeEvenCoordinate L q = 8 * (49 + 54 * k) ∧
    9 * (49 + 54 * k) + 1 = 2 * (1 + 4 ^ (r + 4) * m) ∧
    extendedTriplingWeight (262 + 288 * k) = 262 + 288 * k ∧
    262 + 288 * k < b ∧ 64 * (1 + 6 * (3 ^ (r + 4) * m)) < b

theorem triplingAgreement_of_phaseThreeSecondCofactorIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingPhaseThreeSecondCofactorIntervalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, L, q, k, r, m, hd, hq, rfl, hx, hshape, he, hcost, hprice⟩ := hc
  have hw := triplingAgreement_of_paidCofactorTripleSecond hp
    (paidCofactorReference_price hW (Or.inr (by omega)) he hcost) hbelow
  have hbudget := hprice.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))
  have hpair := triplingAgreement_of_cofactorEightIntervalFromTriple hp hW
    (Nat.odd_iff.mpr (by omega)) hw hshape hbudget hbelow
  rw [← hx] at hpair
  exact (triplingAgreement_iff_phaseThreeEvenPrecision hp hd hq).mpr hpair

#print axioms triplingAgreement_of_paidCofactorTriple
#print axioms triplingAgreement_of_paidCofactorTripleSecond
#print axioms triplingAgreement_of_cofactorReferenceIntervalFromTriple
#print axioms triplingAgreement_of_paidCofactorReferenceInterval
#print axioms triplingAgreement_of_cofactorEightIntervalFromTriple
#print axioms triplingAgreement_of_paidCofactorEightInterval
#print axioms triplingAgreement_of_paidCofactorEightIntervalCovered
#print axioms triplingAgreement_of_lowClockPaidCofactorIntervalCovered
#print axioms triplingAgreement_of_phaseThreeSecondCofactorIntervalCovered

end CollatzConjecture
