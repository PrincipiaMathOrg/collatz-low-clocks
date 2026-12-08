import Collatz.Ledger.TriplingResonantPhaseThreePairedRuns

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000

private theorem blockedMixed_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem blockedMixed_affine (n a u x v s k : ℕ) (hs : 2 ^ n * u = s)
    (ha : shortcutStep^[n] a = x) (hv : shortcutSlope n a * u = v) :
    shortcutStep^[n] (a + s * k) = x + v * k := by
  rw [← hs, mul_assoc, shortcutIterate_add_pow, ha, ← mul_assoc, hv]

/-- A paid entry changes the blocked upper phase into a factor-three pair. -/
theorem triplingAgreement_iff_blockedMixedLift {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b k : ℕ}
    (hprice : W (19 + 288 * k) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    (P (14 + 216 * k) ↔ P (9 * (14 + 216 * k) - 1)) ↔
      (P (16 + 243 * k) ↔ P (3 * (16 + 243 * k) - 1)) := by
  have hL := blockedMixed_affine 2 14 54 11 162 216 k (by decide) (by decide) (by decide)
  have hC := blockedMixed_affine 4 19 18 11 162 288 k (by decide) (by decide) (by decide)
  have hCQ := blockedMixed_affine 5 170 81 16 243 2592 k (by decide) (by decide) (by decide)
  have hR := blockedMixed_affine 3 125 243 47 729 1944 k (by decide) (by decide) (by decide)
  rw [show 170 + 2592 * k = 9 * (19 + 288 * k) - 1 by omega] at hCQ
  rw [show 125 + 1944 * k = 9 * (14 + 216 * k) - 1 by omega,
    show 47 + 729 * k = 3 * (16 + 243 * k) - 1 by omega] at hR
  have hpaid := hbelow (19 + 288 * k) (by omega) (by omega) hprice
  exact iff_congr ((blockedMixed_label hp hL).trans ((blockedMixed_label hp hC).symm.trans
    (hpaid.trans (blockedMixed_label hp hCQ)))) (blockedMixed_label hp hR)

/-- The factor-three comparison shrinks around one, preserving its two
labels after each certified pair of shortcut steps. -/
theorem triplingAgreement_iff_threeMinusOneShrink {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (r m : ℕ) :
    (P (1 + 4 ^ r * m) ↔ P (3 * (1 + 4 ^ r * m) - 1)) ↔
      (P (1 + 3 ^ r * m) ↔ P (3 * (1 + 3 ^ r * m) - 1)) := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    let v := 4 ^ r * m
    have hL : shortcutStep^[2] (1 + 4 ^ (r + 1) * m) = 1 + 4 ^ r * (3 * m) := by
      rw [show 1 + 4 ^ (r + 1) * m = 1 + 2 ^ 2 * v by dsimp [v]; rw [pow_succ]; ring,
        shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
        show shortcutSlope 2 1 = 3 by decide]
      dsimp [v]
      ring
    have hR : shortcutStep^[2] (3 * (1 + 4 ^ (r + 1) * m) - 1) = 3 * (1 + 4 ^ r * (3 * m)) - 1 := by
      rw [show 3 * (1 + 4 ^ (r + 1) * m) - 1 = 2 + 2 ^ 2 * (3 * v) by
        rw [pow_succ]; dsimp [v]; have h : 3 * (1 + 4 ^ r * 4 * m) = 3 + 4 * (3 * (4 ^ r * m)) := by ring
        rw [h]; omega,
        shortcutIterate_add_pow, show shortcutStep^[2] 2 = 2 by decide,
        show shortcutSlope 2 2 = 3 by decide]
      have h : 3 * (1 + 4 ^ r * (3 * m)) = 3 + 3 * (3 * v) := by dsimp [v]; ring
      rw [h]
      omega
    have hnext := ih (3 * m)
    rw [show 3 ^ r * (3 * m) = 3 ^ (r + 1) * m by rw [pow_succ]; ring] at hnext
    exact (iff_congr (blockedMixed_label hp hL) (blockedMixed_label hp hR)).trans hnext

theorem triplingAgreement_of_threeMinusOneInterval {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b y : ℕ} (hy : 0 < y) (hprice : 64 * (2 * y - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P y ↔ P (3 * y - 1) := by
  have hle : y ≤ 2 * y - 1 := by omega
  have hl := TriplingInitialInterval64.initial_interval hp hW hbelow hy
    ((Nat.mul_le_mul_left 64 hle).trans_lt hprice)
  have hr := TriplingInitialInterval64.initial_interval hp hW hbelow (hy.trans_le hle) hprice
  exact hl.trans (hr.symm.trans (blockedMixed_label hp (adaptive_odd_shift 1 y hy)))

theorem triplingAgreement_of_threeMinusOneFree {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {j H w : ℕ}
    (hfactor : 3 * j + 3 = 2 ^ H * w) (hw : Odd w) (hphase : (3 ^ H * w) % 4 = 3) :
    P (4 * j + 3) ↔ P (3 * (4 * j + 3) - 1) := by
  let v := 3 * j + 2
  change v + 1 = 2 ^ H * w at hfactor
  have hL := blockedMixed_affine 2 3 1 8 9 4 j (by decide) (by decide) (by decide)
  have hR := blockedMixed_affine 2 8 3 2 3 12 j (by decide) (by decide) (by decide)
  rw [show 3 + 4 * j = 4 * j + 3 by ring, show 8 + 9 * j = 3 * v + 2 by dsimp [v]; ring] at hL
  rw [show 8 + 12 * j = 3 * (4 * j + 3) - 1 by omega, show 2 + 3 * j = v by dsimp [v]; ring] at hR
  have hodd := blockedMixed_affine 1 1 1 2 3 2 v (by decide) (by decide) (by decide)
  rw [show 1 + 2 * v = 2 * v + 1 by ring, show 2 + 3 * v = 3 * v + 2 by ring] at hodd
  have hv : v = 2 ^ H * w - 1 := by omega
  have hv2 : 2 * v + 1 = 2 ^ (H + 1) * w - 1 := by
    rw [pow_succ, show (2 ^ H * 2) * w = 2 * (2 ^ H * w) by ring, ← hfactor]
    omega
  have hsmall := blockedMixed_label hp (adaptive_odd_shift H w hw.pos)
  have hlarge := blockedMixed_label hp (adaptive_odd_shift (H + 1) w hw.pos)
  rw [← hv] at hsmall
  rw [← hv2, show 3 ^ (H + 1) * w = 3 * (3 ^ H * w) by rw [pow_succ]; ring] at hlarge
  exact (blockedMixed_label hp hL).trans ((blockedMixed_label hp hodd).symm.trans
    (hlarge.trans ((adaptive_free_phase hp hphase).symm.trans (hsmall.symm.trans (blockedMixed_label hp hR).symm))))

theorem triplingAgreement_iff_threeMinusOneEven {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {x : ℕ} (hx : 0 < x) :
    (P (2 * x) ↔ P (3 * (2 * x) - 1)) ↔ (P x ↔ P (9 * x - 1)) := by
  have hl : shortcutStep^[1] (2 * x) = x := shortcutFork_halvings 1 x
  have hr := adaptive_odd_shift 1 (3 * x) (by positivity : 0 < 3 * x)
  rw [show 2 ^ 1 * (3 * x) = 3 * (2 * x) by ring,
    show 3 ^ 1 * (3 * x) = 9 * x by ring] at hr
  exact iff_congr (blockedMixed_label hp hl) (blockedMixed_label hp hr)

theorem triplingBlockedMixed_nextIndex_lt {k r m k' : ℕ}
    (hshape : 16 + 243 * k = 1 + 4 ^ r * m)
    (hnext : 1 + 3 ^ r * m = 2 * (14 + 216 * k')) : k' < k := by
  have hpow : (3 : ℕ) ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide) _
  have h := Nat.mul_le_mul_right m hpow
  omega

/-- A finite proof certificate with an unrestricted number of decreasing
returns. Each paid entry and interval uses the same outer allowance. -/
inductive TriplingBlockedMixedChain (paid : ℕ → Prop) (allowance : ℕ) : ℕ → Prop where
  | interval {k r m : ℕ} (hpay : paid k) (hshape : 16 + 243 * k = 1 + 4 ^ r * m)
      (hprice : 64 * (2 * (1 + 3 ^ r * m) - 1) < allowance) : TriplingBlockedMixedChain paid allowance k
  | free {k r m j H w : ℕ} (hpay : paid k) (hshape : 16 + 243 * k = 1 + 4 ^ r * m)
      (hexit : 1 + 3 ^ r * m = 4 * j + 3) (hfactor : 3 * j + 3 = 2 ^ H * w)
      (hw : Odd w) (hphase : (3 ^ H * w) % 4 = 3) : TriplingBlockedMixedChain paid allowance k
  | next {k r m k' : ℕ} (hpay : paid k) (hshape : 16 + 243 * k = 1 + 4 ^ r * m)
      (hnext : 1 + 3 ^ r * m = 2 * (14 + 216 * k'))
      (hchain : TriplingBlockedMixedChain paid allowance k') : TriplingBlockedMixedChain paid allowance k

private theorem blockedMixed_terminal {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b k r m : ℕ}
    (hprice : W (19 + 288 * k) < W b) (hshape : 16 + 243 * k = 1 + 4 ^ r * m)
    (hbelow : TriplingAgreementBelowWith W P b) :
    (P (14 + 216 * k) ↔ P (9 * (14 + 216 * k) - 1)) ↔
      (P (1 + 3 ^ r * m) ↔ P (3 * (1 + 3 ^ r * m) - 1)) := by
  have h := triplingAgreement_iff_threeMinusOneShrink hp r m
  rw [← hshape] at h
  exact (triplingAgreement_iff_blockedMixedLift hp hprice hbelow).trans h

theorem triplingAgreement_of_blockedMixedChain {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {paid : ℕ → Prop} {allowance b k : ℕ} (hallowance : allowance ≤ W b)
    (hpay : ∀ j, paid j → W (19 + 288 * j) < W b)
    (hchain : TriplingBlockedMixedChain paid allowance k) (hbelow : TriplingAgreementBelowWith W P b) :
    P (14 + 216 * k) ↔ P (9 * (14 + 216 * k) - 1) := by
  induction hchain with
  | interval hs hshape hprice =>
    exact (blockedMixed_terminal hp (hpay _ hs) hshape hbelow).mpr
      (triplingAgreement_of_threeMinusOneInterval hp hW (by positivity) (hprice.trans_le hallowance) hbelow)
  | free hs hshape hexit hfactor hw hphase =>
    apply (blockedMixed_terminal hp (hpay _ hs) hshape hbelow).mpr
    rw [hexit]
    exact triplingAgreement_of_threeMinusOneFree hp hfactor hw hphase
  | next hs hshape hnext _ ih =>
    apply (blockedMixed_terminal hp (hpay _ hs) hshape hbelow).mpr
    rw [hnext]
    exact (triplingAgreement_iff_threeMinusOneEven hp (by positivity)).mpr ih

def TriplingBlockedMixedHelperFits (b k : ℕ) : Prop :=
  19 + 288 * k < b ∧ (19 + 288 * k) % 4782969 ≠ 1 ∧ (19 + 288 * k) % 4782969 ≠ 4782952

theorem triplingBlockedMixedHelperFits_price {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b k : ℕ} (h : TriplingBlockedMixedHelperFits b k) : W (19 + 288 * k) < W b := by
  let c := 19 + 288 * k
  obtain ⟨hcost, h1, h17⟩ := h
  change c < b at hcost
  change c % 4782969 ≠ 1 at h1
  change c % 4782969 ≠ 4782952 at h17
  have h8 : c % 8 = 3 := by dsimp [c]; omega
  have avoid {m a : ℕ} (hm : 8 ∣ m) (ha : a % 8 ≠ 3) : c % m ≠ a := by
    intro he
    apply ha
    rw [← he, Nat.mod_mod_of_dvd c hm, h8]
  have he : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h1, h17, ite_false, one_mul,
      avoid (m := 16) (a := 1) (by decide) (by decide),
      avoid (m := 8192) (a := 2031) (by decide) (by decide),
      avoid (m := 1099511627776) (a := 1099511627759) (by decide) (by decide),
      avoid (m := 1099511627776) (a := 1099511627768) (by decide) (by decide),
      avoid (m := 1099511627776) (a := 1099511627775) (by decide) (by decide),
      avoid (m := 1099511627776) (a := 0) (by decide) (by decide)]
  have hlight := hW.2.2 c he (Or.inl (by omega)) (avoid (m := 262144) (a := 194543) (by decide) (by decide))
  exact hlight.trans_lt (hcost.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _)))

def TriplingPhaseThreeBlockedMixedCovered (b : ℕ) : Prop :=
  ∃ d L q k : ℕ, (d = 0 ∨ d = 1) ∧ Odd q ∧ b = 2 ^ d * (3 + 32 * (2 ^ (2 * L + 2) * q)) ∧
    triplingPhaseThreeEvenCoordinate L q = 14 + 216 * k ∧
    TriplingBlockedMixedChain (TriplingBlockedMixedHelperFits b) b k

theorem triplingAgreement_of_phaseThreeBlockedMixedCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingPhaseThreeBlockedMixedCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, L, q, k, hd, hq, rfl, hx, hchain⟩ := h
  have h := triplingAgreement_of_blockedMixedChain hp hW ((extendedTriplingWeight_ge _).trans (hW.1 _))
    (fun _ => triplingBlockedMixedHelperFits_price hW) hchain hbelow
  rw [← hx] at h
  exact (triplingAgreement_iff_phaseThreeEvenPrecision hp hd hq).mpr h

#print axioms triplingAgreement_iff_blockedMixedLift
#print axioms triplingAgreement_iff_threeMinusOneShrink
#print axioms triplingAgreement_of_threeMinusOneInterval
#print axioms triplingAgreement_of_threeMinusOneFree
#print axioms triplingBlockedMixed_nextIndex_lt
#print axioms triplingAgreement_of_blockedMixedChain
#print axioms triplingAgreement_of_phaseThreeBlockedMixedCovered

end CollatzConjecture
