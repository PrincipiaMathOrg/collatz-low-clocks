import Collatz.Ledger.TriplingClockFortySevenShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

private theorem clock46Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock46PureFromLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  have h := triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h

private theorem clock46NextMixedPrice {b p v : ℕ} (hv : Odd v)
    (hcost : (20 + 2 ^ 14 * 3 ^ (p - 4)) * v ≤ b) :
    19 + 2 ^ 14 * (3 ^ (p - 4) * v) < b := by
  have hbound : 19 + 2 ^ 14 * (3 ^ (p - 4) * v) ≤ (19 + 2 ^ 14 * 3 ^ (p - 4)) * v := by
    rw [add_mul, mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  exact hbound.trans_lt ((Nat.mul_lt_mul_of_pos_right (by omega) hv.pos).trans_le hcost)

def triplingPositiveBeforePurePrice (p : ℕ) : ℕ :=
  max (2 ^ 33) (max (1048576 * triplingPositiveSmallPhaseBase 1 (2 * p - 2) + 1)
    (20 + 2 ^ 14 * 3 ^ (p - 5)))

/-- Enter the pure phase through the preceding mixed phase with a numerical last edge. -/
theorem triplingAgreement_of_mixedEntryBeforePure {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b p v : ℕ} (hpmin : 9 ≤ p) (hv : Odd v) (hunit : v % 3 ≠ 0)
    (hbudget : triplingPositiveBeforePurePrice p * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 ^ p * v) := by
  have hindex : triplingPositiveLandingPhaseIndex 2 (p + 1) = 2 * p - 1 := by
    simp [triplingPositiveLandingPhaseIndex]; omega
  have hmin : 2 ^ 33 ≤ triplingPositiveBeforePurePrice p := le_max_left _ _
  have hcoef : 1048576 * triplingPositiveSmallPhaseBase 1
      (triplingPositiveLandingPhaseIndex 2 (p + 1) - 1) < triplingPositiveBeforePurePrice p := by
    rw [hindex, show 2 * p - 1 - 1 = 2 * p - 2 by omega]
    exact (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hstart := triplingAgreement_of_pricedPositiveLanding hp hW hv hunit (Or.inr rfl)
    (by rw [hindex]; omega) hmin hcoef hbudget hbelow
  have hcost : (20 + 2 ^ 14 * 3 ^ ((p - 1) - 4)) * v ≤ b := by
    rw [show p - 1 - 4 = p - 5 by omega]
    exact (Nat.mul_le_mul_right v ((le_max_right _ _).trans (le_max_right _ _))).trans hbudget
  have hlast := triplingPositive_nextFromMixedOfPrice hp hW (i := p - 1) (by omega) hv
    (clock46NextMixedPrice hv hcost) hbelow
  rw [show p - 1 + 1 = p by omega] at hlast
  simp only [triplingMixedPhaseLabel, ite_false, one_ne_zero,
    show p - 1 + 2 = p + 1 by omega] at hlast
  exact hstart.trans hlast

/-- The affine proxy joins pure to mixed below index 13 as well, when
the actual helper is admissible and strictly cheaper. -/
theorem triplingPositive_mixedEndpoint_ofBudgetedProxy {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b i v : ℕ} (hi : 9 ≤ i) (hv : Odd v)
    (hmod : triplingPositiveMixedProxy i v % 9 = 1)
    (hcost : W (triplingPositiveMixedProxy i v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ i * v) ↔ P (2 + 3 ^ (i + 2) * v) := by
  let q := 3 ^ (i - 9) * v
  let c := triplingPositiveMixedProxy i v
  have hc : c = 172 + 2 ^ 24 * q := rfl
  have hcpos : 0 < c := by rw [hc]; omega
  have hl : shortcutStep^[24] c = 1 + 3 ^ (i + 1) * v := by
    rw [hc, shortcutIterate_add_pow, show shortcutStep^[24] 172 = 1 by decide,
      show shortcutSlope 24 172 = 3 ^ 10 by decide]
    rw [show i + 1 = 10 + (i - 9) by omega, pow_add]
    simp only [q, mul_assoc]
  have hq : 9 * c - 1 = 1547 + 2 ^ 24 * (9 * q) := by rw [hc]; omega
  have hr : shortcutStep^[24] (9 * c - 1) = 2 + 3 ^ (i + 2) * v := by
    rw [hq, shortcutIterate_add_pow, show shortcutStep^[24] 1547 = 2 by decide,
      show shortcutSlope 24 1547 = 3 ^ 9 by decide]
    rw [show i + 2 = 11 + (i - 9) by omega, pow_add]
    dsimp [q]
    ring
  have hlast := clock46PureFromLanding hp (E := i + 1) (by omega) hv
  rw [Nat.add_sub_cancel] at hlast
  exact hlast.symm.trans ((clock46Label hp hl).symm.trans
    ((hbelow c hcpos hmod hcost).trans (clock46Label hp hr)))

private theorem clock46RankLower {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (b : ℕ) :
    b ≤ W b := (extendedTriplingWeight_ge _).trans (hW.1 _)

/-- A residue modulo 243 certifies the numerical proxy price when it
excludes the two ternary charges. -/
theorem triplingPositive_mixedEndpoint_ofProxyResidue {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b i v : ℕ} (hi : 9 ≤ i) (hv : Odd v)
    (hmod : triplingPositiveMixedProxy i v % 9 = 1)
    (h1 : triplingPositiveMixedProxy i v % 243 ≠ 1)
    (h17 : triplingPositiveMixedProxy i v % 243 ≠ 226)
    (hcost : triplingPositiveMixedProxy i v < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ i * v) ↔ P (2 + 3 ^ (i + 2) * v) := by
  let c := triplingPositiveMixedProxy i v
  have h16 : c % 16 = 12 := by dsimp [c, triplingPositiveMixedProxy]; omega
  have avoid16 (m r : ℕ) (hm : 16 ∣ m) (hr : r % 16 ≠ 12) : c % m ≠ r := by
    intro h
    apply hr
    rw [← h, Nat.mod_mod_of_dvd c hm, h16]
  have avoid243 (r : ℕ) (hr : c % 243 ≠ r % 243) : c % 4782969 ≠ r := by
    intro h
    apply hr
    rw [← h, Nat.mod_mod_of_dvd c (by decide : 243 ∣ 4782969)]
  have h4 : c % 4 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16), h16]; decide
  have hbase : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, avoid16 8192 2031 (by decide) (by decide),
      show c % 16 ≠ 1 by omega, avoid243 1 h1, avoid243 4782952 h17,
      avoid16 1099511627776 1099511627759 (by decide) (by decide),
      avoid16 1099511627776 1099511627768 (by decide) (by decide),
      avoid16 1099511627776 1099511627775 (by decide) (by decide),
      avoid16 1099511627776 0 (by decide) (by decide), ite_false, one_mul]
  have hprice := hW.2.2 c hbase (Or.inl h4) (avoid16 262144 194543 (by decide) (by decide))
  exact triplingPositive_mixedEndpoint_ofBudgetedProxy hp hi hv hmod
    (hprice.trans_lt (hcost.trans_le (clock46RankLower hW b))) hbelow

private theorem clock46MixedTwelve {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hunit : v % 3 ≠ 0) (hres : v % 9 = 5) (hbudget : (10 * 2 ^ 33) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 3 ^ 14 * v) := by
  have hstart := triplingAgreement_of_mixedEntryBeforePure hp hW (p := 10) (by decide) hv hunit
    ((Nat.mul_le_mul_right v (by decide : triplingPositiveBeforePurePrice 10 ≤ 10 * 2 ^ 33)).trans hbudget)
    hbelow
  have htwo : triplingPositiveTwoIndexBase 10 v < b := by
    have hl : triplingPositiveTwoIndexBase 10 v ≤ triplingPositiveTwoIndexBase 10 1 * v := by
      unfold triplingPositiveTwoIndexBase
      rw [mul_one, add_mul, mul_assoc]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
    exact hl.trans_lt ((Nat.mul_lt_mul_of_pos_right (by decide) hv.pos).trans_le hbudget)
  have hbridge := triplingPositive_twoIndexBridge_of_modNine hp hW (i := 10) (by decide) (by decide)
    hv (by rw [hres]; decide) (by rw [hres]; decide) htwo hbelow
  let c := triplingPositiveMixedProxy 12 v
  have hc : c = 172 + 452984832 * v := by
    dsimp only [c, triplingPositiveMixedProxy]
    rw [← mul_assoc, show (2 : ℕ) ^ 24 * 3 ^ (12 - 9) = 452984832 by decide]
  have hres243 : c % 243 = 64 := by rw [hc]; omega
  have hmod : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 243), hres243]
  have hcost : c < b := by
    have hle : c ≤ (172 + 452984832) * v := by
      rw [hc, add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
    exact hle.trans_lt ((Nat.mul_lt_mul_of_pos_right (by decide) hv.pos).trans_le hbudget)
  exact hstart.trans (hbridge.trans (triplingPositive_mixedEndpoint_ofProxyResidue hp hW
    (i := 12) (by decide) hv hmod (by change c % 243 ≠ 1; rw [hres243]; decide)
    (by change c % 243 ≠ 226; rw [hres243]; decide) hcost hbelow))

private def clock46NineFamily : TriplingAffineCofactorFamily := ⟨486, 311, 2 ^ 30, 1, 0, 9, 0⟩

private theorem clock46NineChecked :
    (⟨0, 0, [⟨1910790, 12, 0, 4, true, 1, 12, true⟩,
      ⟨15287940, 15, 0, 4, false, 12, 15, true⟩], (15, 1)⟩ :
      TriplingAffineCofactorChart).checked clock46NineFamily = true := by decide

private theorem clock46FromNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z : ℕ} (hv : Odd v) (hres : v % 486 = 311) (hz : 4 ≤ z)
    (hentry : 2 ^ 30 * v ≤ b)
    (hcap : 1048576 * triplingPositiveSmallPhaseBase 1 (z - 1) * v < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) := by
  have hnine : P v ↔ P (9 * v) := by
    simpa only [clock46NineFamily, add_zero, one_mul] using triplingAgreement_of_affineCofactorChart
      hp hW clock46NineChecked hres (Nat.mod_one _).symm hentry hbelow
  by_cases h4 : z = 4
  · rw [h4]
    exact hnine
  have hbase : triplingPositiveSmallPhaseBase v (z - 1) ≤
      triplingPositiveSmallPhaseBase 1 (z - 1) * v := by
    unfold triplingPositiveSmallPhaseBase
    rw [mul_one, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hv.pos le_rfl
  have hlast : 1048576 * triplingPositiveSmallPhaseBase v (z - 1) < W b := by
    exact (Nat.mul_le_mul_left _ hbase).trans_lt (by rw [← mul_assoc]; exact hcap.trans_le (clock46RankLower hW b))
  have hn := triplingPositive_smallPhaseCapWindow hp hW.2.1 hv (a := 4) (z := z)
    (by decide) (by omega) hlast hbelow
  exact hnine.trans hn

private def clock46LateBudget : EarlySignedAffine := ⟨2 ^ 25 * 10031, 2 ^ 25 * 13122⟩
private def clock46LateStart : EarlySignedAffine := ⟨10031, 13122⟩
private def clock46LateFraction (R : ℕ) : EarlySignedAffine := ⟨(R + 10031) / 3, 4374⟩

private theorem clock46PlusTenChecked :
    earlySignedCheck clock46LateBudget (clock46LateFraction 10) 0 (12, 1) clock46LateStart
      [⟨2282580, 12, 0, 4, true, 1, 12, true⟩] = true := by decide

private theorem clock46PlusOneChecked :
    earlySignedCheck clock46LateBudget (clock46LateFraction 1) 0 (11, 1) clock46LateStart
      [⟨18260802, 15, 0, 4, true, 1, 15, true⟩,
       ⟨1141380, 11, 0, 2, true, 15, 11, true⟩] = true := by decide

private def clock46PlusEightFamily : TriplingAffineCofactorFamily := ⟨13122, 10031, 2 ^ 25, 1, 0, 1, 8⟩

private theorem clock46PlusEightChecked :
    (⟨0, 0, [⟨2282580, 12, 0, 4, true, 1, 12, true⟩,
      ⟨2284038, 12, 0, 4, true, 12, 12, true⟩], (12, 1)⟩ :
      TriplingAffineCofactorChart).checked clock46PlusEightFamily = true := by decide

private theorem clock46FractionComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {R b v : ℕ} {finish : ℕ × ℕ} {path : List EarlySignedStep}
    (hchecked : earlySignedCheck clock46LateBudget (clock46LateFraction R) 0 finish clock46LateStart path = true)
    (hr : v % 13122 = 10031) (hbudget : 2 ^ 25 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P ((R + v) / 3) := by
  let j := v / 13122
  have hv : v = 10031 + 13122 * j := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hraw : clock46LateBudget.value j ≤ b := by
    change 2 ^ 25 * 10031 + (2 ^ 25 * 13122) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hbudget
  have hcmp := earlySignedCheck_sound hp hW hchecked j hraw hbelow
  change P (10031 + 13122 * j) ↔ P ((R + 10031) / 3 + 4374 * j) at hcmp
  rwa [← hv, show (R + 10031) / 3 + 4374 * j = (R + v) / 3 by rw [hv]; omega] at hcmp

def triplingClockFortySixShallowOffset (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 10 else
    if D = 23 ∨ D = 24 then 1 else
      if D = 25 then 8 else 1 + (46 - triplingUpperHalvingClock D) % 2

def triplingClockFortySixShallowExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25 then 0 else
    triplingUpperHalvingExcess D + (46 - triplingUpperHalvingClock D + 1) / 2

private def clock46DenominatorExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 then 1 else 0

def triplingClockFortySixShallowDivisor (D : ℕ) : ℕ := 3 ^ clock46DenominatorExponent D

private def clock46Index (D : ℕ) : ℕ :=
  triplingPositiveLandingPhaseIndex (triplingClockFortySixShallowOffset D)
    (triplingClockFortySixShallowExponent D)

private def clock46WindowPrice (D entry : ℕ) : ℕ :=
  max entry (1048576 * triplingPositiveSmallPhaseBase 1 (clock46Index D - 1) + 1)

def triplingClockFortySixShallowPrice (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25 then 2 ^ 25 else
    if D = 10 then 10 * 2 ^ 33 else
      if D = 14 then triplingPositiveBeforePurePrice 9 else
        if D = 18 ∨ D = 19 ∨ D = 22 then clock46WindowPrice D (2 ^ 30) else
          if D ≤ 9 then triplingPositiveLightEntryPrice (clock46Index D / 2) else
            clock46WindowPrice D (2 ^ 33)

private theorem clock46Reference : ∀ D : Fin 26, 2 ≤ D.val →
    clock46DenominatorExponent D.val ≤ D.val ∧
    TriplingScaledClockReplay D.val 46 (clock46DenominatorExponent D.val)
      (triplingClockFortySixShallowExponent D.val) (triplingClockFortySixShallowOffset D.val) 1 := by decide

theorem triplingClockFortySixShallowLanding {D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 46 * v) :
    shortcutStep^[46] u = (triplingClockFortySixShallowOffset D +
      3 ^ triplingClockFortySixShallowExponent D * v) / triplingClockFortySixShallowDivisor D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (46 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock46Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [triplingClockFortySixShallowDivisor, ← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock46BudgetCheck : ∀ D : Fin 26, 2 ≤ D.val →
    3 ^ D.val * triplingClockFortySixShallowPrice D.val ≤ 2 ^ (D.val - 3 + 46) := by decide

private theorem clock46ShallowPrice {d D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 46 * v) :
    triplingClockFortySixShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock46BudgetCheck ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 46 ≤ d + 46))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 46) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock46HighPhases : ∀ D : Fin 10, 2 ≤ D.val →
    triplingClockFortySixShallowOffset D.val = 2 ∧
    13 ≤ triplingClockFortySixShallowExponent D.val - 2 := by decide

private theorem clock46MiddlePhases : ∀ D : Fin 26,
    11 ≤ D.val → D.val ≤ 17 → D.val ≠ 14 →
    (triplingClockFortySixShallowOffset D.val = 1 ∨ triplingClockFortySixShallowOffset D.val = 2) ∧
    4 ≤ clock46Index D.val := by decide

private theorem clock46NineCases {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hv : Odd v) (hr : v % 486 = 311) (hc : D = 18 ∨ D = 19 ∨ D = 22)
    (hprice : clock46WindowPrice D (2 ^ 30) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingClockFortySixShallowOffset D + 3 ^ triplingClockFortySixShallowExponent D * v) := by
  have hindex : 4 ≤ clock46Index D := by rcases hc with rfl | rfl | rfl <;> decide
  have hentry : 2 ^ 30 * v ≤ b := (Nat.mul_le_mul_right v (le_max_left _ _)).trans hprice
  have hcap : 1048576 * triplingPositiveSmallPhaseBase 1 (clock46Index D - 1) * v < b :=
    (Nat.mul_lt_mul_of_pos_right ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hv.pos).trans_le hprice
  have hwin := clock46FromNine hp hW hv hr hindex hentry hcap hbelow
  rcases hc with rfl | rfl | rfl
  · exact hwin
  · exact hwin.trans (clock46PureFromLanding hp (E := 7) (by decide) hv).symm
  · exact hwin.trans (clock46PureFromLanding hp (E := 3) (by decide) hv).symm

private theorem clock46Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hres : v % 9 = 5)
    (hshort : 18 ≤ D → v % 486 = 311) (hwide : 20 ≤ D → v % 13122 = 10031)
    (hbudget : triplingClockFortySixShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((triplingClockFortySixShallowOffset D + 3 ^ triplingClockFortySixShallowExponent D * v) /
      triplingClockFortySixShallowDivisor D) := by
  by_cases hlate : D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25
  · have hprice : 2 ^ 25 * v ≤ b := by
      simpa only [triplingClockFortySixShallowPrice, ite_eq_left hlate] using hbudget
    have hres' := hwide (by omega)
    have ht := clock46FractionComparison hp hW clock46PlusTenChecked hres' hprice hbelow
    have hone := clock46FractionComparison hp hW clock46PlusOneChecked hres' hprice hbelow
    have he : P v ↔ P (8 + v) := by
      simpa only [clock46PlusEightFamily, one_mul, add_zero, Nat.add_comm] using
        triplingAgreement_of_affineCofactorChart hp hW clock46PlusEightChecked
          hres' (Nat.mod_one _).symm hprice hbelow
    rcases hlate with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [triplingClockFortySixShallowOffset, triplingClockFortySixShallowExponent,
        triplingClockFortySixShallowDivisor, clock46DenominatorExponent] <;> assumption
  have hnd : ¬ (D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24) := by tauto
  simp only [triplingClockFortySixShallowDivisor, clock46DenominatorExponent, ite_eq_right hnd,
    pow_zero, Nat.div_one]
  have hunit : v % 3 ≠ 0 := by rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 9), hres]; decide
  by_cases h10 : D = 10
  · subst D
    exact clock46MixedTwelve hp hW hv hunit hres hbudget hbelow
  by_cases h14 : D = 14
  · subst D
    exact (triplingAgreement_of_mixedEntryBeforePure hp hW (p := 9) (by decide) hv hunit hbudget hbelow).trans
      (clock46PureFromLanding hp (E := 10) (by decide) hv).symm
  by_cases hnine : D = 18 ∨ D = 19 ∨ D = 22
  · have hprice : clock46WindowPrice D (2 ^ 30) * v ≤ b := by
      simpa only [triplingClockFortySixShallowPrice, ite_eq_right hlate, ite_eq_right h10,
        ite_eq_right h14, ite_eq_left hnine] using hbudget
    exact clock46NineCases hp hW hv (hshort (by omega)) hnine hprice hbelow
  by_cases hhigh : D ≤ 9
  · obtain ⟨hR, hE⟩ := clock46HighPhases ⟨D, by omega⟩ hlo
    change triplingClockFortySixShallowOffset D = 2 at hR
    change 13 ≤ triplingClockFortySixShallowExponent D - 2 at hE
    let E := triplingClockFortySixShallowExponent D
    have hi : clock46Index D / 2 = E - 2 := by
      simp only [clock46Index, triplingPositiveLandingPhaseIndex, hR, ite_false, E,
        show (2 : ℕ) ≠ 1 by decide]
      omega
    have hprice : triplingPositiveLightEntryPrice (E - 2) * v ≤ b := by
      rw [← hi]
      simpa only [triplingClockFortySixShallowPrice, ite_eq_right hlate, ite_eq_right h10,
        ite_eq_right h14, ite_eq_right hnine, ite_eq_left hhigh] using hbudget
    have hentry := triplingAgreement_of_lightPositiveEntry_of_bridges hp hW hv hunit (by decide : 1 ≤ 1)
      (fun _ hlo hhi hc => triplingPositive_twoIndexBridge_of_modNine hp hW hlo hhi hv
        (by rw [hres]; decide) (by rw [hres]; decide) hc hbelow)
      (Or.inl hE) hprice hbelow
    rw [hR]
    have heq : triplingClockFortySixShallowExponent D - 2 + 2 =
        triplingClockFortySixShallowExponent D := by omega
    simpa only [triplingMixedPhaseLabel, one_ne_zero, ite_false, heq] using hentry
  have h11 : 11 ≤ D := by omega
  have h17 : D ≤ 17 := by omega
  obtain ⟨hR, hindex⟩ := clock46MiddlePhases ⟨D, by omega⟩ h11 h17 h14
  have hprice : clock46WindowPrice D (2 ^ 33) * v ≤ b := by
    simpa only [triplingClockFortySixShallowPrice, ite_eq_right hlate, ite_eq_right h10,
      ite_eq_right h14, ite_eq_right hnine, ite_eq_right hhigh] using hbudget
  exact triplingAgreement_of_pricedPositiveLanding hp hW hv hunit hR hindex
    (le_max_left _ _) ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hprice hbelow

theorem triplingAgreement_of_clockFortySixShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 46 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 46 * v by positivity)) hshape
  have hr : v % 18 = 5 :=
    triplingUpperCofactorResidue (m := 2) (r := 5) hDlo (by decide) hshape hv (by decide)
  have hres : v % 9 = 5 := by rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), hr]
  have hshort (h : 18 ≤ D) : v % 486 = 311 :=
    triplingUpperCofactorResidue (m := 5) (r := 311) (by omega) (by decide) hshape hv (by decide)
  have hwide (h : 20 ≤ D) : v % 13122 = 10031 :=
    triplingUpperCofactorResidue (m := 8) (r := 10031) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock46Label hp (shortcutFork_halvings d u)).trans
    (clock46Label hp (triplingClockFortySixShallowLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 46) hphase hshape
  have hcmp := clock46Comparison hp hW hDlo hDhi hv hres hshort hwide
    (clock46ShallowPrice hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingAgreement_of_mixedEntryBeforePure
#print axioms triplingPositive_mixedEndpoint_ofProxyResidue
#print axioms triplingClockFortySixShallowLanding
#print axioms triplingAgreement_of_clockFortySixShallow

end CollatzConjecture
