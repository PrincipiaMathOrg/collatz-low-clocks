import Collatz.Ledger.TriplingChargedMinusOneReturn

namespace CollatzConjecture

open Function

/-- The two shallow proof branches that use the extra charge. -/
def TriplingShallowPriceReserved (b : ℕ) : Prop := 2199023255552 ∣ 9 * b + 15 ∨ b % 4608 = 505

/-- Retain the maximal compatible rank except where the extra shallow charge is unused. -/
noncomputable def triplingSelectiveRaisedWeight (b : ℕ) : ℕ := by
  classical
  exact if b % 512 = 57 ∧ ¬ TriplingShallowPriceReserved b
    then deepAdaptiveTriplingWeight b else triplingMaximalRaisedWeight b

theorem triplingSelectiveRaisedWeight_compatible : TriplingRaisedWeightCompatible triplingSelectiveRaisedWeight := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    unfold triplingSelectiveRaisedWeight
    split_ifs
    · exact deepAdaptiveTriplingWeight_compatible.1 b
    · exact triplingMaximalRaisedWeight_compatible.1 b
  · intro b
    unfold triplingSelectiveRaisedWeight
    split_ifs
    · exact deepAdaptiveTriplingWeight_compatible.2.1 b
    · exact triplingMaximalRaisedWeight_compatible.2.1 b
  · intro b hb hclass hreserve
    unfold triplingSelectiveRaisedWeight
    split_ifs
    · exact deepAdaptiveTriplingWeight_compatible.2.2 b hb hclass hreserve
    · exact triplingMaximalRaisedWeight_compatible.2.2 b hb hclass hreserve

theorem deepAdaptiveTriplingWeight_le_selective (b : ℕ) :
    deepAdaptiveTriplingWeight b ≤ triplingSelectiveRaisedWeight b := by
  unfold triplingSelectiveRaisedWeight
  split_ifs
  · exact le_rfl
  · exact triplingMaximalRaisedWeight_ge deepAdaptiveTriplingWeight_compatible b

theorem triplingSelectiveRaisedWeight_le_maximal (b : ℕ) :
    triplingSelectiveRaisedWeight b ≤ triplingMaximalRaisedWeight b := by
  unfold triplingSelectiveRaisedWeight
  split_ifs
  · exact triplingMaximalRaisedWeight_ge deepAdaptiveTriplingWeight_compatible b
  · exact le_rfl

private theorem shallowLong_priceReserved {b : ℕ} (hb : TriplingShallowSecondaryLong b) :
    TriplingShallowPriceReserved b := by
  obtain ⟨k, h, u, rfl, hshape, _⟩ := hb
  left
  have heq : 9 * (73 + 144 * k) + 15 = 16 * (42 + 81 * k) := by ring
  rw [heq, hshape, pow_add]
  use 2 ^ h * u
  norm_num
  ring

theorem triplingSelectiveRaisedWeight_of_reserved {b : ℕ} (hb : b % 16 = 9)
    (hr : TriplingShallowPriceReserved b) : triplingSelectiveRaisedWeight b = 1048576 * b := by
  have h4 : b % 4 = 1 := by omega
  have h512 : (3 * b + 1) % 512 ≠ 128 := by
    intro heq
    have hmod := Nat.mod_add_div (3 * b + 1) 512
    rw [heq] at hmod
    omega
  have hm : ¬ (b % 4 ≠ 1 ∨ (3 * b + 1) % 512 = 128) := by simp [h4, h512]
  simp [triplingSelectiveRaisedWeight, triplingMaximalRaisedWeight, hr, hm]

/-- The shallow adaptor needs a lower bound only at the two paid shallow branches. -/
theorem collatz_of_shallowTriplingComplementWithPriceGuards {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) (hdeep : ∀ b, deepAdaptiveTriplingWeight b ≤ W b)
    (hprice : ∀ b, b % 16 = 9 → TriplingShallowPriceReserved b → 1048576 * b ≤ W b)
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingAgreementBelowWith W ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_shallow_weighted_tripling ?_ n hn
  intro b hb hb9 _ _
  refine triplingAgreement_of_deepAdaptiveComplementWith hW hdeep hp ?_ hb hb9
  intro a ha ha9 hcovered hfree he h26 hterminal hr hsecond hdeepDiv hmerge hbelow
  by_cases hsec : TriplingShallowSecondaryFree a
  · exact triplingAgreement_of_shallowSecondaryFree hp hsec
  by_cases hlong : TriplingShallowSecondaryLong a
  · have hreserved := shallowLong_priceReserved hlong
    obtain ⟨k, h, u, rfl, hshape, hu⟩ := hlong
    exact (triplingComparison_iff_shallowSecondary hp hu.pos hshape).mpr
      (triplingAgreement_of_shallowLongReturn hp hW hshape hu (hprice _ (by omega) hreserved) hbelow)
  by_cases hband : a % 4608 = 505
  · exact triplingAgreement_of_shallowEvenBandOfMod4608 hW hp hband
      (hprice _ (by omega) (Or.inr hband)) hbelow
  exact hs a ha ha9 (by
    simp [TriplingShallowAdaptiveCovered, hcovered, hfree, he, h26, hterminal, hr,
      hsecond, hdeepDiv, hmerge, hsec, hlong, hband]) hbelow

private theorem selectivePrefixLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i x y : ℕ} (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem selectiveHelperIntegral {Z : ℕ} (hmod : Z % 81 = 8) :
    9 * ((1 + Z) / 9) = 1 + Z := by
  have hZ := Nat.mod_add_div Z 81
  rw [hmod] at hZ
  omega

private theorem selectivePositivePeriods {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j x : ℕ) : P (1 + 4 ^ j * x) ↔ P (1 + 3 ^ j * x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have hs : shortcutStep^[2] (1 + 4 * (4 ^ j * x)) = 1 + 3 * (4 ^ j * x) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, shortcutIterate_add_pow,
        show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
    rw [show 4 ^ (j + 1) * x = 4 * (4 ^ j * x) by rw [pow_succ]; ring,
      show 3 ^ (j + 1) * x = 3 ^ j * (3 * x) by rw [pow_succ]; ring]
    rw [show 3 * (4 ^ j * x) = 4 ^ j * (3 * x) by ring] at hs
    exact (selectivePrefixLabel hp hs).trans (ih (3 * x))

/-- One comparison suffices when the two positive replays have exactly matching phases. -/
theorem triplingAgreement_of_upperPrefixMatchedPositiveLanding {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b d D u g v h m z w H X K j : ℕ}
    (profile : TriplingShiftedPositiveLanding (D + m) ((2 : ℤ) ^ g * z - 3 ^ m))
    (hphase : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u) (hg : 2 ≤ g)
    (hu : 3 ^ D * u = 1 + 2 ^ g * v)
    (hrun : shortcutStep^[h] v = w) (ha : 2 ^ h * w = 3 ^ m * v + z) (hw : w = 2 ^ H * X)
    (hclock : g + h + H = profile.clock + K) (hj : j = 3 + K + 2 * profile.excess)
    (hmod : (2 ^ j * X) % 81 = 8) (hprice : W ((1 + 2 ^ j * X) / 9) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let Z := (2 : ℕ) ^ j * X
  let c := (1 + Z) / 9
  have hZ := Nat.mod_add_div Z 81
  change Z % 81 = 8 at hmod
  rw [hmod] at hZ
  have hc : 9 * c = 1 + Z := selectiveHelperIntegral hmod
  have hcpos : 0 < c := by omega
  have hc9 : c % 9 = 1 := by omega
  have huPos : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hu
    omega
  have hs := triplingUpperPrefix_shape hu ha hw
  rw [hclock] at hs
  have hlow := triplingShiftedPositive_lift profile hs
  have hL : P b ↔ P (1 + 2 ^ K * (3 ^ profile.excess * X)) := by
    rw [hb]
    exact (selectivePrefixLabel hp (shortcutFork_halvings d u)).trans (selectivePrefixLabel hp hlow)
  have hR : P (9 * b - 1) ↔ P X := by
    rw [hb]
    exact (triplingUpperHalving_upperLabel hp huPos hg hphase hu).trans
      ((selectivePrefixLabel hp hrun).trans (selectivePrefixLabel hp (hw ▸ shortcutFork_halvings H X)))
  have hliftBase : shortcutStep^[3] c = 1 + 2 ^ (K + 2 * profile.excess) * (3 ^ 0 * X) := by
    have hland : TriplingUpperHalvingLanding 2 3 0 := ⟨1, 1, by decide, by decide, by decide, by decide⟩
    apply triplingUpperHalving_lift hland
    rw [show 3 + (K + 2 * profile.excess) = j by omega]
    exact hc
  have hC : P c ↔ P (1 + 2 ^ K * (3 ^ profile.excess * X)) := by
    have hmatch := selectivePositivePeriods hp profile.excess (2 ^ K * X)
    have heq : 2 ^ (K + 2 * profile.excess) * (3 ^ 0 * X) = 4 ^ profile.excess * (2 ^ K * X) := by
      rw [pow_add, pow_mul, pow_zero, one_mul]
      ring
    rw [heq] at hliftBase
    have hr : 3 ^ profile.excess * (2 ^ K * X) = 2 ^ K * (3 ^ profile.excess * X) := by ring
    rw [hr] at hmatch
    exact (selectivePrefixLabel hp hliftBase).trans hmatch
  have hUC : P (9 * c - 1) ↔ P X := by
    rw [show 9 * c - 1 = Z by omega]
    exact selectivePrefixLabel hp (shortcutFork_halvings j X)
  exact hL.trans (hC.symm.trans ((hbelow c hcpos hc9 hprice).trans (hUC.trans hR.symm)))

private theorem selectiveAvoid {c m n r : ℕ} (hd : n ∣ m) (h : c % n ≠ r % n) : c % m ≠ r := by
  intro he
  apply h
  rw [← Nat.mod_mod_of_dvd c hd, he]

/-- This dyadic cylinder has numerical price outside the two ternary charges. -/
theorem triplingSelectiveRaisedWeight_of_helperCylinderWith {c : ℕ} (h512 : c % 512 = 57)
    (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) : triplingSelectiveRaisedWeight c = c := by
  have h16 : c % 16 = 9 := by rw [← Nat.mod_mod_of_dvd c (by decide : 16 ∣ 512), h512]
  have hrep16 := Nat.mod_add_div c 16
  rw [h16] at hrep16
  have hreserve : ¬ TriplingShallowPriceReserved c := by
    rintro (hdiv | hband)
    · obtain ⟨q, hq⟩ := (by decide : (512 : ℕ) ∣ 2199023255552).trans hdiv
      have hrep := Nat.mod_add_div c 512
      rw [h512] at hrep
      omega
    · exact selectiveAvoid (by decide : 512 ∣ 4608) (by rw [h512]; decide) hband
  have hfree : ¬ TriplingFreePhaseBase c := by
    rintro ⟨g, u, hu, _, hphase⟩
    have hs : 2 ^ g * u = 7 + 12 * (c / 16) := by omega
    cases g with
    | zero => simp only [pow_zero, one_mul] at hs hphase; omega
    | succ g =>
      rw [pow_succ, show (2 : ℕ) ^ g * 2 * u = 2 * (2 ^ g * u) by ring] at hs
      omega
  have hdeep : ¬ (274877906944 ∣ 3 * c + 1) := by
    intro hd
    obtain ⟨q, hq⟩ := (by decide : (8 : ℕ) ∣ 274877906944).trans hd
    omega
  have hav16 (m r : ℕ) (hm : 16 ∣ m) (hr : r % 16 ≠ 9) : c % m ≠ r :=
    selectiveAvoid hm (by rw [h16]; exact hr.symm)
  simp only [triplingSelectiveRaisedWeight, h512, h16, hreserve, not_false_eq_true, and_self, ite_true,
    deepAdaptiveTriplingWeight, hdeep, ite_false, adaptiveTriplingWeight, hfree,
    hav16 262144 194543 (by decide) (by decide), or_self, extendedTriplingWeight, h1, h17,
    hav16 8192 2031 (by decide) (by decide), hav16 1099511627776 1099511627759 (by decide) (by decide),
    hav16 1099511627776 1099511627768 (by decide) (by decide),
    hav16 1099511627776 1099511627775 (by decide) (by decide),
    hav16 1099511627776 0 (by decide) (by decide)]
  norm_num

theorem triplingSelectiveRaisedWeight_of_helperCylinder {c : ℕ} (h512 : c % 512 = 57)
    (h243 : c % 243 = 82) : triplingSelectiveRaisedWeight c = c :=
  triplingSelectiveRaisedWeight_of_helperCylinderWith h512
    (selectiveAvoid (by decide : 243 ∣ 4782969) (by rw [h243]; decide))
    (selectiveAvoid (by decide : 243 ∣ 4782969) (by rw [h243]; decide))

private theorem selectiveSecondaryPrefix {D a u v G H X : ℕ} (ha : 2 ≤ a)
    (hG : G = a + 1 + H) (hv : Odd v) (hu : 3 ^ D * u = 1 + 2 ^ a * v)
    (hs : 3 ^ (D + 1) * u + ((2 : ℕ) ^ a - 3) = 2 ^ G * X) :
    shortcutStep^[1] v = 2 ^ H * X ∧ 2 ^ 1 * (2 ^ H * X) = 3 ^ 1 * v + 1 := by
  have hpow : 3 ≤ (2 : ℕ) ^ a :=
    (by decide : 3 ≤ (2 : ℕ) ^ 2).trans (Nat.pow_le_pow_right (by decide) ha)
  have hL : 3 ^ (D + 1) * u + ((2 : ℕ) ^ a - 3) = 2 ^ a * (3 * v + 1) := by
    rw [pow_succ, show (3 : ℕ) ^ D * 3 * u = 3 * (3 ^ D * u) by ring, hu]
    have hexpand : (2 : ℕ) ^ a * (3 * v + 1) = 3 * (2 ^ a * v) + 2 ^ a := by ring
    omega
  have hR : (2 : ℕ) ^ G * X = 2 ^ a * (2 * (2 ^ H * X)) := by
    rw [hG, pow_add (2 : ℕ) (a + 1) H, pow_succ]
    ring
  have hstep : 3 * v + 1 = 2 * (2 ^ H * X) :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ a) (hL.symm.trans (hs.trans hR))
  constructor
  · rw [iterate_one, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv), hstep]
    simp
  · simpa only [pow_one] using hstep.symm

private theorem selectiveHelperMod512 {c j X : ℕ} (hj : 9 ≤ j) (hc : 9 * c = 1 + 2 ^ j * X) :
    c % 512 = 57 := by
  have hZ : (2 ^ j * X) % 512 = 0 := Nat.mod_eq_zero_of_dvd
    ((show (512 : ℕ) ∣ 2 ^ j from Nat.pow_dvd_pow 2 hj).trans (dvd_mul_right _ _))
  have hmod : Nat.ModEq 512 (9 * c) (9 * 57) := by
    change (9 * c) % 512 = (9 * 57) % 512
    rw [hc, Nat.add_mod, hZ]
  exact hmod.cancel_left_of_coprime (by decide : Nat.Coprime 512 9)

private theorem selectiveHelperNumericalPrice {M L A c u : ℕ}
    (hc : M * c = L * u + A) (hu : 0 < u) (hsize : L + A < M) : c < u := by
  have hprice : M * c < M * u := calc
    _ = L * u + A := hc
    _ ≤ (L + A) * u := by rw [add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hu) _
    _ < _ := Nat.mul_lt_mul_of_pos_right hsize hu
  exact Nat.lt_of_mul_lt_mul_left hprice

private theorem selectivePositiveCofactor {D a u v : ℕ} (hu : 3 ^ D * u = 1 + 2 ^ a * v) : 0 < u := by
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hu
  omega

private theorem selectiveMod81FromNine {u s : ℕ} (hs : u % 9 = s) :
    (9 * u + 5) % 81 = (9 * s + 5) % 81 := by
  have hu : u = s + 9 * (u / 9) := by simpa only [hs] using (Nat.mod_add_div u 9).symm
  have heq : 9 * u + 5 = (9 * s + 5) + 81 * (u / 9) := calc
    _ = 9 * (s + 9 * (u / 9)) + 5 := congrArg (fun n => 9 * n + 5) hu
    _ = _ := by ring
  rw [heq, Nat.add_mul_mod_self_left]

private def selectiveSecondaryNineProfile :
    TriplingShiftedPositiveLanding (9 + 1) ((2 : ℤ) ^ 3 * 1 - 3 ^ 1) :=
  ⟨23, 0, 8285187, 58321, by decide, by decide, by decide, by decide⟩

/-- Exact secondary upper runs in the ninth phase that pay for one phase-matched helper. -/
def TriplingSelectiveSecondaryNineCovered (b : ℕ) : Prop :=
  ∃ d u v G X : ℕ, (d = 6 ∨ d = 7) ∧ b = 2 ^ d * u ∧ Odd v ∧ Odd X ∧
    3 ^ 9 * u = 1 + 2 ^ 3 * v ∧ 3 ^ 10 * u + 5 = 2 ^ G * X ∧ 29 ≤ G

set_option maxHeartbeats 1200000 in
theorem triplingAgreement_of_selectiveSecondaryNineWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (hlight : ∀ c : ℕ, c % 512 = 57 → c % 243 = 82 → W c ≤ c)
    {b : ℕ} (h : TriplingSelectiveSecondaryNineCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, v, G, X, hd, hb, hv, _, hu, hGShape, hG⟩ := h
  let H := G - 4
  let K := G - 23
  let j := G - 20
  let Z := (2 : ℕ) ^ j * X
  let c := (1 + Z) / 9
  have hG4 : G = 4 + H := by dsimp [H]; omega
  have hG23 : G = 23 + K := by dsimp [K]; omega
  have hj : j = 3 + K := by dsimp [j, K]; omega
  have hmulU : 2 ^ 20 * Z = 3 ^ 10 * u + 5 := calc
    _ = 2 ^ (20 + j) * X := by simp only [Z, pow_add, mul_assoc]
    _ = _ := by rw [show 20 + j = G by dsimp [j]; omega, ← hGShape]
  have hzero81 : (3 ^ 10 * u) % 81 = 0 := Nat.mod_eq_zero_of_dvd
    ((by decide : (81 : ℕ) ∣ 3 ^ 10).trans (dvd_mul_right _ _))
  have hmod81' : Nat.ModEq 81 (2 ^ 20 * Z) (2 ^ 20 * 8) := by
    change (2 ^ 20 * Z) % 81 = (2 ^ 20 * 8) % 81
    rw [hmulU, Nat.add_mod, hzero81]
    decide
  have hmod81 : Z % 81 = 8 := hmod81'.cancel_left_of_coprime (by decide : Nat.Coprime 81 (2 ^ 20))
  have hc : 9 * c = 1 + Z := selectiveHelperIntegral hmod81
  have hcEq : 2 ^ 20 * c = 3 ^ 8 * u + 116509 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (9 : ℕ))
    calc
      _ = 2 ^ 20 * (9 * c) := by ring
      _ = 2 ^ 20 + 2 ^ 20 * Z := by rw [hc, Nat.mul_add, mul_one]
      _ = 2 ^ 20 + (3 ^ 10 * u + 5) := by rw [hmulU]
      _ = _ := by norm_num; ring
  have hc512 : c % 512 = 57 := selectiveHelperMod512 (j := j) (X := X) (by dsimp [j]; omega) hc
  have hu243 : (3 ^ 8 * u) % 243 = 0 := Nat.mod_eq_zero_of_dvd
    ((by decide : (243 : ℕ) ∣ 3 ^ 8).trans (dvd_mul_right _ _))
  have hc243' : Nat.ModEq 243 (2 ^ 20 * c) (2 ^ 20 * 82) := by
    change (2 ^ 20 * c) % 243 = (2 ^ 20 * 82) % 243
    rw [hcEq, Nat.add_mod, hu243]
    decide
  have hc243 : c % 243 = 82 := hc243'.cancel_left_of_coprime (by decide : Nat.Coprime 243 (2 ^ 20))
  have hwu : c < u := selectiveHelperNumericalPrice hcEq (selectivePositiveCofactor hu) (by decide)
  have hub : u ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hprice : W c < W b := (hlight c hc512 hc243).trans_lt
    (hwu.trans_le (hub.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  obtain ⟨hvRun, hstep⟩ := selectiveSecondaryPrefix (a := 3) (by decide) hG4 hv hu hGShape
  have hphase : 9 = d + 2 ∨ 9 = d + 3 := by rcases hd with rfl | rfl <;> decide
  exact triplingAgreement_of_upperPrefixMatchedPositiveLanding hp selectiveSecondaryNineProfile
    hphase hb (by decide) hu hvRun hstep rfl
    (show 3 + 1 + H = selectiveSecondaryNineProfile.clock + K by rw [← hG4, hG23]; rfl)
    (show j = 3 + K + 2 * selectiveSecondaryNineProfile.excess by simpa [selectiveSecondaryNineProfile] using hj)
    hmod81 hprice hbelow

theorem triplingAgreement_of_selectiveSecondaryNineCovered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (h : TriplingSelectiveSecondaryNineCovered b)
    (hbelow : TriplingAgreementBelowWith triplingSelectiveRaisedWeight P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_selectiveSecondaryNineWith hp triplingSelectiveRaisedWeight_compatible
    (fun _ h512 h243 => (triplingSelectiveRaisedWeight_of_helperCylinder h512 h243).le) h hbelow

private def selectiveSecondaryThreeProfile :
    TriplingShiftedPositiveLanding (3 + 1) ((2 : ℤ) ^ 4 * 1 - 3 ^ 1) :=
  ⟨8, 0, 3, 1, by decide, by decide, by decide, by decide⟩

/-- The two binary phases with exponent three have the same exact phase match. -/
def TriplingSelectiveSecondaryThreeCovered (b : ℕ) : Prop :=
  ∃ d u v G X : ℕ, (d = 0 ∨ d = 1) ∧ b = 2 ^ d * u ∧ Odd v ∧ Odd X ∧
    3 ^ 3 * u = 1 + 2 ^ 4 * v ∧ 3 ^ 4 * u + 13 = 2 ^ G * X ∧ 14 ≤ G

set_option maxHeartbeats 1200000 in
theorem triplingAgreement_of_selectiveSecondaryThreeWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (hlight : ∀ c : ℕ, c % 512 = 57 → (c % 81 = 46 ∨ c % 81 = 37) → W c ≤ c)
    {b : ℕ} (hb9 : b % 9 = 1) (h : TriplingSelectiveSecondaryThreeCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, v, G, X, hd, hb, hv, _, hu, hGShape, hG⟩ := h
  let j := G - 5
  let K := G - 8
  let Z := (2 : ℕ) ^ j * X
  let c := (1 + Z) / 9
  have hpref : G = 4 + 1 + j := by dsimp [j]; omega
  have hG8 : G = 8 + K := by dsimp [K]; omega
  have hj : j = 3 + K := by dsimp [j, K]; omega
  have hmulU : 2 ^ 5 * Z = 3 ^ 4 * u + 13 := calc
    _ = 2 ^ (5 + j) * X := by simp only [Z, pow_add, mul_assoc]
    _ = _ := by rw [← hpref, ← hGShape]
  have hzero81 : (3 ^ 4 * u) % 81 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right 81 u)
  have hmod81' : Nat.ModEq 81 (2 ^ 5 * Z) (2 ^ 5 * 8) := by
    change (2 ^ 5 * Z) % 81 = (2 ^ 5 * 8) % 81
    rw [hmulU, Nat.add_mod, hzero81]
    decide
  have hmod81 : Z % 81 = 8 := hmod81'.cancel_left_of_coprime (by decide : Nat.Coprime 81 (2 ^ 5))
  have hc : 9 * c = 1 + Z := selectiveHelperIntegral hmod81
  have hcEq : 32 * c = 9 * u + 5 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (9 : ℕ))
    calc
      _ = 2 ^ 5 * (9 * c) := by norm_num; ring
      _ = 2 ^ 5 + 2 ^ 5 * Z := by rw [hc, Nat.mul_add, mul_one]
      _ = 2 ^ 5 + (3 ^ 4 * u + 13) := by rw [hmulU]
      _ = _ := by norm_num; ring
  have hc512 : c % 512 = 57 := selectiveHelperMod512 (j := j) (X := X) (by dsimp [j]; omega) hc
  have hu9 : u % 9 = 1 ∨ u % 9 = 5 := by
    rw [hb] at hb9
    rcases hd with rfl | rfl
    · left; simpa only [pow_zero, one_mul] using hb9
    · right
      have h : Nat.ModEq 9 (2 * u) (2 * 5) := by
        change (2 * u) % 9 = 1
        simpa only [pow_one] using hb9
      exact h.cancel_left_of_coprime (by decide : Nat.Coprime 9 2)
  have hc81 : c % 81 = 46 ∨ c % 81 = 37 := by
    rcases hu9 with h1 | h5
    · left
      have h : Nat.ModEq 81 (32 * c) (32 * 46) := by
        change (32 * c) % 81 = (32 * 46) % 81
        rw [hcEq, selectiveMod81FromNine h1]
      exact h.cancel_left_of_coprime (by decide : Nat.Coprime 81 32)
    · right
      have h : Nat.ModEq 81 (32 * c) (32 * 37) := by
        change (32 * c) % 81 = (32 * 37) % 81
        rw [hcEq, selectiveMod81FromNine h5]
      exact h.cancel_left_of_coprime (by decide : Nat.Coprime 81 32)
  have hwu : c < u := selectiveHelperNumericalPrice hcEq (selectivePositiveCofactor hu) (by decide)
  have hub : u ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hprice : W c < W b := (hlight c hc512 hc81).trans_lt
    (hwu.trans_le (hub.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  obtain ⟨hvRun, hstep⟩ := selectiveSecondaryPrefix (a := 4) (by decide) hpref hv hu hGShape
  have hphase : 3 = d + 2 ∨ 3 = d + 3 := by rcases hd with rfl | rfl <;> decide
  exact triplingAgreement_of_upperPrefixMatchedPositiveLanding hp selectiveSecondaryThreeProfile
    hphase hb (by decide) hu hvRun hstep rfl
    (show 4 + 1 + j = selectiveSecondaryThreeProfile.clock + K by rw [← hpref, hG8]; rfl)
    (show j = 3 + K + 2 * selectiveSecondaryThreeProfile.excess by simpa [selectiveSecondaryThreeProfile] using hj)
    hmod81 hprice hbelow

theorem triplingSelectiveRaisedWeight_of_secondaryThreeHelperCylinder {c : ℕ}
    (h512 : c % 512 = 57) (h81 : c % 81 = 46 ∨ c % 81 = 37) : triplingSelectiveRaisedWeight c = c := by
  apply triplingSelectiveRaisedWeight_of_helperCylinderWith h512
  · apply selectiveAvoid (by decide : 81 ∣ 4782969)
    rcases h81 with h | h <;> rw [h] <;> decide
  · apply selectiveAvoid (by decide : 81 ∣ 4782969)
    change c % 81 ≠ 64
    rcases h81 with h | h <;> rw [h] <;> decide

theorem triplingAgreement_of_selectiveSecondaryThreeCovered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hb9 : b % 9 = 1)
    (h : TriplingSelectiveSecondaryThreeCovered b)
    (hbelow : TriplingAgreementBelowWith triplingSelectiveRaisedWeight P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_selectiveSecondaryThreeWith hp triplingSelectiveRaisedWeight_compatible
    (fun _ h512 h81 => (triplingSelectiveRaisedWeight_of_secondaryThreeHelperCylinder h512 h81).le) hb9 h hbelow

/-- Repricing the unused cylinder preserves the earlier fully charged fixture. -/
theorem triplingAgreement_of_chargedMinusOneBandSelective {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hb : b % 262144 = 203877)
    (hbelow : TriplingAgreementBelowWith triplingSelectiveRaisedWeight P b) : P b ↔ P (9 * b - 1) := by
  have h512 : b % 512 = 101 := by rw [← Nat.mod_mod_of_dvd b (by decide : 512 ∣ 262144), hb]
  have hmax : triplingSelectiveRaisedWeight b = triplingMaximalRaisedWeight b := by
    simp [triplingSelectiveRaisedWeight, h512]
  apply triplingAgreement_of_chargedMinusOneBand hp hb
  intro c hc hc9 hprice
  exact hbelow c hc hc9 ((triplingSelectiveRaisedWeight_le_maximal c).trans_lt (hmax ▸ hprice))

#print axioms triplingSelectiveRaisedWeight_compatible
#print axioms collatz_of_shallowTriplingComplementWithPriceGuards
#print axioms triplingAgreement_of_upperPrefixMatchedPositiveLanding
#print axioms triplingSelectiveRaisedWeight_of_helperCylinder
#print axioms triplingAgreement_of_selectiveSecondaryNineWith
#print axioms triplingAgreement_of_selectiveSecondaryNineCovered
#print axioms triplingAgreement_of_selectiveSecondaryThreeWith
#print axioms triplingAgreement_of_selectiveSecondaryThreeCovered
#print axioms triplingAgreement_of_chargedMinusOneBandSelective

end CollatzConjecture
