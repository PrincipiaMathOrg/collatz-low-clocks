import Collatz.Ledger.TriplingLowerPositiveCofactor

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 700

private theorem width149Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock x y : ℕ} (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- An admissible, funded half of an even cofactor joins its label to the
preceding negative reference when the normalized odd phase merges freely. -/
theorem triplingAgreement_of_pricedNegativeHalf {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b h w : ℕ} (hh : 1 ≤ h) (hw : 0 < w)
    (hmod : (2 ^ (h - 1) * w) % 9 = 1) (hprice : W (2 ^ (h - 1) * w) < W b)
    (hphase : (3 ^ h * w) % 4 = 3) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 ^ h * w - 1) ↔ P (2 ^ h * w) := by
  have hnext : h - 1 + 1 = h := by omega
  have hpaid := hbelow (2 ^ (h - 1) * w) (by positivity) hmod hprice
  have hleft := width149Label hp (adaptive_odd_shift h w hw)
  have hright : P (9 * (2 ^ (h - 1) * w) - 1) ↔ P (3 * (3 ^ h * w) - 1) := by
    rw [show 9 * (2 ^ (h - 1) * w) = 2 ^ (h - 1) * (9 * w) by ring]
    have hscale : 3 ^ (h - 1) * (9 * w) = 3 * (3 ^ h * w) := by
      have he : (3 : ℕ) ^ h = 3 ^ (h - 1) * 3 :=
        (congrArg (fun n : ℕ => (3 : ℕ) ^ n) hnext.symm).trans (pow_succ _ _)
      rw [he]
      ring
    rw [← hscale]
    exact width149Label hp (adaptive_odd_shift _ _ (by positivity))
  exact hleft.trans ((adaptive_free_phase hp hphase).trans
    (hright.symm.trans (hpaid.symm.trans
      ((width149Label hp (shortcutFork_halvings (h - 1) w)).trans
        (width149Label hp (shortcutFork_halvings h w)).symm))))

/-- The upper checkpoint of the first helper in the shared suffix. The
source has checkpoint one less than this value at width 149. -/
def triplingLowerPhaseThirtyFour149Neighbor (δ t : ℕ) : ℕ :=
  1151416451 + 3 ^ (113 - δ) * t

/-- The half has unit price except at the exact depth-four overlap. -/
def TriplingLowerPhaseThirtyFour149Guard (δ t : ℕ) : Prop :=
  ∃ h w : ℕ, triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧ Odd w ∧
    2 ≤ h ∧ h ≤ 40 ∧ (h ≠ 4 ∨ w % 2 ^ 37 ≠ 2 ^ 37 - 1) ∧ (3 ^ h * w) % 4 = 3

private theorem width149EvenAvoids {c m r : ℕ} (hc : c % 2 = 0) (hm : 2 ∣ m)
    (hr : r % 2 = 1) : c % m ≠ r := by
  intro he
  have h := Nat.mod_mod_of_dvd c hm
  rw [he, hr, hc] at h
  contradiction

private theorem width149HalfAvoidsEight {h w : ℕ} (hw : Odd w)
    (hreserve : h ≠ 4 ∨ w % 2 ^ 37 ≠ 2 ^ 37 - 1) :
    (2 ^ (h - 1) * w) % 1099511627776 ≠ 1099511627768 := by
  intro he
  let c := 2 ^ (h - 1) * w
  change c % 1099511627776 = 1099511627768 at he
  have hc8 : c % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 8 ∣ 1099511627776), he]
  have hlo : 3 ≤ h - 1 := by
    by_contra! hshort
    exact (adaptive_not_dvd_of_short hshort hw) (Nat.dvd_iff_mod_eq_zero.mpr hc8)
  have hhi : h - 1 ≤ 3 := by
    by_contra! hlong
    have hpow : (2 : ℕ) ^ 4 ∣ c := (pow_dvd_pow 2 (by omega : 4 ≤ h - 1)).trans (dvd_mul_right _ _)
    have hc16 : c % 16 = 0 := Nat.mod_eq_zero_of_dvd hpow
    have h := Nat.mod_mod_of_dvd c (by decide : 16 ∣ 1099511627776)
    rw [he, hc16] at h
    exact (by decide : (1099511627768 : ℕ) % 16 ≠ 0) h
  have hh : h = 4 := by omega
  have hmod : c % 1099511627776 = 8 * (w % 2 ^ 37) := by
    dsimp [c]
    rw [hh]
    exact Nat.mul_mod_mul_left 8 w (2 ^ 37)
  have hmul : 8 * (w % 2 ^ 37) = 8 * (2 ^ 37 - 1) := hmod.symm.trans he
  exact (hreserve.resolve_left (fun he => he hh)) (Nat.eq_of_mul_eq_mul_left (by decide) hmul)

private theorem width149EvenUnitRank {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (hpar : c % 2 = 0) (htri : c % 4782969 = 4143430)
    (hn8 : c % 1099511627776 ≠ 1099511627768) (hn0 : c % 1099511627776 ≠ 0) : W c ≤ c := by
  have h13 : c % 8192 ≠ 2031 := width149EvenAvoids hpar (by decide) (by decide)
  have h16 : c % 16 ≠ 1 := width149EvenAvoids hpar (by decide) (by decide)
  have h4 : c % 4 ≠ 1 := width149EvenAvoids hpar (by decide) (by decide)
  have h18 : c % 262144 ≠ 194543 := width149EvenAvoids hpar (by decide) (by decide)
  have hn17 : c % 1099511627776 ≠ 1099511627759 := width149EvenAvoids hpar (by decide) (by decide)
  have hn1 : c % 1099511627776 ≠ 1099511627775 := width149EvenAvoids hpar (by decide) (by decide)
  have ht1 : c % 4782969 ≠ 1 := fun he => (by decide : (4143430 : ℕ) ≠ 1) (htri.symm.trans he)
  have ht17 : c % 4782969 ≠ 4782952 :=
    fun he => (by decide : (4143430 : ℕ) ≠ 4782952) (htri.symm.trans he)
  have hLight : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h13, h16, ht1, ht17, hn17, hn8, hn1, hn0, ite_false, one_mul]
  exact hW.2.2 c hLight (Or.inl h4) h18

private theorem width149HalfExponent {h : ℕ} (hmin : 2 ≤ h) (hmax : h ≤ 40) :
    1 ≤ h - 1 ∧ h - 1 < 40 := by omega

private theorem width149HalfRank {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {h w : ℕ} (hw : Odd w) (hmin : 2 ≤ h) (hmax : h ≤ 40)
    (hreserve : h ≠ 4 ∨ w % 2 ^ 37 ≠ 2 ^ 37 - 1)
    (htri : (2 ^ (h - 1) * w) % 4782969 = 4143430) :
    W (2 ^ (h - 1) * w) ≤ 2 ^ (h - 1) * w := by
  obtain ⟨hlo, hhi⟩ := width149HalfExponent hmin hmax
  have hp : (2 : ℕ) ^ 1 ∣ 2 ^ (h - 1) * w := (pow_dvd_pow 2 hlo).trans (dvd_mul_right _ _)
  have hpar : (2 ^ (h - 1) * w) % 2 = 0 := Nat.mod_eq_zero_of_dvd hp
  have hn0 : (2 ^ (h - 1) * w) % 1099511627776 ≠ 0 := fun he =>
    (adaptive_not_dvd_of_short hhi hw) (Nat.dvd_iff_mod_eq_zero.mpr he)
  exact width149EvenUnitRank hW hpar htri (width149HalfAvoidsEight hw hreserve) hn0

private theorem width149HalfResidue {δ t c : ℕ} (hδ : δ ≤ 1)
    (hc : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * c) : c % 4782969 = 4143430 := by
  have hpow : (4782969 : ℕ) ∣ 3 ^ (113 - δ) := pow_dvd_pow 3 (by omega : 14 ≤ 113 - δ)
  have hbase : triplingLowerPhaseThirtyFour149Neighbor δ t % 4782969 = 1151416451 % 4782969 := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hpow.trans (dvd_mul_right _ _)), add_zero, Nat.mod_mod]
  have hmod : Nat.ModEq 4782969 (2 * c) (2 * 4143430) := by
    change (2 * c) % 4782969 = (2 * 4143430) % 4782969
    rw [← hc, hbase]
  exact hmod.cancel_left_of_coprime (by decide : Nat.Coprime 4782969 2)

/-- The raw coefficient budget pays the half-neighbor comparison for either
lower reference. -/
theorem triplingLowerPhaseThirtyFour_checkpoint149 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hbudget : 2 ^ (180 - δ) * t ≤ b)
    (hguard : TriplingLowerPhaseThirtyFour149Guard δ t) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  obtain ⟨h, w, hR, hw, hmin, hmax, hreserve, hphase⟩ := hguard
  let c := 2 ^ (h - 1) * w
  have hsplit : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * c := by
    have hnext : h - 1 + 1 = h := by omega
    have he : (2 : ℕ) ^ h = 2 ^ (h - 1) * 2 :=
      (congrArg (fun n : ℕ => (2 : ℕ) ^ n) hnext.symm).trans (pow_succ _ _)
    rw [hR, he]
    dsimp [c]
    ring
  have htri := width149HalfResidue hδ hsplit
  have hmod : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 4782969), htri]
  have hcoef : 1151416451 + 3 ^ (113 - δ) < 2 * 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hRlt : triplingLowerPhaseThirtyFour149Neighbor δ t < 2 * b := calc
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht) _
    _ < (2 * 2 ^ (180 - δ)) * t := Nat.mul_lt_mul_of_pos_right hcoef ht
    _ ≤ 2 * b := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbudget
  have hc : c < b := by
    rw [hsplit] at hRlt
    exact Nat.lt_of_mul_lt_mul_left hRlt
  have hprice : W c < W b :=
    (width149HalfRank hW hw hmin hmax hreserve htri).trans_lt
      (hc.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  rw [hR]
  exact triplingAgreement_of_pricedNegativeHalf hp (by omega) hw.pos hmod hprice hphase hbelow

private def width149Finish (δ : ℕ) : TriplingLowerAffineForm := ⟨1, 2 ^ 81 * 3 ^ (43 - δ)⟩

private def width149Path (δ : ℕ) : List TriplingLowerAffineStep :=
  let step (seed precision exponent currentClock entryClock : ℕ) : TriplingLowerAffineStep :=
    ⟨⟨seed, 2 ^ (149 - precision) * 3 ^ (exponent - δ)⟩, true, currentClock, entryClock, false⟩
  [step 1795032190 123 97 0 26, step 64705051 85 70 18 56,
    step 107720119 70 61 0 15, step 447821938 41 44 0 29,
    step 3935935 51 46 15 5, step 1166203 48 43 0 3,
    step 38785780 16 26 0 32, step 8181379 23 29 14 7]

private theorem width149Path_valid {δ : ℕ} (hδ : δ ≤ 1) :
    triplingLowerAffineCheck (2 ^ (180 - δ)) (width149Finish δ) 46 1
      ⟨1151416451, 3 ^ (113 - δ)⟩ (width149Path δ) = true := by
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide

private theorem width149LowerAgreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d δ u t : ℕ} (hδ : δ ≤ 1) (hu : u = 3 ^ δ + 2 ^ 149 * t) (ht : Odd t)
    (hbudget : 2 ^ (180 - δ) * t ≤ 2 ^ d * u)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  let x := 149 - 5 * δ
  let j := 82 - δ
  have hr : shortcutStep^[5 * δ] (3 ^ δ) = 1 ∧ shortcutSlope (5 * δ) (3 ^ δ) = 3 ^ (2 * δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hleft : shortcutStep^[5 * δ] u = 1 + 2 ^ x * (3 ^ (2 * δ) * t) := by
    rw [hu, show (149 : ℕ) = 5 * δ + x by dsimp [x]; omega, pow_add, mul_assoc,
      shortcutIterate_add_pow, hr.1, hr.2]
    ring
  have hphaseL := (width149Label hp hleft).trans
    (triplingRationalBridgePhase hp (i := 73) ht (by dsimp [x]; omega))
  have hsuffix := triplingLowerAffinePath_labels hp hW (width149Path_valid hδ) ht.pos hbudget hbelow
  change P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P (1 + (2 ^ 81 * 3 ^ (43 - δ)) * t) at hsuffix
  rw [mul_assoc] at hsuffix
  have hphaseR := hsuffix.trans (triplingRationalBridgePhase hp (i := j) ht (by dsimp [j]; omega))
  have hproxyBase : 172 + 2 ^ 24 * 3 ^ (max 73 j - 9) < 2 ^ (180 - δ) := by
    dsimp [j]
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hprice : triplingPositiveMixedProxy (max 73 j) t < 2 ^ d * u := by
    apply lt_of_lt_of_le _ hbudget
    calc
      _ = 172 + (2 ^ 24 * 3 ^ (max 73 j - 9)) * t := by unfold triplingPositiveMixedProxy; ring
      _ ≤ (172 + 2 ^ 24 * 3 ^ (max 73 j - 9)) * t := by
        rw [add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
      _ < _ := Nat.mul_lt_mul_of_pos_right hproxyBase ht.pos
  have hwindow := triplingPositive_protectedPhaseWindow hp hW (i := 73) (j := j)
    (e := x % 2) (f := 81 % 2) (by decide) (by dsimp [j]; omega) (by omega) (by decide) ht hprice hbelow
  exact (width149Label hp (shortcutFork_halvings d u)).trans (hphaseL.trans (hwindow.trans hphaseR.symm))

/-- The guarded phase-34 width-149 slice in raw base coordinates. -/
def TriplingLowerPhaseThirtyFour149Covered (b : ℕ) : Prop :=
  ∃ d D δ u t : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ TriplingLowerPhaseThirtyFour149Guard δ t

/-- A funded comparison between the two neighboring checkpoints completes
the raw phase-34 width-149 return through the shared suffix. -/
theorem triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D δ u t : ℕ} (hδ : δ ≤ 1) (hM : D + δ = 34) (hd : D = d + 2 ∨ D = d + 3)
    (hu : u = 3 ^ δ + 2 ^ 149 * t) (ht : Odd t)
    (hcheckpoint : 2 ^ (180 - δ) * t ≤ 2 ^ d * u →
      (P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let r : ℕ := (3 ^ 34 - 1) / 8
  let v := r + 2 ^ 146 * (3 ^ D * t)
  have href : (3 : ℕ) ^ 34 = 1 + 2 ^ 3 * r := by decide
  have hshape : 3 ^ D * u = 1 + 2 ^ 3 * v := by
    rw [hu, mul_add, ← pow_add, hM, href, show (2 : ℕ) ^ 149 = 2 ^ 3 * 2 ^ 146 by decide]
    dsimp only [v]
    ring
  have hupper := triplingUpperHalving_upperLabel hp (by rw [hu]; positivity)
    (by decide : 2 ≤ 3) hd hshape
  have hclock : shortcutStep^[146] r = 1151416450 := by decide
  have hslope : shortcutSlope 146 r = 3 ^ 79 := by decide
  have hlanding : shortcutStep^[146] v = triplingLowerPhaseThirtyFour149Neighbor δ t - 1 := by
    dsimp only [v]
    rw [shortcutIterate_add_pow, hclock, hslope, ← mul_assoc, ← pow_add, show 79 + D = 113 - δ by omega]
    unfold triplingLowerPhaseThirtyFour149Neighbor
    omega
  have hbudget := triplingLowerCofactor_precisionBudget (M := 34) (d := d) (by omega) hu
  rw [show 149 + (34 - (3 + δ)) = 180 - δ by omega] at hbudget
  have hlower := width149LowerAgreement hp hW hδ hu ht hbudget hbelow
  exact hlower.trans ((hcheckpoint hbudget).symm.trans ((width149Label hp hlanding).symm.trans hupper.symm))

theorem triplingAgreement_of_lowerPhaseThirtyFour149Covered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hcovered : TriplingLowerPhaseThirtyFour149Covered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, hδ, hM, hd, rfl, hu, ht, hguard⟩ := hcovered
  exact triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht
    (fun hbudget => triplingLowerPhaseThirtyFour_checkpoint149 hp hW hδ ht.pos hbudget hguard hbelow) hbelow

#print axioms triplingAgreement_of_pricedNegativeHalf
#print axioms triplingLowerPhaseThirtyFour_checkpoint149
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149Covered

end CollatzConjecture
