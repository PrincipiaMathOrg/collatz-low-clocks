import Collatz.Ledger.TriplingJointReturnClosure
import Collatz.Ledger.TriplingContractingClockFourPredecessor

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

/-- Give the full budget wherever the compatibility condition permits a raise. -/
def triplingMaximalRaisedWeight (b : ℕ) : ℕ :=
  if (b % 4 ≠ 1 ∨ (3 * b + 1) % 512 = 128) ∧ b % 262144 ≠ 194543
  then extendedTriplingWeight b else 1048576 * b

theorem triplingMaximalRaisedWeight_compatible : TriplingRaisedWeightCompatible triplingMaximalRaisedWeight := by
  have hcap (b : ℕ) : extendedTriplingWeight b ≤ 1048576 * b :=
    (shallowAdaptiveTriplingWeight_compatible.1 b).trans (shallowAdaptiveTriplingWeight_compatible.2.1 b)
  refine ⟨?_, ?_, ?_⟩
  · intro b
    unfold triplingMaximalRaisedWeight
    split_ifs
    · exact le_rfl
    · exact hcap b
  · intro b
    unfold triplingMaximalRaisedWeight
    split_ifs
    · exact hcap b
    · exact le_rfl
  · intro b hb hclass hreserve
    simp [triplingMaximalRaisedWeight, hclass, hreserve, hb]

/-- The maximal raised rank dominates every compatible rank pointwise. -/
theorem triplingMaximalRaisedWeight_ge {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (b : ℕ) :
    W b ≤ triplingMaximalRaisedWeight b := by
  unfold triplingMaximalRaisedWeight
  split_ifs with h
  · have hcases : extendedTriplingWeight b = b ∨ extendedTriplingWeight b = 1048576 * b := by
      unfold extendedTriplingWeight
      split_ifs <;> simp
    rcases hcases with he | he
    · rw [he]
      exact hW.2.2 b he h.1 h.2
    · rw [he]
      exact hW.2.1 b
  · exact hW.2.1 b

private theorem chargedMinusOne_iterateLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {clock x y : ℕ} (h : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ _ ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem chargedMinusOne_protected {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h32 : c % 32 = 6) (h81 : c % 81 = 55) : W c ≤ c := by
  have avoid {m p r : ℕ} (hd : p ∣ m) (h : c % p ≠ r % p) : c % m ≠ r := by
    intro he
    apply h
    rw [← Nat.mod_mod_of_dvd _ hd, he]
  have hmod (m r : ℕ) (hm : 32 ∣ m) (hr : r % 32 ≠ 6) : c % m ≠ r :=
    avoid hm (by rw [h32]; exact hr.symm)
  have h16 : c % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 16 ∣ 32), h32]
    decide
  have h1 : c % 4782969 ≠ 1 := avoid (by decide : 81 ∣ 4782969) (by rw [h81]; decide)
  have h17 : c % 4782969 ≠ 4782952 := avoid (by decide : 81 ∣ 4782969) (by rw [h81]; decide)
  apply hW.2.2 c
  · simp only [extendedTriplingWeight, h16, h1, h17,
      hmod 8192 2031 (by decide) (by decide),
      hmod 1099511627776 1099511627759 (by decide) (by decide),
      hmod 1099511627776 1099511627768 (by decide) (by decide),
      hmod 1099511627776 1099511627775 (by decide) (by decide),
      hmod 1099511627776 0 (by decide) (by decide), ite_false, one_mul]
  · left
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 32), h32]
    decide
  · exact hmod 262144 194543 (by decide) (by decide)

private theorem chargedMinusOne_paid {P : ℕ → Prop} {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b n : ℕ} (hn : 0 < n) (hprice : 2592 * n < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2592 * n - 26) ↔ P (9 * (2592 * n - 26) - 1) := by
  let c := 2592 * n - 26
  have hc : c = 2592 * (n - 1) + 2566 := by dsimp [c]; omega
  have hm (j : ℕ) (hj : 2592 % j = 0) : c % j = 2566 % j := by
    rw [hc, Nat.add_mod, Nat.mul_mod, hj, zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod]
  have hc9 : c % 9 = 1 := (hm 9 (by decide)).trans (by decide)
  have hc32 : c % 32 = 6 := (hm 32 (by decide)).trans (by decide)
  have hc81 : c % 81 = 55 := (hm 81 (by decide)).trans (by decide)
  exact hbelow c (by rw [hc]; omega) hc9
    ((chargedMinusOne_protected hW hc32 hc81).trans_lt ((Nat.sub_le _ _).trans_lt hprice))

/-- Two protected lifts through the negative five-cycle connect adjacent negative
one-cycle indices once the target budget pays for the larger helper. -/
theorem triplingAgreement_of_chargedMinusOnePair {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b X t : ℕ} (ht : 0 < t) (hx : X + 1 = 2304 * t) (hprice : 1492992 * t < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P X ↔ P (1 + 2 * X) := by
  let c : TriplingSignedLift := ⟨26, 11, 6⟩
  let f : TriplingSignedLift := ⟨26, 14, 4⟩
  have hcv : c.value t = 2592 * (576 * t) - 26 := by
    change (2 ^ 11 * 3 ^ 6) * t - 26 = _
    rw [← Nat.mul_assoc, show 2 ^ 11 * 3 ^ 6 = 2592 * 576 by decide]
  have hfv : f.value t = 2592 * (512 * t) - 26 := by
    change (2 ^ 14 * 3 ^ 4) * t - 26 = _
    rw [← Nat.mul_assoc, show 2 ^ 14 * 3 ^ 4 = 2592 * 512 by decide]
  have hcp : P (c.value t) ↔ P (9 * c.value t - 1) := by
    rw [hcv]
    apply chargedMinusOne_paid hW (by positivity) ?_ hbelow
    rw [← Nat.mul_assoc]
    exact hprice
  have hfp : P (f.value t) ↔ P (9 * f.value t - 1) := by
    rw [hfv]
    apply chargedMinusOne_paid hW (by positivity) ?_ hbelow
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right t (by decide : 2592 * 512 ≤ 1492992)).trans_lt hprice
  have hcl : TriplingSignedLanding c ⟨5, 4, 9⟩ 7 3 := by decide
  have hcu : TriplingSignedLanding c.upper ⟨1, 0, 10⟩ 11 2 := by decide
  have hfl : TriplingSignedLanding f ⟨5, 7, 7⟩ 7 3 := by decide
  have hfu : TriplingSignedLanding f.upper ⟨1, 3, 8⟩ 11 2 := by decide
  have hleft : shortcutStep^[8] X = 3 ^ 10 * t - 1 := by
    have h := adaptive_odd_shift 8 (9 * t) (by omega)
    rw [show 2 ^ 8 * (9 * t) - 1 = X by norm_num; omega,
      show 3 ^ 8 * (9 * t) = 3 ^ 10 * t by ring] at h
    exact h
  have hcU := chargedMinusOne_iterateLabel hp (triplingSignedLanding_replay hcu ht)
  have hfU := chargedMinusOne_iterateLabel hp (triplingSignedLanding_replay hfu ht)
  have hcycle := triplingSignedBasin_label hp .minusFive (h := 4) (h' := 7) (q := 9) (q' := 7)
    ht (by decide) (by decide) (by decide)
  rw [← c.upper_value] at hcp
  rw [← f.upper_value] at hfp
  have hfirst : P X ↔ P ((⟨1, 0, 10⟩ : TriplingSignedLift).value t) := by
    exact chargedMinusOne_iterateLabel hp hleft
  have hlast : P (1 + 2 * X) ↔ P ((⟨1, 3, 8⟩ : TriplingSignedLift).value t) := by
    have h := adaptive_odd_shift 6 (72 * t) (by positivity)
    rw [show 2 ^ 6 * (72 * t) - 1 = 1 + 2 * X by norm_num; omega,
      show 3 ^ 6 * (72 * t) - 1 = (⟨1, 3, 8⟩ : TriplingSignedLift).value t by
        change 3 ^ 6 * (72 * t) - 1 = (2 ^ 3 * 3 ^ 8) * t - 1
        rw [← Nat.mul_assoc, show 3 ^ 6 * 72 = 2 ^ 3 * 3 ^ 8 by decide]] at h
    exact chargedMinusOne_iterateLabel hp h
  exact hfirst.trans (hcU.symm.trans (hcp.symm.trans
    ((chargedMinusOne_iterateLabel hp (triplingSignedLanding_replay hcl ht)).trans
      (hcycle.trans ((chargedMinusOne_iterateLabel hp (triplingSignedLanding_replay hfl ht)).symm.trans
        (hfp.trans (hfU.trans hlast.symm)))))))

/-- A prefix with one remaining lower halving uses the charged adjacent-phase
comparison when the common cofactor has sufficient signed precision. -/
theorem triplingAgreement_of_upperPrefixChargedMinusOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u g v h m z w H X t : ℕ}
    (profile : TriplingShiftedPositiveLanding (D + m) ((2 : ℤ) ^ g * z - 3 ^ m))
    (hphase : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u) (hg : 2 ≤ g)
    (hu : 3 ^ D * u = 1 + 2 ^ g * v)
    (hrun : shortcutStep^[h] v = w) (ha : 2 ^ h * w = 3 ^ m * v + z) (hw : w = 2 ^ H * X)
    (hE : profile.excess = 0) (hG : g + h + H = profile.clock + 1)
    (ht : 0 < t) (hx : X + 1 = 2304 * t) (hprice : 1492992 * t < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  have huPos : 0 < u := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hu
    omega
  have hshape := triplingUpperPrefix_shape hu ha hw
  rw [hG] at hshape
  have hl : shortcutStep^[profile.clock] u = 1 + 2 * X := by
    simpa only [hE, pow_zero, one_mul, pow_one] using
      triplingShiftedPositive_lift profile (H := 1) hshape
  have hleft : P b ↔ P (1 + 2 * X) := by
    rw [hb]
    exact (chargedMinusOne_iterateLabel hp (shortcutFork_halvings d u)).trans
      (chargedMinusOne_iterateLabel hp hl)
  have hright : P (9 * b - 1) ↔ P X := by
    rw [hb]
    exact (triplingUpperHalving_upperLabel hp huPos hg hphase hu).trans
      ((chargedMinusOne_iterateLabel hp hrun).trans
        (chargedMinusOne_iterateLabel hp (hw ▸ shortcutFork_halvings H X)))
  exact hleft.trans ((triplingAgreement_of_chargedMinusOnePair hp hW ht hx hprice hbelow).symm.trans hright.symm)

private def chargedMinusOneLowerProfile : TriplingShiftedPositiveLanding (2 + 2) ((2 : ℤ) ^ 2 * 5 - 3 ^ 2) :=
  ⟨9, 0, 101, 16, by decide, by decide, by decide, by decide⟩

/-- The compatible full budget closes the deep negative return in the short
two-odd band with initial depth two and total clock ten. -/
theorem triplingAgreement_of_chargedMinusOneBand {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hband : b % 262144 = 203877)
    (hbelow : TriplingAgreementBelowWith triplingMaximalRaisedWeight P b) :
    P b ↔ P (9 * b - 1) := by
  let k := b / 262144
  let t := 7 + 9 * k
  let v := 458723 + 589824 * k
  let X := 16127 + 20736 * k
  let w := 64 * X
  have hb : b = 203877 + 262144 * k := by simpa [k, hband] using (Nat.mod_add_div b 262144).symm
  have hu : 3 ^ 2 * b = 1 + 2 ^ 2 * v := by rw [hb]; dsimp [v]; omega
  have hX : X + 1 = 2304 * t := by dsimp [X, t]; omega
  have ha : 2 ^ 2 * w = 3 ^ 2 * v + 5 := by dsimp [w, X, v]; omega
  have hrun : shortcutStep^[2] v = w := by
    rw [show v = 458723 + 2 ^ 2 * (147456 * k) by dsimp [v]; ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 458723 = 1032128 by decide,
      show shortcutSlope 2 458723 = 9 by decide]
    dsimp [w, X]
    ring
  have hfull : triplingMaximalRaisedWeight b = 1048576 * b := by
    have hc : b % 4 = 1 := by rw [hb]; omega
    have hd : (3 * b + 1) % 512 = 304 := by rw [hb]; omega
    simp [triplingMaximalRaisedWeight, hc, hd]
  have hprice : 1492992 * t < triplingMaximalRaisedWeight b := by
    rw [hfull, hb]
    dsimp [t]
    omega
  exact triplingAgreement_of_upperPrefixChargedMinusOne hp triplingMaximalRaisedWeight_compatible
    (d := 0) (H := 6) (X := X) chargedMinusOneLowerProfile (Or.inl rfl) (by simp) (by decide) hu hrun ha
    (by rfl) (by decide) (by decide) (by dsimp [t]; omega) hX hprice hbelow

/-- The charged two-odd guard uses the exact profile, precision and selected compatible price. -/
def TriplingTwoOddChargedCoveredWith (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ d D u g G X t : ℕ, (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧ 2 ≤ g ∧ g + 2 ≤ G ∧
    3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X ∧
    X + 1 = 2304 * t ∧ 1492992 * t < W b ∧
    ∃ p : TriplingShiftedPositiveLanding (D + 2) ((2 : ℤ) ^ g * (5 : ℕ) - 3 ^ 2),
      p.excess = 0 ∧ G = p.clock + 1

/-- Any two consecutive upper odd shortcuts can use the same protected return. -/
theorem triplingAgreement_of_twoOddChargedCoveredWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb : 0 < b) (h : TriplingTwoOddChargedCoveredWith W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, g, G, X, t, hphase, hbase, hg, hG, hZ, hX, hprice, p, hE, hpG⟩ := h
  have hu : 0 < u := by
    by_contra! hzero
    have : u = 0 := by omega
    simp [hbase, this] at hb
  obtain ⟨v, hv, _, _, hrun, ha⟩ := triplingTwoOddShallow_prefix hu hg hG hZ
  exact triplingAgreement_of_upperPrefixChargedMinusOne hp hW p hphase hbase hg hv hrun ha rfl
    hE (by omega) (by omega) hX hprice hbelow

theorem triplingMaximalRaisedWeight_clockTwoPredecessor (j : ℕ) :
    triplingMaximalRaisedWeight (397 + 576 * j) = 1048576 * (397 + 576 * j) := by
  have h4 : (397 + 576 * j) % 4 = 1 := by omega
  have h64 : (3 * (397 + 576 * j) + 1) % 64 = 40 := by omega
  have h := (Nat.mod_mod_of_dvd (3 * (397 + 576 * j) + 1) (by decide : 64 ∣ 512)).trans h64
  have hn : (3 * (397 + 576 * j) + 1) % 512 ≠ 128 := by omega
  simp [triplingMaximalRaisedWeight, h4, hn]

theorem triplingMaximalRaisedWeight_clockFourPredecessor (k : ℕ) :
    triplingMaximalRaisedWeight (73 + 288 * k) = 1048576 * (73 + 288 * k) := by
  have h4 : (73 + 288 * k) % 4 = 1 := by omega
  have h32 : (3 * (73 + 288 * k) + 1) % 32 = 28 := by omega
  have h := (Nat.mod_mod_of_dvd (3 * (73 + 288 * k) + 1) (by decide : 32 ∣ 512)).trans h32
  have hn : (3 * (73 + 288 * k) + 1) % 512 ≠ 128 := by omega
  simp [triplingMaximalRaisedWeight, h4, hn]

def TriplingDepthZeroPredecessorCoveredWith (W : ℕ → ℕ) (b : ℕ) : Prop :=
  TriplingClockTwoPredecessorCoveredWith W b ∨ TriplingClockFourPredecessorCoveredWith W b

theorem triplingAgreement_of_depthZeroPredecessorCoveredWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingDepthZeroPredecessorCoveredWith W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  rcases h with h | h
  · exact triplingAgreement_of_clockTwoPredecessorCoveredWith hp hW h hbelow
  · exact triplingAgreement_of_clockFourPredecessorCoveredWith hp hW h hbelow

/-- The remaining joint comparison under the maximal compatible rank suffices
after excluding the charged negative return. -/
theorem collatz_of_maximalJointReturnComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → b % 262144 ≠ 203877 →
      ¬ TriplingTwoOddChargedCoveredWith triplingMaximalRaisedWeight b →
      ¬ TriplingDepthZeroPredecessorCoveredWith triplingMaximalRaisedWeight b →
      ¬ TriplingLowSecondaryWidthOneRankCovered triplingMaximalRaisedWeight b →
      TriplingAgreementBelowWith triplingMaximalRaisedWeight ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  apply collatz_of_jointReturnComplementWith triplingMaximalRaisedWeight_compatible
    (triplingMaximalRaisedWeight_ge shallowAdaptiveTriplingWeight_compatible) ?_ n hn
  intro b hb hb9 hcovered hremaining hbelow
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  by_cases hband : b % 262144 = 203877
  · exact triplingAgreement_of_chargedMinusOneBand hp hband hbelow
  by_cases hcharged : TriplingTwoOddChargedCoveredWith triplingMaximalRaisedWeight b
  · exact triplingAgreement_of_twoOddChargedCoveredWith hp triplingMaximalRaisedWeight_compatible hb hcharged hbelow
  by_cases hpredecessor : TriplingDepthZeroPredecessorCoveredWith triplingMaximalRaisedWeight b
  · exact triplingAgreement_of_depthZeroPredecessorCoveredWith hp triplingMaximalRaisedWeight_compatible hpredecessor hbelow
  by_cases hwidthOne : TriplingLowSecondaryWidthOneRankCovered triplingMaximalRaisedWeight b
  · exact triplingAgreement_of_lowSecondaryWidthOneRankCovered hp triplingMaximalRaisedWeight_compatible hwidthOne hbelow
  exact hs b hb hb9 hcovered hremaining hband hcharged hpredecessor hwidthOne hbelow

#print axioms triplingMaximalRaisedWeight_compatible
#print axioms triplingMaximalRaisedWeight_ge
#print axioms triplingAgreement_of_chargedMinusOnePair
#print axioms triplingAgreement_of_upperPrefixChargedMinusOne
#print axioms triplingAgreement_of_chargedMinusOneBand
#print axioms triplingAgreement_of_twoOddChargedCoveredWith
#print axioms triplingMaximalRaisedWeight_clockTwoPredecessor
#print axioms triplingMaximalRaisedWeight_clockFourPredecessor
#print axioms triplingAgreement_of_depthZeroPredecessorCoveredWith
#print axioms collatz_of_maximalJointReturnComplement

end CollatzConjecture
