import Collatz.Ledger.TriplingRationalSignedReturn
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 300

private theorem zeroMinusOneLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The two arms of the rational reference `-a / 3^m` land at zero and minus one. -/
structure TriplingLowerZeroMinusOneProfile (m a : ℕ) where
  lowerClock : ℕ
  upperClock : ℕ
  upperExcess : ℕ
  lowerLanding : (shortcutRationalNumeratorStep ((3 : ℤ) ^ m))^[lowerClock] (-(a : ℤ)) = 0
  lowerCount : shortcutRationalOddCount ((3 : ℤ) ^ m) lowerClock (-(a : ℤ)) = m
  upperLanding : (shortcutRationalNumeratorStep ((3 : ℤ) ^ (m - 2)))^[upperClock]
    (-((a : ℤ) + 3 ^ (m - 2))) = -3 ^ (m - 2)
  upperCount : shortcutRationalOddCount ((3 : ℤ) ^ (m - 2)) upperClock
    (-((a : ℤ) + 3 ^ (m - 2))) = (m - 2) + upperExcess

/-- One affordable comparison through the two rational references gives the upper label at (D). -/
theorem triplingAgreement_of_zeroMinusOneCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {d D u c h m a : ℕ}
    (profile : TriplingLowerZeroMinusOneProfile m a) (hm : 2 ≤ m)
    (hu : 0 < u) (hphase : D = d + 2 ∨ D = d + 3) (hmod : (3 ^ D * u) % 4 = 1)
    (hl : profile.lowerClock ≤ h) (hr : profile.upperClock ≤ h)
    (hexponent : h - profile.upperClock + profile.upperExcess = D)
    (hshape : 3 ^ m * c + a = 2 ^ h * u) (hc : 0 < c) (hc9 : c % 9 = 1)
    (hprice : W c < W (2 ^ d * u)) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hshapeInt : (3 : ℤ) ^ m * (c : ℤ) + (a : ℤ) = 2 ^ h * (u : ℤ) := by exact_mod_cast hshape
  have hshapeL : (3 : ℤ) ^ m * (c : ℤ) + (a : ℤ) =
      2 ^ (profile.lowerClock + (h - profile.lowerClock)) * (u : ℤ) := by
    rwa [Nat.add_sub_of_le hl]
  have hL := shortcutRational_lift_to_integer (z := (0 : ℤ)) (e := 0) hshapeL
    (by simpa using profile.lowerLanding) (by simpa using profile.lowerCount)
  have hLInt : (shortcutStep^[profile.lowerClock] c : ℤ) =
      2 ^ (h - profile.lowerClock) * (u : ℤ) := by
    simpa only [pow_zero, one_mul, zero_add] using hL
  have hLNat : shortcutStep^[profile.lowerClock] c = 2 ^ (h - profile.lowerClock) * u := by
    exact_mod_cast hLInt
  have hpow : (3 : ℤ) ^ m = (3 : ℤ) ^ (m - 2) * 9 := by
    calc
      _ = (3 : ℤ) ^ ((m - 2) + 2) := by rw [Nat.sub_add_cancel hm]
      _ = _ := by rw [pow_add]; norm_num
  have hqc : ((9 * c - 1 : ℕ) : ℤ) = 9 * (c : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  have hshapeR : (3 : ℤ) ^ (m - 2) * ((9 * c - 1 : ℕ) : ℤ) + ((a : ℤ) + 3 ^ (m - 2)) =
      2 ^ (profile.upperClock + (h - profile.upperClock)) * (u : ℤ) := by
    rw [Nat.add_sub_of_le hr, hqc, ← hshapeInt, hpow]
    ring
  have hR := shortcutRational_lift_to_integer (z := (-1 : ℤ)) (e := profile.upperExcess) hshapeR
    (by simpa only [mul_neg_one] using profile.upperLanding) profile.upperCount
  have hRInt : (shortcutStep^[profile.upperClock] (9 * c - 1) : ℤ) + 1 =
      2 ^ (h - profile.upperClock) * (3 ^ profile.upperExcess * (u : ℤ)) := by
    rw [hR]
    ring
  have hRAdd : shortcutStep^[profile.upperClock] (9 * c - 1) + 1 =
      2 ^ (h - profile.upperClock) * (3 ^ profile.upperExcess * u) := by exact_mod_cast hRInt
  have hRNat : shortcutStep^[profile.upperClock] (9 * c - 1) =
      2 ^ (h - profile.upperClock) * (3 ^ profile.upperExcess * u) - 1 := by omega
  have hrun := adaptive_odd_shift (h - profile.upperClock) (3 ^ profile.upperExcess * u) (by positivity)
  have hpower : (3 : ℕ) ^ (h - profile.upperClock) * (3 ^ profile.upperExcess * u) = 3 ^ D * u := by
    rw [← mul_assoc, ← pow_add, hexponent]
  rw [hpower] at hrun
  let v := (3 ^ D * u) / 4
  have hv : 3 ^ D * u = 1 + 2 ^ 2 * v := by
    have he := Nat.mod_add_div (3 ^ D * u) 4
    rw [hmod] at he
    exact he.symm
  have hv' : 3 ^ D * u - 1 = 2 ^ 2 * v := by omega
  have hU := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 2) hphase hv
  have hU' : P (3 ^ D * u - 1) ↔ P v := by
    rw [hv']
    exact zeroMinusOneLabel hp (shortcutFork_halvings 2 v)
  have hlow := (zeroMinusOneLabel hp hLNat).trans
    (zeroMinusOneLabel hp (shortcutFork_halvings (h - profile.lowerClock) u))
  exact (zeroMinusOneLabel hp (shortcutFork_halvings d u)).trans
    (hlow.symm.trans ((hbelow c hc hc9 hprice).trans
      ((zeroMinusOneLabel hp hRNat).trans ((zeroMinusOneLabel hp hrun).trans (hU'.trans hU.symm)))))

/-- The numerator budget certifies the strict numerical comparison for every positive cofactor. -/
theorem triplingZeroMinusOneCofactor_cost {b c m k a : ℕ} (hb : 0 < b)
    (hs : 3 ^ m * c + a = 2 ^ k * b) (hk : (2 : ℕ) ^ k < 3 ^ m) : c < b := by
  have hlt : 3 ^ m * c < 3 ^ m * b :=
    (show 3 ^ m * c ≤ 2 ^ k * b by omega).trans_lt (Nat.mul_lt_mul_of_pos_right hk hb)
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- The selected ternary classes make the rational helper a positive admissible integer. -/
def TriplingZeroMinusOneTernaryGate (a b : ℕ) : Prop :=
  let n := (2 : ℕ) ^ 95 * b
  let c := (n - a) / 3 ^ 60
  n % 3 ^ 62 = a + 3 ^ 60 ∧ c % 4782969 ≠ 1 ∧ c % 4782969 ≠ 4782952

private structure LowerZeroMinusOneFixture where
  anchor : ℕ
  binaryResidue : ℕ
  trace : TriplingLowerZeroMinusOneProfile 60 anchor
  lowerClock : trace.lowerClock = 62
  upperClock : trace.upperClock = 93
  upperExcess : trace.upperExcess = 1
  binary : (3 ^ 60 * binaryResidue + anchor) % (2 ^ 40) = 0
  binary_lt : binaryResidue < 2 ^ 40
  mod4 : binaryResidue % 4 ≠ 1
  mod13 : binaryResidue % 8192 ≠ 2031
  mod18 : binaryResidue % 262144 ≠ 194543
  mod40 : binaryResidue ≠ 0 ∧ binaryResidue ≠ 1099511627775 ∧
    binaryResidue ≠ 1099511627768 ∧ binaryResidue ≠ 1099511627759

private def lowerZeroMinusOneA : LowerZeroMinusOneFixture :=
  ⟨59138282527480054686699413969, 760156187103,
    ⟨62, 93, 1, by decide, by decide, by decide, by decide⟩,
    rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def lowerZeroMinusOneB : LowerZeroMinusOneFixture :=
  ⟨61929469903625977551838142081, 153841133103,
    ⟨62, 93, 1, by decide, by decide, by decide, by decide⟩,
    rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem lowerZeroMinusOneApply {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d u : ℕ} (fixture : LowerZeroMinusOneFixture) (hu : 0 < u) (hmod : (3 ^ (d + 3) * u) % 4 = 1)
    (hg : TriplingZeroMinusOneTernaryGate fixture.anchor (2 ^ d * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let b := (2 : ℕ) ^ d * u
  let y := (2 : ℕ) ^ 95 * b
  let c := (y - fixture.anchor) / 3 ^ 60
  let r := fixture.binaryResidue
  obtain ⟨hmodC, hplus, hminus⟩ := hg
  change y % 3 ^ 62 = fixture.anchor + 3 ^ 60 at hmodC
  change c % 4782969 ≠ 1 at hplus
  change c % 4782969 ≠ 4782952 at hminus
  have hy : y = fixture.anchor + 3 ^ 60 * (1 + 9 * (y / 3 ^ 62)) := by
    have hs := Nat.mod_add_div y (3 ^ 62)
    rw [hmodC, show (3 : ℕ) ^ 62 = 3 ^ 60 * 9 by decide] at hs
    calc
      y = fixture.anchor + 3 ^ 60 + 3 ^ 60 * 9 * (y / 3 ^ 62) := hs.symm
      _ = _ := by ring
  have hc : c = 1 + 9 * (y / 3 ^ 62) := by
    dsimp only [c]
    rw [show y - fixture.anchor = 3 ^ 60 * (1 + 9 * (y / 3 ^ 62)) by omega,
      Nat.mul_div_cancel_left _ (by positivity)]
  have hcpos : 0 < c := by rw [hc]; omega
  have hc9 : c % 9 = 1 := by rw [hc]; omega
  have hshape : 3 ^ 60 * c + fixture.anchor = y := by rw [hc]; omega
  have hbin : c % 2 ^ 40 = r := by
    have hy0 : y % 2 ^ 40 = 0 := Nat.mod_eq_zero_of_dvd
      ((Nat.pow_dvd_pow 2 (by decide : 40 ≤ 95)).trans (dvd_mul_right _ b))
    have hEq : Nat.ModEq (2 ^ 40) (3 ^ 60 * c + fixture.anchor) (3 ^ 60 * r + fixture.anchor) := by
      change (3 ^ 60 * c + fixture.anchor) % 2 ^ 40 = (3 ^ 60 * r + fixture.anchor) % 2 ^ 40
      rw [hshape, hy0, fixture.binary]
    have hcancel := (Nat.ModEq.add_right_cancel' _ hEq).cancel_left_of_coprime
      (by decide : Nat.Coprime (2 ^ 40) (3 ^ 60))
    exact (show c % 2 ^ 40 = r % 2 ^ 40 from hcancel).trans (Nat.mod_eq_of_lt fixture.binary_lt)
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 2 ^ 40), hbin]
    exact fixture.mod4
  have h16 : c % 16 ≠ 1 := by
    intro hh
    apply h4
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16), hh]
  have h13 : c % 8192 ≠ 2031 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 8192 ∣ 2 ^ 40), hbin]
    exact fixture.mod13
  have h18 : c % 262144 ≠ 194543 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 262144 ∣ 2 ^ 40), hbin]
    exact fixture.mod18
  have hex : extendedTriplingWeight c = c := by
    have h40 : c % 1099511627776 = r := hbin
    have hr40 : r ≠ 0 ∧ r ≠ 1099511627775 ∧ r ≠ 1099511627768 ∧ r ≠ 1099511627759 := fixture.mod40
    simp only [extendedTriplingWeight, h13, h16, hplus, hminus, h40, hr40.1,
      hr40.2.1, hr40.2.2.1, hr40.2.2.2, ite_false, one_mul]
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hprice := (hW.2.2 c hex (Or.inl h4) h18).trans_lt
    ((triplingZeroMinusOneCofactor_cost hbpos hshape (by decide)).trans_le
      ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hscaled : 3 ^ 60 * c + fixture.anchor = 2 ^ (95 + d) * u := by
    simpa only [y, b, ← mul_assoc, ← pow_add] using hshape
  exact triplingAgreement_of_zeroMinusOneCofactor hp fixture.trace (by decide) hu (Or.inr rfl) hmod
    (by rw [fixture.lowerClock]; omega) (by rw [fixture.upperClock]; omega)
    (by rw [fixture.upperClock, fixture.upperExcess]; omega) hscaled hcpos hc9 hprice hbelow

/-- These two admissible ternary classes give the phase-(d+3) return at every lower precision. -/
def TriplingLowerZeroMinusOneCovered (b : ℕ) : Prop :=
  ∃ d u : ℕ, b = 2 ^ d * u ∧ 0 < u ∧ (3 ^ (d + 3) * u) % 4 = 1 ∧
    (TriplingZeroMinusOneTernaryGate lowerZeroMinusOneA.anchor b ∨
      TriplingZeroMinusOneTernaryGate lowerZeroMinusOneB.anchor b)

theorem triplingAgreement_of_lowerZeroMinusOneCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerZeroMinusOneCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, rfl, hu, hmod, hg | hg⟩ := hc
  · exact lowerZeroMinusOneApply hp hW lowerZeroMinusOneA hu hmod hg hbelow
  · exact lowerZeroMinusOneApply hp hW lowerZeroMinusOneB hu hmod hg hbelow

#print axioms triplingAgreement_of_zeroMinusOneCofactor
#print axioms triplingAgreement_of_lowerZeroMinusOneCovered

end CollatzConjecture
