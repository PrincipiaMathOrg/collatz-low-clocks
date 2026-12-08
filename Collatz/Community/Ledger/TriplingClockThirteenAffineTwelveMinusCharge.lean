import Collatz.Community.Ledger.TriplingCrossClockSignedFold
import Collatz.Ledger.TriplingEarlySignedCutoff

/-! The one-helper affine checker verifies the minus-seventeen exception
for the three remaining phase-two depths. -/
namespace CollatzConjecture.TriplingClockThirteenAffineTwelveMinusCharge

private abbrev modulus : ℕ := 3486784401
private abbrev residue : ℕ := 2424404764
private abbrev cofactorPeriod : ℕ := 16384 * modulus

private structure Row where
  depth : ℕ
  cofactorSeed : ℕ
  helperSeed : ℕ
  donor : EarlySignedAffine

private def parent (r : Row) : EarlySignedAffine :=
  ⟨2 ^ r.depth * r.cofactorSeed, 2 ^ r.depth * cofactorPeriod⟩

private def signedSite (r : Row) : EarlySignedAffine :=
  ⟨2 ^ (r.depth - 3) * r.cofactorSeed - 1, 2 ^ (r.depth - 3) * cofactorPeriod⟩

private def comparison (r : Row) : EarlySignedStep :=
  ⟨r.helperSeed, r.depth + 30, 3, 0, true, 1, 20, false⟩

private structure Checked (r : Row) : Prop where
  depth : 6 ≤ r.depth
  positiveSeed : 0 < r.cofactorSeed
  smallSeed : r.cofactorSeed < cofactorPeriod
  upperClock : (3 ^ (r.depth + 2) * r.cofactorSeed) % 16384 = 8193
  ternary : (2 ^ r.depth * r.cofactorSeed) % modulus = residue
  donorPositive : 0 < r.donor.seed
  donorPrice : 38 * r.donor.seed < (parent r).seed
  donorSlope : 38 * r.donor.stride ≤ (parent r).stride
  path : earlySignedCheck (parent r) r.donor 0 (r.depth + 30, 0)
    (signedSite r) [comparison r] = true

private def depth30 : Row :=
  ⟨30, 43167727608193, 17147672728254030140920, ⟨340251915262551524, 450283905890997363⟩⟩

private def depth33 : Row :=
  ⟨33, 23265300158099, 73934075317869762172408, ⟨14853714418184038150, 36472996377170786403⟩⟩

private def depth39 : Row :=
  ⟨39, 14434275322187, 2935695076399352821962232, ⟨248819927287866903395, 984770902183611232881⟩⟩

set_option maxHeartbeats 4000000 in
private theorem depth30Checked : Checked depth30 := by constructor <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem depth33Checked : Checked depth33 := by constructor <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem depth39Checked : Checked depth39 := by constructor <;> decide +kernel

private theorem cofactorCoordinates {r : Row} (ok : Checked r) {B u v : ℕ}
    (base : B = 2 ^ r.depth * u) (physical : 3 ^ (r.depth + 2) * u = 1 + 2 ^ 13 * v)
    (odd : Odd v) (band : B % modulus = residue) :
    ∃ k, u = r.cofactorSeed + cofactorPeriod * k := by
  have bin : 3 ^ (r.depth + 2) * u ≡ 3 ^ (r.depth + 2) * r.cofactorSeed [MOD 16384] := by
    change (3 ^ (r.depth + 2) * u) % 16384 = (3 ^ (r.depth + 2) * r.cofactorSeed) % 16384
    rw [physical, ok.upperClock]
    obtain ⟨j, hj⟩ := odd
    clear * - hj
    omega
  have ter : 2 ^ r.depth * u ≡ 2 ^ r.depth * r.cofactorSeed [MOD modulus] := by
    change (2 ^ r.depth * u) % modulus = (2 ^ r.depth * r.cofactorSeed) % modulus
    rw [← base, band, ok.ternary]
  have uBin := bin.cancel_left_of_coprime ((by decide : Nat.Coprime 16384 3).pow_right (r.depth + 2))
  have uTer := ter.cancel_left_of_coprime ((by decide : Nat.Coprime modulus 2).pow_right r.depth)
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16384 modulus)).mp ⟨uBin, uTer⟩
  change u % cofactorPeriod = r.cofactorSeed % cofactorPeriod at both
  rw [Nat.mod_eq_of_lt ok.smallSeed] at both
  refine ⟨u / cofactorPeriod, ?_⟩
  rw [← both]
  exact (Nat.mod_add_div u cofactorPeriod).symm

private theorem agreement {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {r : Row} (ok : Checked r) {B u v : ℕ}
    (base : B = 2 ^ r.depth * u) (physical : 3 ^ (r.depth + 2) * u = 1 + 2 ^ 13 * v)
    (odd : Odd v) (band : B % modulus = residue) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9 * B - 1) := by
  have hd := ok.depth
  have hu : 0 < u := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at physical
    omega
  obtain ⟨k, hk⟩ := cofactorCoordinates ok base physical odd band
  have bound : (parent r).value k = B := by
    rw [base, hk]
    simp only [parent, EarlySignedAffine.value, Nat.mul_add, mul_assoc]
  have loc : (signedSite r).value k = 2 ^ (r.depth - 3) * u - 1 := by
    have hp : 0 < 2 ^ (r.depth - 3) * r.cofactorSeed :=
      Nat.mul_pos (by positivity) ok.positiveSeed
    rw [hk, Nat.mul_add, ← mul_assoc]
    change 2 ^ (r.depth - 3) * r.cofactorSeed - 1 + 2 ^ (r.depth - 3) * cofactorPeriod * k = _
    omega
  have hRank := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have route := earlySignedCheck_sound hp hw ok.path k bound.le below
  have hdonorPos : 0 < r.donor.value k := ok.donorPositive.trans_le (Nat.le_add_right _ _)
  have hdonorPrice : 38 * r.donor.value k < W B := by
    apply lt_of_lt_of_le _ hRank
    rw [← bound, EarlySignedAffine.value, Nat.mul_add, ← mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le ok.donorPrice (Nat.mul_le_mul_right k ok.donorSlope)
  have terminal := TriplingInitialInterval38.initial_interval hp hw below hdonorPos hdonorPrice
  have lowPrice : 38 * u < W B := by
    apply lt_of_lt_of_le _ hRank
    rw [base]
    exact Nat.mul_lt_mul_of_pos_right
      ((show 38 < (2 : ℕ) ^ 6 by decide).trans_le (Nat.pow_le_pow_right (by decide) hd)) hu
  rw [loc] at route
  exact TriplingCrossClockSignedFold.atOriginalParent hp hw
    TriplingCrossClockSignedFold.clock13 (by decide) base (.inl rfl)
    (by omega : r.depth + 2 = r.depth - 3 + 5) hu odd physical below lowPrice (route.trans terminal)

theorem entire30Phase2Residue2424404764 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B u v : ℕ} (base : B = 2 ^ 30 * u) (physical : 3 ^ 32 * u = 1 + 2 ^ 13 * v)
    (odd : Odd v) (band : B % 3486784401 = 2424404764) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9 * B - 1) := agreement hp hw depth30Checked base physical odd band below

theorem entire33Phase2Residue2424404764 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B u v : ℕ} (base : B = 2 ^ 33 * u) (physical : 3 ^ 35 * u = 1 + 2 ^ 13 * v)
    (odd : Odd v) (band : B % 3486784401 = 2424404764) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9 * B - 1) := agreement hp hw depth33Checked base physical odd band below

theorem entire39Phase2Residue2424404764 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B u v : ℕ} (base : B = 2 ^ 39 * u) (physical : 3 ^ 41 * u = 1 + 2 ^ 13 * v)
    (odd : Odd v) (band : B % 3486784401 = 2424404764) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9 * B - 1) := agreement hp hw depth39Checked base physical odd band below

#print axioms entire30Phase2Residue2424404764
#print axioms entire33Phase2Residue2424404764
#print axioms entire39Phase2Residue2424404764

end CollatzConjecture.TriplingClockThirteenAffineTwelveMinusCharge
