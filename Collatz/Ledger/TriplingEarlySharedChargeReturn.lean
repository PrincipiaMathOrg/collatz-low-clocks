import Collatz.Ledger.TriplingEarlySharedReturn

namespace CollatzConjecture

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private structure EarlySharedChargeRow where
  profile : TriplingEarlySharedRow
  charge : ℕ
  binaryModulus : ℕ
  chargedSeed : ℕ
  repair : List TriplingFundedAffineStep
  finish : ℕ × ℕ

private def EarlySharedChargeRow.chargedHelper (r : EarlySharedChargeRow) : EarlySignedAffine :=
  ⟨r.chargedSeed, r.binaryModulus * 4782969⟩

private def EarlySharedChargeRow.chargedUpper (r : EarlySharedChargeRow) : EarlySignedAffine :=
  ⟨9 * r.chargedSeed - 1, 9 * (r.binaryModulus * 4782969)⟩

private def EarlySharedChargeRow.chargedPrice (r : EarlySharedChargeRow) : EarlySignedAffine :=
  ⟨8 * r.chargedSeed, 8 * (r.binaryModulus * 4782969)⟩

private def clockSharedChargeEight : EarlySharedChargeRow :=
  ⟨⟨8, 6, 15, 11, 3, 0, 0, 1, -167, 128, 7093, ⟨59779, 497664⟩⟩,
   1, 2048, 3759413635, [⟨⟨23763207178, 61917364224⟩, false, false, 11, 20⟩], (20, 11)⟩

private def clockSharedChargeNine : EarlySharedChargeRow :=
  ⟨⟨9, 6, 20, 15, 5, 0, 2, 2, -4579, 128, 9038, ⟨135415, 2654208⟩⟩,
   4782952, 32768, 97075138807,
   [⟨⟨3839397580, 6198727824⟩, true, false, 15, 4⟩,
    ⟨⟨86289012262, 139314069504⟩, true, false, 4, 18⟩], (18, 15)⟩

private def EarlySharedChargeRow.certified (r : EarlySharedChargeRow) : Prop :=
  let s := r.profile
  let G := s.clock
  let H := s.helperClock
  let D := s.phase
  let d := s.depth
  let m := s.upperDenominator
  let R := s.residue
  let M := 3 ^ (D + 2)
  let a := s.numerator
  let f := s.helper
  let B := r.binaryModulus
  let S := r.chargedSeed
  let Q := 4782969
  (r.charge = 1 ∨ r.charge = 4782952) ∧
    2 ≤ G ∧ (D = d + 2 ∨ D = d + 3) ∧ 3 ^ D * 128 ≤ 2 ^ (d + G) ∧ R < M ∧
    Nat.ModEq M (2 ^ d + 2 ^ (d + G) * R) (3 ^ D) ∧
    TriplingScaledClockReplay D G 0 s.excess s.landing 1 ∧
    TriplingScaledClockReplay (m + 2) H 0 s.excess s.landing a ∧
    TriplingScaledClockReplay m H 0 0 0 (a - 3 ^ m) ∧
    ((3 : ℤ) ^ (m + 2) * f.seed = a + 2 ^ H * R) ∧ ((3 : ℤ) ^ (m + 2) * f.stride = 2 ^ H * M) ∧
    (0 < f.seed ∧ 8 * f.seed ≤ 128 * R ∧ 8 * f.stride ≤ 128 * M) ∧
    (16 ∣ f.stride ∧ (f.seed % 16 = 3 ∨ f.seed % 16 = 7)) ∧ (27 ∣ f.stride ∧ f.seed % 27 = r.charge % 27) ∧
    (Nat.Coprime B Q ∧ B ∣ f.stride ∧ S % B = f.seed % B ∧ S % Q = r.charge ∧ 0 < S ∧ S < B * Q) ∧
    triplingFundedAffineCheck r.chargedPrice r.chargedUpper r.finish r.chargedHelper r.repair = true

private theorem clockSharedChargeEight_checked : clockSharedChargeEight.certified := by
  unfold EarlySharedChargeRow.certified
  decide

private theorem clockSharedChargeNine_checked : clockSharedChargeNine.certified := by
  unfold EarlySharedChargeRow.certified
  decide

private theorem sharedChargeAvoid {c m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) :
    c % m ≠ r := by
  intro he
  exact hr ((Nat.mod_mod_of_dvd c hm).symm.trans (congrArg (· % n) he))

private theorem sharedChargeLightRank {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h16 : c % 16 = 3 ∨ c % 16 = 7) (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) :
    W c ≤ c := by
  have avoid {m r : ℕ} (hm : 16 ∣ m) (hr : r % 16 ≠ 3 ∧ r % 16 ≠ 7) : c % m ≠ r := by
    apply sharedChargeAvoid hm
    rcases h16 with h | h
    · rw [h]; exact hr.1.symm
    · rw [h]; exact hr.2.symm
  have h0 : c % 1099511627776 ≠ 0 := avoid (by decide) (by decide)
  have h8 : c % 1099511627776 ≠ 1099511627768 := avoid (by decide) (by decide)
  have hb1 : c % 1099511627776 ≠ 1099511627775 := avoid (by decide) (by decide)
  have hb17 : c % 1099511627776 ≠ 1099511627759 := avoid (by decide) (by decide)
  have h13 : c % 8192 ≠ 2031 := avoid (by decide) (by decide)
  have h18 : c % 262144 ≠ 194543 := avoid (by decide) (by decide)
  have h16' : c % 16 ≠ 1 := by rcases h16 with h | h <;> rw [h] <;> decide
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16)]
    rcases h16 with h | h <;> rw [h] <;> decide
  have he : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h0, h8, hb1, hb17, h16', h13, h1, h17, ite_false, one_mul]
  exact hW.2.2 c he (Or.inl h4) h18

private theorem sharedChargeRawResidue {d D G u V R : ℕ} (hshape : 3 ^ D * u = 1 + 2 ^ G * V)
    (hadm : (2 ^ d * u) % 9 = 1) (hcoef : 3 ^ D * 128 ≤ 2 ^ (d + G))
    (hseed : R < 3 ^ (D + 2)) (hmod : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + G) * R) (3 ^ D)) :
    V % (3 ^ (D + 2)) = R ∧ 128 * V ≤ 2 ^ d * u := by
  let b := 2 ^ d * u
  have hraw : 3 ^ D * b = 2 ^ d + 2 ^ (d + G) * V := by
    dsimp only [b]
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hmod' : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + G) * V) (3 ^ D) := by
    have hB : b = 1 + 9 * (b / 9) := by
      change b % 9 = 1 at hadm
      rw [← hadm]
      exact (Nat.mod_add_div _ _).symm
    change (2 ^ d + 2 ^ (d + G) * V) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hraw, hB, show 3 ^ D * (1 + 9 * (b / 9)) = 3 ^ D + 3 ^ (D + 2) * (b / 9) by
      rw [pow_add]
      ring, Nat.add_mul_mod_self_left]
  have hcop := ((by decide : Nat.Coprime 3 2).pow_left (D + 2)).pow_right (d + G)
  have hV : V % (3 ^ (D + 2)) = R % (3 ^ (D + 2)) :=
    (Nat.ModEq.add_left_cancel' (2 ^ d) (hmod'.trans hmod.symm)).cancel_left_of_coprime hcop
  refine ⟨hV.trans (Nat.mod_eq_of_lt hseed), ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right V hcoef).trans (Nat.le_add_left _ _)

private theorem sharedChargeRepairLabel {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (r : EarlySharedChargeRow) {b c : ℕ}
    (hres : c % (r.binaryModulus * 4782969) = r.chargedSeed) (hpos : 0 < r.chargedSeed)
    (hcheck : triplingFundedAffineCheck r.chargedPrice r.chargedUpper r.finish r.chargedHelper r.repair = true)
    (hprice : 8 * c ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P c ↔ P (9 * c - 1) := by
  let j := c / (r.binaryModulus * 4782969)
  have hc : c = r.chargedSeed + (r.binaryModulus * 4782969) * j := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  have hb : r.chargedPrice.value j ≤ b := by
    change 8 * r.chargedSeed + (8 * (r.binaryModulus * 4782969)) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hc]
    exact hprice
  have h := triplingAgreement_of_fundedAffineCheck hp hW hcheck hb hbelow
  have hQ : r.chargedUpper.value j = 9 * c - 1 := by
    change 9 * r.chargedSeed - 1 + (9 * (r.binaryModulus * 4782969)) * j = 9 * c - 1
    rw [hc, mul_add, mul_assoc]
    omega
  have hc' : r.chargedHelper.value j = c := hc.symm
  simpa only [hc', hQ] using h

private theorem sharedChargeFromRow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (r : EarlySharedChargeRow) (hr : r.certified) {u V : ℕ}
    (hshape : 3 ^ r.profile.phase * u = 1 + 2 ^ r.profile.clock * V)
    (hadm : (2 ^ r.profile.depth * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ r.profile.depth * u)) :
    P (2 ^ r.profile.depth * u) ↔ P (9 * (2 ^ r.profile.depth * u) - 1) := by
  obtain ⟨hcharge, hG, hphase, hcoeff, hseed, hmod, href, hleft, hright, hfseed, hfstride,
    ⟨hpos, hpriceSeed, hpriceStride⟩, ⟨h16stride, h16seed⟩, ⟨h27stride, h27seed⟩,
    ⟨hcop, hbstride, hbseed, hqseed, hqpos, hqlt⟩, hcheck⟩ := hr
  let s := r.profile
  let M := 3 ^ (s.phase + 2)
  let b := 2 ^ s.depth * u
  obtain ⟨hVres,hVprice⟩ := sharedChargeRawResidue hshape hadm hcoeff hseed hmod
  let j := V / M
  let c := s.helper.value j
  have hV : V = s.residue + M * j := by
    rw [← hVres]
    exact (Nat.mod_add_div _ _).symm
  have hcpos : 0 < c := hpos.trans_le (Nat.le_add_right _ _)
  have hprice : 8 * c ≤ b := by
    have hh : 8 * c ≤ 128 * V := by
      rw [hV]
      dsimp only [c, EarlySignedAffine.value]
      calc
        _ = (8 * s.helper.seed) + (8 * s.helper.stride) * j := by ring
        _ ≤ 128 * s.residue + (128 * M) * j :=
          Nat.add_le_add hpriceSeed (Nat.mul_le_mul_right _ hpriceStride)
        _ = _ := by ring
    exact hh.trans hVprice
  have hmodc (q : ℕ) (hq : q ∣ s.helper.stride) : c % q = s.helper.seed % q := by
    dsimp only [c, EarlySignedAffine.value]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hq.trans (dvd_mul_right _ j)), add_zero, Nat.mod_mod]
  have hc16 : c % 16 = 3 ∨ c % 16 = 7 := by rw [hmodc _ h16stride]; exact h16seed
  have hc27 : c % 27 = r.charge % 27 := (hmodc _ h27stride).trans h27seed
  have hpaid : P c ↔ P (9 * c - 1) := by
    by_cases hc : c % 4782969 = r.charge
    · have h2 : Nat.ModEq r.binaryModulus c r.chargedSeed := (hmodc _ hbstride).trans hbseed.symm
      have h3 : Nat.ModEq 4782969 c r.chargedSeed := hc.trans hqseed.symm
      have hm : c % (r.binaryModulus * 4782969) = r.chargedSeed % (r.binaryModulus * 4782969) :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, h3⟩
      have hres := hm.trans (Nat.mod_eq_of_lt hqlt)
      exact sharedChargeRepairLabel hp hW r hres hqpos hcheck hprice hbelow
    have hc9 : c % 9 = 1 := by
      rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 27), hc27]
      rcases hcharge with h | h <;> rw [h]
    have h1 : c % 4782969 ≠ 1 := by
      rcases hcharge with h | h
      · rwa [← h]
      · exact sharedChargeAvoid (by decide : 27 ∣ 4782969) (by rw [hc27, h]; decide)
    have h17 : c % 4782969 ≠ 4782952 := by
      rcases hcharge with h | h
      · exact sharedChargeAvoid (by decide : 27 ∣ 4782969) (by rw [hc27, h]; decide)
      · rwa [← h]
    have hcost := (sharedChargeLightRank hW hc16 h1 h17).trans_lt
      ((show c < b by omega).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
    exact hbelow c hcpos hc9 hcost
  have hcshape : (3 : ℤ) ^ (s.upperDenominator + 2) * (c : ℤ) =
      s.numerator + 2 ^ (s.helperClock + 0) * (V : ℤ) := by
    rw [hV, Nat.add_zero]
    dsimp only [c, EarlySignedAffine.value]
    push_cast
    rw [mul_add, ← mul_assoc, hfseed, hfstride]
    ring
  exact triplingAgreement_of_sharedUpperZero hp hG hphase hshape (Nat.zero_le _) (Nat.zero_le _)
    href hleft hright hcpos hcshape hpaid

def TriplingEarlySharedChargeCovered (d D g : ℕ) : Prop :=
  d = 6 ∧ ((D = 8 ∧ 15 ≤ g) ∨ (D = 9 ∧ 20 ≤ g))

/-- Both shared-reference rows with a possible ternary charge have an
affordable comparison throughout the charged cylinder at all clocks
where the fixed shared reference applies. -/
theorem triplingAgreement_of_earlySharedChargeCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v g : ℕ} (hcover : TriplingEarlySharedChargeCovered d D g)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨rfl, ⟨rfl, hg⟩ | ⟨rfl, hg⟩⟩ := hcover
  · have hs : 3 ^ 8 * u = 1 + 2 ^ 15 * (2 ^ (g - 15) * v) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hg]
      exact hshape
    exact sharedChargeFromRow hp hW clockSharedChargeEight clockSharedChargeEight_checked hs hadm hbelow
  · have hs : 3 ^ 9 * u = 1 + 2 ^ 20 * (2 ^ (g - 20) * v) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hg]
      exact hshape
    exact sharedChargeFromRow hp hW clockSharedChargeNine clockSharedChargeNine_checked hs hadm hbelow

#print axioms triplingAgreement_of_earlySharedChargeCovered

end CollatzConjecture
