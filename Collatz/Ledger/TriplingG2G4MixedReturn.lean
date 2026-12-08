import Collatz.Ledger.TriplingG2G4NegativeReturn
import Collatz.Ledger.TriplingUpperTwoOddShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

private theorem g2g4MixedLabel {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {a z n : ℕ} (h : shortcutStep^[n] a = z) : P a ↔ P z := by
  subst z
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem g2g4MixedMinusOneLabel {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    (h q : ℕ) {w : ℕ} (hw : 0 < w) :
    P ((TriplingSignedLift.mk 1 h q).value w) ↔ P (3 ^ (h + q) * w - 1) := by
  have ht := adaptive_odd_shift h (3 ^ q * w) (by positivity)
  exact g2g4MixedLabel hp (by
    simpa only [TriplingSignedLift.value, TriplingSignedLift.stride, pow_add, mul_assoc] using ht)

private theorem g2g4MixedLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h16 : c % 16 = 2 ∨ c % 16 = 6) (h81 : c % 81 = 19 ∨ c % 81 = 55) : W c ≤ c := by
  have avoid (m r : ℕ) (hm : 16 ∣ m) (hr : r % 16 ≠ 2) (hs : r % 16 ≠ 6) : c % m ≠ r := by
    intro he
    have h := congrArg (fun n : ℕ => n % 16) he
    rw [Nat.mod_mod_of_dvd _ hm] at h
    omega
  have avoid3 (m r : ℕ) (hm : 81 ∣ m) (hr : r % 81 ≠ 19) (hs : r % 81 ≠ 55) : c % m ≠ r := by
    intro he
    have h := congrArg (fun n : ℕ => n % 81) he
    rw [Nat.mod_mod_of_dvd _ hm] at h
    omega
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (show 4 ∣ 16 by decide)]
    rcases h16 with h | h <;> rw [h] <;> decide
  apply hW.2.2 c _ (Or.inl h4) (avoid 262144 194543 (by decide) (by decide) (by decide))
  simp only [extendedTriplingWeight, show c % 16 ≠ 1 by omega,
    avoid 8192 2031 (by decide) (by decide) (by decide),
    avoid3 4782969 1 (by decide) (by decide) (by decide),
    avoid3 4782969 4782952 (by decide) (by decide) (by decide),
    avoid 1099511627776 1099511627759 (by decide) (by decide) (by decide),
    avoid 1099511627776 1099511627768 (by decide) (by decide) (by decide),
    avoid 1099511627776 1099511627775 (by decide) (by decide) (by decide),
    avoid 1099511627776 0 (by decide) (by decide) (by decide), ite_false, one_mul]

private theorem g2g4MixedProtectedHelper {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {a : TriplingSignedLift} {w : ℕ} (ho : a.offset = 26 ∨ a.offset = 62)
    (hH : 4 ≤ a.twos) (hQ : 4 ≤ a.threes) (ha : a.offset < a.stride * w) :
    0 < a.value w ∧ a.value w % 9 = 1 ∧ W (a.value w) ≤ a.value w := by
  have he : a.offset + a.value w = a.stride * w := by unfold TriplingSignedLift.value; omega
  have hb : 16 ∣ a.stride * w :=
    (Nat.pow_dvd_pow 2 hH).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have ht : 81 ∣ a.stride * w :=
    (Nat.pow_dvd_pow 3 hQ).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  obtain ⟨v, hv⟩ := hb
  obtain ⟨z, hz⟩ := ht
  have h16 : a.value w % 16 = 2 ∨ a.value w % 16 = 6 := by rw [← he] at hv; omega
  have h81 : a.value w % 81 = 19 ∨ a.value w % 81 = 55 := by rw [← he] at hz; omega
  have h9 : a.value w % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (show 9 ∣ 81 by decide)]
    rcases h81 with h | h <;> rw [h]
  exact ⟨Nat.sub_pos_of_lt ha, h9, g2g4MixedLight hW h16 h81⟩

/-- A signed comparison attaches a phase of any of the three negative cycles
to a phase of the cycle at `-1`. -/
theorem triplingNegativePhase_of_signedComparison {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {W : ℕ → ℕ} {b : ℕ} (s : TriplingSignedBasin)
    {c : TriplingSignedLift} {h q H Q R E w lc lo rc ro : ℕ} (hw : 0 < w)
    (left : TriplingSignedLanding c ⟨s.offset, H, Q⟩ lc lo)
    (right : TriplingSignedLanding c.upper ⟨1, R, E⟩ rc ro)
    (hq : 3 ≤ q) (hQ : 3 ≤ Q) (hindex : s.index h q = s.index H Q)
    (hc : 0 < c.value w) (hmod : c.value w % 9 = 1) (hprice : W (c.value w) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((TriplingSignedLift.mk s.offset h q).value w) ↔ P (3 ^ (R + E) * w - 1) := by
  have hjoin := triplingSignedBasin_label hp s hw hq hQ hindex
  have hl := g2g4MixedLabel hp (triplingSignedLanding_replay left hw)
  have hr := g2g4MixedLabel hp (triplingSignedLanding_replay right hw)
  have hpay := hbelow _ hc hmod hprice
  rw [← c.upper_value] at hpay
  exact hjoin.trans (hl.symm.trans (hpay.trans (hr.trans (g2g4MixedMinusOneLabel hp R E hw))))

/-- The two signed integer anchors used when the normalized upper arm joins
the negative cycles at `-5` and `-17`. -/
structure TriplingG2G4MixedAnchor where
  cycle : TriplingSignedBasin
  offset : ℕ
  leftClock : ℕ
  leftOdds : ℕ
  rightClock : ℕ
  rightOdds : ℕ
  protectedOffset : offset = 26 ∨ offset = 62
  leftTrace : TriplingSignedClock offset cycle.offset leftClock leftOdds
  rightTrace : TriplingSignedClock (9 * offset + 1) 1 rightClock rightOdds

def triplingG2G4AnchorFive : TriplingG2G4MixedAnchor :=
  ⟨.minusFive, 26, 7, 3, 11, 2, by decide, by decide, by decide⟩

def triplingG2G4AnchorSeventeen : TriplingG2G4MixedAnchor :=
  ⟨.minusSeventeen, 62, 5, 2, 17, 5, by decide, by decide, by decide⟩

/-- A clock-five profile with a paid exit from a nontrivial signed cycle.
The target phase in the shared profile is the output phase of that exit. -/
structure TriplingG2G4MixedProfile where
  base : TriplingG2G4NegativeProfile
  mixed : TriplingG2G4MixedAnchor
  minDepth : ℕ
  helperTwos : ℕ
  helperThrees : ℕ
  ternarySeed : ℕ

namespace TriplingG2G4MixedProfile

abbrev Valid (p : TriplingG2G4MixedProfile) : Prop :=
  let a := p.base
  let D := a.depth
  let o := a.odds
  let C := a.offset
  let s := a.lowerHalvings
  let k := a.helperHalvings
  let j := a.targetPhase
  let A := p.mixed
  let H := p.helperTwos
  let Q := p.helperThrees
  let q := D + 2 - o
  (3 ^ (D + 2) * a.seed + 11) % 32 = 16 ∧
  32 * shortcutStep^[5] a.seed = 3 ^ o * a.seed + C ∧
  shortcutSlope 5 a.seed = 3 ^ o ∧
  1 ≤ o ∧ o ≤ D + 2 ∧ 16 * a.anchor + 11 = 3 ^ q * C ∧
  TriplingSignedClock a.anchor A.cycle.offset a.clock a.anchorOdds ∧
  a.clock ≤ s + 1 ∧ a.anchor < 2 ^ (s + 1) * 3 ^ q ∧
  A.leftClock ≤ H ∧ A.rightClock ≤ H ∧
  4 ≤ H ∧ 4 ≤ Q ∧ 3 ≤ q + a.anchorOdds ∧
  A.offset < 2 ^ H * 3 ^ Q ∧ 9 * A.offset + 1 < 2 ^ H * 3 ^ (Q + 2) ∧
  A.cycle.index (s + 1 - a.clock) (q + a.anchorOdds) =
    A.cycle.index (H - A.leftClock) (Q + A.leftOdds) ∧
  H - A.rightClock + (Q + 2 + A.rightOdds) = j ∧ k + 2 ≤ j ∧
  (a.residueMultiplier * (32 * 2 ^ s)) % 9 = 2 ^ k % 9 ∧
  (a.residueMultiplier * (3 ^ o * p.ternarySeed + C)) % 9 = 1

abbrev Budget (p : TriplingG2G4MixedProfile) (d : ℕ) : Prop :=
  let a := p.base
  let o := a.odds
  let C := a.offset
  let s := a.lowerHalvings
  let k := a.helperHalvings
  let j := a.targetPhase
  3 ^ o * (2 ^ p.helperTwos * 3 ^ p.helperThrees) + 2 ^ d * C < 2 ^ (d + s + 5) ∧
  1048576 * 3 ^ o * 2 ^ k + 2 ^ d * C < 2 ^ (d + s + 5) ∧
  (k + 2 = j ∨ (8 ≤ k + 2 ∧
    1048576 * 3 ^ o * (648 * 2 ^ (j - 1)) + 2 ^ d * C < 2 ^ (d + s + 5)))

end TriplingG2G4MixedProfile

private theorem g2g4MixedPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d u C o s w K M : ℕ} (hw : 0 < w) (hshape : 32 * (2 ^ s * w) = 3 ^ o * u + C)
    (hcost : M * 3 ^ o * K + 2 ^ d * C < 2 ^ (d + s + 5)) : M * (K * w) < W (2 ^ d * u) := by
  have hscale : 3 ^ o * (2 ^ d * u) + 2 ^ d * C = 2 ^ (d + s + 5) * w := calc
    _ = 2 ^ d * (3 ^ o * u + C) := by ring
    _ = _ := by rw [← hshape, pow_add, pow_add]; ring
  have hprod : 3 ^ o * (M * (K * w)) + 2 ^ d * C ≤ (M * 3 ^ o * K + 2 ^ d * C) * w := by
    rw [Nat.add_mul, show (3 : ℕ) ^ o * (M * (K * w)) = (M * 3 ^ o * K) * w by ring]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hw) _
  have hlt := hprod.trans_lt (Nat.mul_lt_mul_of_pos_right hcost hw)
  rw [← hscale] at hlt
  exact (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hlt)).trans_le
    ((extendedTriplingWeight_ge _).trans (hW.1 _))

private theorem g2g4MixedBudget_mono {d e s C K : ℕ} (hde : d ≤ e)
    (h : K + 2 ^ d * C < 2 ^ (d + s + 5)) : K + 2 ^ e * C < 2 ^ (e + s + 5) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hde
  calc
    _ ≤ 2 ^ n * (K + 2 ^ d * C) := by
      rw [Nat.mul_add, show (2 : ℕ) ^ n * (2 ^ d * C) = 2 ^ (d + n) * C by rw [pow_add]; ring]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
    _ < 2 ^ n * 2 ^ (d + s + 5) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by rw [← pow_add, show n + (d + s + 5) = d + n + s + 5 by omega]

private theorem g2g4MixedUpperLabel {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {d D u X : ℕ} (hu : 0 < u) (hphase : D = d + 2 ∨ D = d + 3)
    (hX : 3 ^ (D + 2) * u + 11 = 16 * X) : P (9 * (2 ^ d * u) - 1) ↔ P X := by
  obtain ⟨v, hv, _, _, ht, _⟩ := triplingTwoOddShallow_prefix (D := D) (u := u) (g := 2)
    (G := 4) (X := X) hu (by decide) (by decide) (by exact hX)
  have ht' : shortcutStep^[2] v = X := by simpa using ht
  exact (triplingUpperHalving_upperLabel hp hu (by decide) hphase hv).trans (g2g4MixedLabel hp ht')

/-- A protected mixed-basin comparison and the shared phase window discharge
the shortest two-odd upper family's normalized tail. -/
theorem triplingAgreement_of_g2G4MixedReturn {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    (p : TriplingG2G4MixedProfile) (hv : p.Valid) {d u : ℕ}
    (hphase : p.base.depth = d + 2 ∨ p.base.depth = d + 3)
    (hu : 0 < u) (hseed : u % 32 = p.base.seed) (hu3 : 2 ≤ p.base.odds ∨ u % 3 = p.ternarySeed)
    (hdiv : 2 ^ p.base.lowerHalvings ∣ shortcutStep^[5] u) (hbudget : p.Budget d)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let a := p.base
  let A := p.mixed
  let q := a.depth + 2 - a.odds
  let s := a.lowerHalvings
  let k := a.helperHalvings
  let j := a.targetPhase
  obtain ⟨hs32, hstep, hslope, ho1, hoD, haEq, ht, hcl, haPos, hLc, hRc, hH, hQ, hq,
    hleftPos, hrightPos, hindex, hJ, hK, hmod, hmodC⟩ := hv
  obtain ⟨hprice, hpriceEven, hpriceWindow⟩ := hbudget
  obtain ⟨w, hw⟩ := hdiv
  have hshape : 32 * (2 ^ s * w) = 3 ^ a.odds * u + a.offset := by
    let z := u / 32
    have hform : u = a.seed + 2 ^ 5 * z := by
      have h := Nat.mod_add_div u 32
      rw [hseed] at h
      exact h.symm
    rw [← hw, hform, shortcutIterate_add_pow, Nat.mul_add 32, hstep, hslope]
    ring
  have hwpos : 0 < w := by
    by_contra! h
    have hw0 : w = 0 := by omega
    rw [hw0, mul_zero, mul_zero] at hshape
    have hp := Nat.mul_pos (by positivity : 0 < (3 : ℕ) ^ a.odds) hu
    omega
  let N := 3 ^ (a.depth + 2) * u + 11
  let X := N / 16
  have hX : 3 ^ (a.depth + 2) * u + 11 = 16 * X := by
    have hs : u ≡ a.seed [MOD 32] := hseed.trans
      (Nat.mod_eq_of_lt (hseed ▸ Nat.mod_lt u (by decide))).symm
    have hn := (hs.mul_left (3 ^ (a.depth + 2))).add_right 11
    change N % 32 = (3 ^ (a.depth + 2) * a.seed + 11) % 32 at hn
    have hN16 : N % 16 = 0 := by
      rw [← Nat.mod_mod_of_dvd N (by decide : 16 ∣ 32), hn.trans hs32]
    have h := Nat.mod_add_div N 16
    rw [hN16, zero_add] at h
    exact h.symm
  let L : TriplingSignedLift := ⟨a.anchor, s + 1, q⟩
  let Z : TriplingSignedLift := ⟨A.cycle.offset, s + 1 - a.clock, q + a.anchorOdds⟩
  have hLvalue : L.value w = X := by
    have hf : 16 * (L.stride * w) = 3 ^ q * (32 * (2 ^ s * w)) := by
      simp only [L, TriplingSignedLift.stride, pow_add]; ring
    have hqEq : 3 ^ q * (3 ^ a.odds * u) = 3 ^ (a.depth + 2) * u := by
      rw [← mul_assoc, ← pow_add, show q + a.odds = a.depth + 2 by dsimp [q, a]; omega]
    rw [hshape, mul_add, hqEq] at hf
    change 16 * a.anchor + 11 = 3 ^ q * a.offset at haEq
    change L.stride * w - a.anchor = X
    omega
  have hLanding : TriplingSignedLanding L Z a.clock a.anchorOdds :=
    ⟨haPos, (Nat.add_sub_of_le hcl).symm, rfl, ht⟩
  let c : TriplingSignedLift := ⟨A.offset, p.helperTwos, p.helperThrees⟩
  have hcLeft : TriplingSignedLanding c
      ⟨A.cycle.offset, p.helperTwos - A.leftClock, p.helperThrees + A.leftOdds⟩ A.leftClock A.leftOdds :=
    ⟨hleftPos, (Nat.add_sub_of_le hLc).symm, rfl, A.leftTrace⟩
  have hcRight : TriplingSignedLanding c.upper
      ⟨1, p.helperTwos - A.rightClock, p.helperThrees + 2 + A.rightOdds⟩ A.rightClock A.rightOdds :=
    ⟨hrightPos, (Nat.add_sub_of_le hRc).symm, rfl, A.rightTrace⟩
  have ⟨hcPos, hcMod, hcLight⟩ := g2g4MixedProtectedHelper hW (a := c)
    A.protectedOffset hH hQ (hleftPos.trans_le (Nat.le_mul_of_pos_right _ hwpos))
  have hcCoef : 1 * 3 ^ a.odds * c.stride + 2 ^ d * a.offset < 2 ^ (d + s + 5) := by
    simpa only [one_mul, c, TriplingSignedLift.stride] using hprice
  have hcPrice : W (c.value w) < W (2 ^ d * u) := hcLight.trans_lt
    ((Nat.sub_le _ _).trans_lt
      (by simpa only [one_mul] using g2g4MixedPrice hW hwpos hshape hcCoef))
  have hQ' : 3 ≤ p.helperThrees + A.leftOdds := by omega
  have hUpper := g2g4MixedUpperLabel hp hu hphase hX
  have hTarget := g2g4MixedLabel hp (triplingSignedLanding_replay hLanding hwpos)
  rw [hLvalue] at hTarget
  have hbridge := triplingNegativePhase_of_signedComparison hp A.cycle hwpos
    hcLeft hcRight hq hQ' hindex hcPos hcMod hcPrice hbelow
  rw [hJ] at hbridge
  have hUpperPhase : P (9 * (2 ^ d * u) - 1) ↔ P (3 ^ j * w - 1) :=
    hUpper.trans (hTarget.trans hbridge)
  have huMod : 3 ^ a.odds * u ≡ 3 ^ a.odds * p.ternarySeed [MOD 9] := by
    rcases hu3 with hh | hh
    · have hz : 3 ^ a.odds % 9 = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 hh)
      unfold Nat.ModEq
      rw [Nat.mul_mod, Nat.mul_mod (3 ^ a.odds) p.ternarySeed, hz, zero_mul, zero_mul]
    · have hmul : (3 : ℕ) ^ a.odds = 3 * 3 ^ (a.odds - 1) := by
        rw [← pow_succ', show a.odds - 1 + 1 = a.odds by dsimp [a]; omega]
      have hm : u ≡ p.ternarySeed [MOD 3] := hh.trans
        (Nat.mod_eq_of_lt (hh ▸ Nat.mod_lt u (by decide))).symm
      rw [hmul, mul_assoc, mul_assoc]
      exact (hm.mul_left _).mul_left' 3
  have hwordMod : (32 * 2 ^ s * w) ≡ 3 ^ a.odds * p.ternarySeed + a.offset [MOD 9] := by
    rw [mul_assoc, hshape]
    exact huMod.add_right _
  have hmodEven : (2 ^ k * w) % 9 = 1 := by
    change 2 ^ k * w ≡ 1 [MOD 9]
    change (a.residueMultiplier * (32 * 2 ^ s)) ≡ 2 ^ k [MOD 9] at hmod
    calc
      _ ≡ (a.residueMultiplier * (32 * 2 ^ s)) * w [MOD 9] := hmod.symm.mul_right _
      _ ≡ a.residueMultiplier * (3 ^ a.odds * p.ternarySeed + a.offset) [MOD 9] := by
        rw [mul_assoc]
        exact hwordMod.mul_left _
      _ ≡ 1 [MOD 9] := hmodC
  have heven := hbelow (2 ^ k * w) (by positivity) hmodEven
    ((hW.2.1 (2 ^ k * w)).trans_lt (g2g4MixedPrice hW hwpos hshape hpriceEven))
  have he := g2g4MixedMinusOneLabel hp k 2 hwpos
  have heq : (TriplingSignedLift.mk 1 k 2).value w = 9 * (2 ^ k * w) - 1 := by
    simp only [TriplingSignedLift.value, TriplingSignedLift.stride]; ring_nf
  rw [heq] at he
  have hcost : k + 2 = j ∨ (8 ≤ k + 2 ∧ 1048576 * (648 * 2 ^ (j - 1) * w) < W (2 ^ d * u)) := by
    rcases hpriceWindow with hz | ⟨hi, hh⟩
    · exact Or.inl hz
    · exact Or.inr ⟨hi, g2g4MixedPrice hW hwpos hshape hh⟩
  have hwindow := triplingNegativePhase_capWindow hp hW hwpos hK hcost hbelow
  have hLower := (g2g4MixedLabel hp (shortcutFork_halvings d u)).trans
    ((g2g4MixedLabel hp hw).trans (g2g4MixedLabel hp (shortcutFork_halvings s w)))
  have hInit := (g2g4MixedLabel hp (shortcutFork_halvings k w)).symm
  exact hLower.trans (hInit.trans (heven.trans (he.trans (hwindow.trans hUpperPhase.symm))))


/-- The profiles whose protected exit and full-cap phase window fit the exact affine budget. -/
def triplingG2G4MixedProfiles : List TriplingG2G4MixedProfile :=
  [⟨⟨8, 29, 3, 49, 6697, 34, 15, 34, 19, 21, 7⟩, triplingG2G4AnchorFive, 5, 11, 17, 0⟩,
   ⟨⟨9, 31, 5, 211, 9613, 98, 55, 97, 76, 78, 7⟩, triplingG2G4AnchorFive, 6, 67, 18, 0⟩,
   ⟨⟨10, 21, 1, 1, 11071, 41, 20, 63, 36, 43, 7⟩, triplingG2G4AnchorSeventeen, 8, 17, 36, 1⟩,
   ⟨⟨11, 7, 4, 73, 89803, 41, 17, 44, 25, 27, 1⟩, triplingG2G4AnchorFive, 8, 11, 23, 0⟩,
   ⟨⟨12, 13, 2, 11, 365365, 92, 49, 91, 65, 70, 5⟩, triplingG2G4AnchorSeventeen, 9, 49, 31, 0⟩,
   ⟨⟨13, 15, 4, 65, 719659, 36, 12, 35, 21, 23, 5⟩, triplingG2G4AnchorFive, 10, 16, 14, 0⟩,
   ⟨⟨14, 5, 2, 19, 5679775, 150, 82, 149, 130, 133, 1⟩, triplingG2G4AnchorFive, 11, 127, 13, 0⟩,
   ⟨⟨15, 23, 3, 19, 5679775, 150, 82, 149, 130, 132, 1⟩, triplingG2G4AnchorFive, 12, 124, 15, 0⟩,
   ⟨⟨16, 29, 3, 49, 43943527, 118, 60, 117, 102, 104, 7⟩, triplingG2G4AnchorFive, 13, 103, 8, 0⟩,
   ⟨⟨18, 21, 1, 1, 72641341, 125, 65, 124, 119, 121, 4⟩, triplingG2G4AnchorSeventeen, 15, 126, 5, 2⟩,
   ⟨⟨18, 21, 1, 1, 72641341, 125, 65, 124, 115, 117, 7⟩, triplingG2G4AnchorSeventeen, 16, 115, 12, 1⟩,
   ⟨⟨20, 13, 2, 11, 2397164275, 73, 29, 72, 64, 66, 5⟩, triplingG2G4AnchorSeventeen, 17, 71, 5, 0⟩,
   ⟨⟨22, 5, 2, 19, 37265008285, 218, 118, 217, 204, 209, 1⟩, triplingG2G4AnchorSeventeen, 19, 214, 5, 0⟩,
   ⟨⟨23, 23, 3, 19, 37265008285, 218, 118, 217, 198, 205, 1⟩, triplingG2G4AnchorSeventeen, 20, 203, 12, 0⟩,
   ⟨⟨24, 29, 3, 49, 288313485157, 118, 52, 117, 102, 106, 7⟩, triplingG2G4AnchorFive, 21, 109, 4, 0⟩,
   ⟨⟨26, 21, 1, 1, 476599842811, 125, 57, 124, 119, 121, 4⟩, triplingG2G4AnchorSeventeen, 23, 126, 5, 2⟩,
   ⟨⟨26, 21, 1, 1, 476599842811, 125, 57, 124, 115, 121, 7⟩, triplingG2G4AnchorSeventeen, 24, 126, 5, 1⟩,
   ⟨⟨27, 7, 4, 73, 3865754280583, 182, 90, 181, 162, 166, 1⟩, triplingG2G4AnchorFive, 24, 169, 4, 0⟩,
   ⟨⟨28, 13, 2, 11, 15727794812785, 325, 180, 324, 310, 313, 5⟩, triplingG2G4AnchorSeventeen, 25, 313, 10, 0⟩,
   ⟨⟨30, 5, 2, 19, 244495719362395, 242, 124, 241, 222, 224, 1⟩, triplingG2G4AnchorFive, 27, 226, 5, 0⟩,
   ⟨⟨31, 23, 3, 19, 244495719362395, 242, 124, 241, 222, 224, 1⟩, triplingG2G4AnchorFive, 28, 226, 5, 0⟩,
   ⟨⟨32, 29, 3, 49, 1891624776119587, 145, 61, 144, 129, 131, 7⟩, triplingG2G4AnchorFive, 29, 133, 5, 0⟩,
   ⟨⟨33, 31, 5, 211, 2715189304498183, 231, 116, 230, 215, 219, 7⟩, triplingG2G4AnchorSeventeen, 30, 225, 4, 0⟩,
   ⟨⟨34, 21, 1, 1, 3126971568687481, 293, 155, 292, 281, 287, 4⟩, triplingG2G4AnchorSeventeen, 31, 291, 6, 2⟩,
   ⟨⟨34, 21, 1, 1, 3126971568687481, 293, 155, 292, 283, 287, 7⟩, triplingG2G4AnchorSeventeen, 32, 291, 6, 1⟩,
   ⟨⟨35, 7, 4, 73, 25363213834909573, 304, 159, 303, 278, 281, 1⟩, triplingG2G4AnchorFive, 32, 283, 5, 0⟩,
   ⟨⟨37, 15, 4, 65, 203253151964686309, 223, 106, 222, 202, 205, 5⟩, triplingG2G4AnchorFive, 34, 208, 4, 0⟩,
   ⟨⟨40, 29, 3, 49, 12410950156120614817, 297, 150, 296, 281, 286, 7⟩, triplingG2G4AnchorSeventeen, 37, 291, 5, 0⟩,
   ⟨⟨42, 21, 1, 1, 20516060462158567351, 293, 147, 292, 281, 287, 4⟩, triplingG2G4AnchorSeventeen, 39, 291, 6, 2⟩]

private theorem g2g4MixedProfiles_valid (p : TriplingG2G4MixedProfile)
    (h : p ∈ triplingG2G4MixedProfiles) : p.Valid ∧ p.Budget p.minDepth := by
  simp only [triplingG2G4MixedProfiles, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Fifty unbounded short upper branches covered by the mixed signed exit. -/
def TriplingG2G4MixedCovered (b : ℕ) : Prop :=
  ∃ d u : ℕ, ∃ p ∈ triplingG2G4MixedProfiles,
    b = 2 ^ d * u ∧ 0 < u ∧ p.minDepth ≤ d ∧ d ≤ 39 ∧
    (p.base.depth = d + 2 ∨ p.base.depth = d + 3) ∧
    u % 32 = p.base.seed ∧ (2 ≤ p.base.odds ∨ u % 3 = p.ternarySeed) ∧
    2 ^ p.base.lowerHalvings ∣ shortcutStep^[5] u

theorem triplingAgreement_of_g2G4MixedCovered {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (h : TriplingG2G4MixedCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, p, hpList, rfl, hu, hd, _, hphase, hseed, hu3, hdiv⟩ := h
  obtain ⟨hv, hc, he, hw⟩ := g2g4MixedProfiles_valid p hpList
  have hbudget : p.Budget d := ⟨g2g4MixedBudget_mono hd hc, g2g4MixedBudget_mono hd he,
    hw.imp_right (fun ⟨hi, h⟩ => ⟨hi, g2g4MixedBudget_mono hd h⟩)⟩
  exact triplingAgreement_of_g2G4MixedReturn hp hW p hv hphase hu hseed hu3 hdiv hbudget hbelow

#print axioms triplingNegativePhase_of_signedComparison
#print axioms triplingAgreement_of_g2G4MixedReturn
#print axioms triplingAgreement_of_g2G4MixedCovered

end CollatzConjecture
