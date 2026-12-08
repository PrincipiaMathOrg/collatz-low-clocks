import Collatz.Ledger.TriplingSignedThreeBasin
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

private theorem g2g4Label {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {a z n : ℕ} (h : shortcutStep^[n] a = z) : P a ↔ P z := by
  subst z
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem g2g4MinusOneLabel {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    (h q : ℕ) {w : ℕ} (hw : 0 < w) :
    P ((TriplingSignedLift.mk 1 h q).value w) ↔ P (3 ^ (h + q) * w - 1) := by
  have ht := adaptive_odd_shift h (3 ^ q * w) (by positivity)
  exact g2g4Label hp (by
    simpa only [TriplingSignedLift.value, TriplingSignedLift.stride, pow_add, mul_assoc] using ht)

private theorem g2g4EvenHelper {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {W : ℕ → ℕ} {b k w : ℕ} (hw : 0 < w) (hmod : (2 ^ k * w) % 9 = 1)
    (hprice : W (2 ^ k * w) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P w ↔ P (3 ^ (k + 2) * w - 1) := by
  have he := g2g4Label hp (shortcutFork_halvings k w)
  have hc := hbelow (2 ^ k * w) (by positivity) hmod hprice
  have ha := g2g4MinusOneLabel hp k 2 hw
  have hshape : (TriplingSignedLift.mk 1 k 2).value w = 9 * (2 ^ k * w) - 1 := by
    simp only [TriplingSignedLift.value, TriplingSignedLift.stride]
    ring_nf
  rw [hshape] at ha
  exact he.symm.trans (hc.trans ha)

private theorem g2g4PayMinusTwentySix {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {W : ℕ → ℕ} {b h p w : ℕ} (hw : 0 < w) (hp2 : 2 ≤ p)
    (hleft : 7 ≤ h) (hright : 11 ≤ h)
    (hprice : W ((TriplingSignedLift.mk 26 h p).value w) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((TriplingSignedLift.mk 5 (h - 7) (p + 3)).value w) ↔
      P (3 ^ (h - 11 + (p + 4)) * w - 1) := by
  let c : TriplingSignedLift := ⟨26, h, p⟩
  have hlo : 26 < c.stride := by
    exact (by decide : 26 < 2 ^ 11).trans_le
      ((Nat.pow_le_pow_right (by decide) hright).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have hhi : 235 < c.upper.stride := by
    exact (by decide : 235 < 2 ^ 11).trans_le
      ((Nat.pow_le_pow_right (by decide) hright).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have hpos : 0 < c.value w := Nat.sub_pos_of_lt (hlo.trans_le (Nat.le_mul_of_pos_right _ hw))
  have hm : c.value w % 9 = 1 := by
    have hd : (9 : ℕ) ∣ 3 ^ p := Nat.pow_dvd_pow 3 hp2
    obtain ⟨z, hz⟩ := hd
    change (2 ^ h * 3 ^ p * w - 26) % 9 = 1
    rw [hz, show (2 : ℕ) ^ h * (9 * z) * w = 9 * (2 ^ h * z * w) by ring]
    have hpos' : 26 < 9 * (2 ^ h * z * w) := by
      have ht : 26 < c.stride * w := hlo.trans_le (Nat.le_mul_of_pos_right _ hw)
      simpa only [TriplingSignedLift.stride, c, hz,
        show (2 : ℕ) ^ h * (9 * z) * w = 9 * (2 ^ h * z * w) by ring] using ht
    omega
  have hL : TriplingSignedLanding c ⟨5, h - 7, p + 3⟩ 7 3 :=
    ⟨hlo, by dsimp [c]; omega, rfl, by change TriplingSignedClock 26 5 7 3; decide⟩
  have hR : TriplingSignedLanding c.upper ⟨1, h - 11, p + 4⟩ 11 2 :=
    ⟨hhi, by dsimp [c, TriplingSignedLift.upper]; omega, rfl,
      by change TriplingSignedClock 235 1 11 2; decide⟩
  have hl := g2g4Label hp (triplingSignedLanding_replay hL hw)
  have hr := g2g4Label hp (triplingSignedLanding_replay hR hw)
  have hc := hbelow (c.value w) hpos hm hprice
  rw [← c.upper_value] at hc
  exact hl.symm.trans (hc.trans (hr.trans (g2g4MinusOneLabel hp (h - 11) (p + 4) hw)))

/-- Two comparisons from the negative reference `-26` join adjacent phases
around `-1` using the same landing in the `-5` cycle. -/
theorem triplingNegativePhase_adjacentCap {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {b j w : ℕ} (hw : 0 < w)
    (hj : 8 ≤ j) (hprice : 1048576 * (648 * 2 ^ j * w) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ j * w - 1) ↔ P (3 ^ (j + 1) * w - 1) := by
  let A : TriplingSignedLift := ⟨26, j + 3, 4⟩
  let B : TriplingSignedLift := ⟨26, j + 6, 2⟩
  have hA : A.stride = 648 * 2 ^ j := by
    simp only [A, TriplingSignedLift.stride, pow_add]; ring
  have hB : B.stride = 576 * 2 ^ j := by
    simp only [B, TriplingSignedLift.stride, pow_add]; ring
  have hcost (c : TriplingSignedLift) (hc : c.stride ≤ A.stride) : W (c.value w) < W b := by
    apply (hW.2.1 (c.value w)).trans_lt
    rw [← hA] at hprice
    exact (Nat.mul_le_mul_left _
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right w hc))).trans_lt hprice
  have hBA : B.stride ≤ A.stride := by rw [hA, hB]; gcongr; decide
  have hLA := g2g4PayMinusTwentySix hp (h := j + 3) (p := 4) hw (by decide) (by omega) (by omega)
    (hcost A le_rfl) hbelow
  have hLB := g2g4PayMinusTwentySix hp (h := j + 6) (p := 2) hw (by decide) (by omega) (by omega)
    (hcost B hBA) hbelow
  have hAB := triplingSignedBasin_label hp .minusFive (h := j + 3 - 7) (h' := j + 6 - 7)
    (q := 4 + 3) (q' := 2 + 3) hw (by decide) (by decide)
    (by dsimp [TriplingSignedBasin.index, TriplingSignedBasin.clock, TriplingSignedBasin.odds]; omega)
  rw [show j + 3 - 11 + (4 + 4) = j by omega] at hLA
  rw [show j + 6 - 11 + (2 + 4) = j + 1 by omega] at hLB
  exact hLA.symm.trans (hAB.trans hLB)

/-- The rightmost edge bounds the price of a consecutive window of negative phases. -/
theorem triplingNegativePhase_capWindow {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {b i j w : ℕ} (hw : 0 < w)
    (hij : i ≤ j)
    (hprice : i = j ∨ (8 ≤ i ∧ 1048576 * (648 * 2 ^ (j - 1) * w) < W b))
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * w - 1) ↔ P (3 ^ j * w - 1) := by
  rcases hprice with rfl | ⟨hi, price⟩
  · rfl
  have hstep (a : ℕ) (ha : i ≤ a) (hj : a < j) :
      P (3 ^ a * w - 1) ↔ P (3 ^ (a + 1) * w - 1) := by
    apply triplingNegativePhase_adjacentCap hp hW hw (hi.trans ha) _ hbelow
    apply lt_of_le_of_lt _ price
    gcongr
    omega
  have hchain (m : ℕ) (hm : i + m ≤ j) : P (3 ^ i * w - 1) ↔ P (3 ^ (i + m) * w - 1) := by
    induction m with
    | zero => rfl
    | succ m ih => exact (ih (by omega)).trans (hstep (i + m) (by omega) (by omega))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hij
  exact hm ▸ hchain m (by omega)

private theorem g2g4TwiceOdd {n : ℕ} (hn : Odd n) : 2 * shortcutStep n = 3 * n + 1 := by
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
  have := Nat.odd_iff.mp hn
  omega

private theorem g2g4UpperLabel {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {d D u X : ℕ} (hu : 0 < u) (hphase : D = d + 2 ∨ D = d + 3)
    (hX : 3 ^ (D + 2) * u + 11 = 16 * X) : P (9 * (2 ^ d * u) - 1) ↔ P X := by
  let n := 3 ^ D * u - 1
  have hn : 3 ^ D * u = 1 + n := by
    have h := Nat.mul_pos (by positivity : 0 < (3 : ℕ) ^ D) hu
    dsimp [n]
    omega
  have heq : 9 * n + 4 * 5 = 16 * X := by
    rw [← hX, pow_add, show (3 : ℕ) ^ 2 = 9 by decide,
      show 3 ^ D * 9 * u = 9 * (3 ^ D * u) by ring, hn]
    omega
  have hd : 4 ∣ 9 * n := by
    have ht : 4 ∣ 9 * n + 4 * 5 := by rw [heq, show (16 : ℕ) = 4 * 4 by decide, mul_assoc]; exact dvd_mul_right _ _
    simpa using Nat.dvd_sub ht (dvd_mul_right (4 : ℕ) 5)
  obtain ⟨v, hv⟩ := (by decide : Nat.Coprime 4 9).dvd_of_dvd_mul_left hd
  have hV : 3 ^ D * u = 1 + 2 ^ 2 * v := by rw [hn, hv]; rfl
  have hz : 4 * (9 * v + 5) = 4 * (4 * X) := by
    rw [show 4 * (4 * X) = 16 * X by ring, ← heq, hv]
    ring
  have hmove := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hz
  have hv4 : v % 4 = 3 := by have := Nat.mod_add_div v 4; omega
  have h1 := g2g4TwiceOdd (n := v) (Nat.odd_iff.mpr (by omega))
  have h2 := g2g4TwiceOdd (n := shortcutStep v) (Nat.odd_iff.mpr (by omega))
  have hrun : shortcutStep^[2] v = X := by change shortcutStep (shortcutStep v) = X; omega
  exact (triplingUpperHalving_upperLabel hp hu (by decide) hphase hV).trans (g2g4Label hp hrun)

/-- The affine profile of the shortest two-odd upper word after normalizing
the lower arm at clock five. -/
structure TriplingG2G4NegativeProfile where
  depth : ℕ
  seed : ℕ
  odds : ℕ
  offset : ℕ
  anchor : ℕ
  clock : ℕ
  anchorOdds : ℕ
  lowerHalvings : ℕ
  helperHalvings : ℕ
  targetPhase : ℕ
  residueMultiplier : ℕ

namespace TriplingG2G4NegativeProfile

abbrev Valid (p : TriplingG2G4NegativeProfile) : Prop :=
  let D := p.depth
  let o := p.odds
  let C := p.offset
  let s := p.lowerHalvings
  let k := p.helperHalvings
  let j := p.targetPhase
  (3 ^ (D + 2) * p.seed + 11) % 32 = 16 ∧
  32 * shortcutStep^[5] p.seed = 3 ^ o * p.seed + C ∧
  shortcutSlope 5 p.seed = 3 ^ o ∧
  2 ≤ o ∧ o ≤ D + 2 ∧ 16 * p.anchor + 11 = 3 ^ (D + 2 - o) * C ∧
  TriplingSignedClock p.anchor 1 p.clock p.anchorOdds ∧ p.clock ≤ s + 1 ∧
  s + 1 - p.clock + (D + 2 - o + p.anchorOdds) = j ∧ k + 2 ≤ j ∧
  (p.residueMultiplier * (32 * 2 ^ s)) % 9 = 2 ^ k % 9 ∧
  (p.residueMultiplier * C) % 9 = 1 ∧ C < 16 * 2 ^ s

abbrev Budget (p : TriplingG2G4NegativeProfile) (d : ℕ) : Prop :=
  let o := p.odds
  let s := p.lowerHalvings
  let k := p.helperHalvings
  let j := p.targetPhase
  1048576 * 3 ^ o * 2 ^ k ≤ 2 ^ (d + s + 4) ∧
  (k + 2 = j ∨ (8 ≤ k + 2 ∧ 1048576 * 3 ^ o * (648 * 2 ^ (j - 1)) ≤ 2 ^ (d + s + 4)))

end TriplingG2G4NegativeProfile

private theorem g2g4CapPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d u C o s w K : ℕ} (hw : 0 < w) (hC : C < 16 * 2 ^ s)
    (hshape : 32 * (2 ^ s * w) = 3 ^ o * u + C)
    (hcost : 1048576 * 3 ^ o * K ≤ 2 ^ (d + s + 4)) : 1048576 * (K * w) < W (2 ^ d * u) := by
  have hmargin : 2 ^ d * C < 2 ^ (d + s + 4) * w := calc
    _ < 2 ^ d * (16 * 2 ^ s) := Nat.mul_lt_mul_of_pos_left hC (by positivity)
    _ = 2 ^ (d + s + 4) := by simp only [pow_add]; ring
    _ ≤ _ := Nat.le_mul_of_pos_right _ hw
  have hscale : 3 ^ o * (2 ^ d * u) + 2 ^ d * C = 2 * (2 ^ (d + s + 4) * w) := calc
    _ = 2 ^ d * (3 ^ o * u + C) := by ring
    _ = _ := by rw [← hshape, pow_add, pow_add]; ring
  have hprod : 3 ^ o * (1048576 * (K * w)) ≤ 2 ^ (d + s + 4) * w := by
    rw [show (3 : ℕ) ^ o * (1048576 * (K * w)) = (1048576 * 3 ^ o * K) * w by ring]
    exact Nat.mul_le_mul_right w hcost
  have h : 3 ^ o * (1048576 * (K * w)) < 3 ^ o * (2 ^ d * u) := by omega
  exact (Nat.lt_of_mul_lt_mul_left h).trans_le
    ((extendedTriplingWeight_ge _).trans (hW.1 _))

/-- A signed reference at the clock-five lower normalization discharges the
short two-odd family whenever the even helper and negative phase window fit. -/
theorem triplingAgreement_of_g2G4NegativeReturn {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    (p : TriplingG2G4NegativeProfile) (hvalid : p.Valid) {d u : ℕ}
    (hphase : p.depth = d + 2 ∨ p.depth = d + 3) (hu : 0 < u) (hseed : u % 32 = p.seed)
    (hdiv : 2 ^ p.lowerHalvings ∣ shortcutStep^[5] u) (hbudget : p.Budget d)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hseed32, hstep, hslope, ho2, hoD, hA, hclock, hcl, hJ, hK, hmod, hmodC, hC⟩ := hvalid
  obtain ⟨hcost, hcost'⟩ := hbudget
  obtain ⟨w, hw⟩ := hdiv
  have huform : u = p.seed + 2 ^ 5 * (u / 32) := by
    have h := Nat.mod_add_div u 32
    rw [hseed] at h
    exact h.symm
  have hword : 32 * shortcutStep^[5] u = 3 ^ p.odds * u + p.offset := by
    let q := u / 32
    change u = p.seed + 2 ^ 5 * q at huform
    rw [huform, shortcutIterate_add_pow, Nat.mul_add 32, hstep, hslope]
    ring
  have hshape : 32 * (2 ^ p.lowerHalvings * w) = 3 ^ p.odds * u + p.offset := hw ▸ hword
  have hwpos : 0 < w := by
    by_contra! hn
    have he : w = 0 := by omega
    rw [he, mul_zero, mul_zero] at hshape
    have h := Nat.mul_pos (by positivity : 0 < (3 : ℕ) ^ p.odds) hu
    omega
  let N := 3 ^ (p.depth + 2) * u + 11
  have hN : N % 32 = 16 := by
    have hs : u ≡ p.seed [MOD 32] := hseed.trans
      (Nat.mod_eq_of_lt (hseed ▸ Nat.mod_lt u (by decide))).symm
    have ht := (hs.mul_left (3 ^ (p.depth + 2))).add_right 11
    change N % 32 = (3 ^ (p.depth + 2) * p.seed + 11) % 32 at ht
    exact ht.trans hseed32
  have hN16 : N % 16 = 0 := by rw [← Nat.mod_mod_of_dvd N (by decide : 16 ∣ 32), hN]
  let X := N / 16
  have hX : 3 ^ (p.depth + 2) * u + 11 = 16 * X := by
    have h := Nat.mod_add_div N 16
    rw [hN16, zero_add] at h
    exact h.symm
  have hXpos : 0 < X := by omega
  let q := p.depth + 2 - p.odds
  have hXshape : 2 ^ (p.lowerHalvings + 1) * 3 ^ q * w = X + p.anchor := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16)
    have h1 : 16 * (2 ^ (p.lowerHalvings + 1) * 3 ^ q * w) =
        3 ^ q * (32 * (2 ^ p.lowerHalvings * w)) := by rw [pow_add]; ring
    have h2 : 3 ^ q * (3 ^ p.odds * u) = 3 ^ (p.depth + 2) * u := by
      rw [← mul_assoc, ← pow_add, show q + p.odds = p.depth + 2 by dsimp [q]; omega]
    rw [h1, hshape, mul_add, h2]
    change 16 * p.anchor + 11 = 3 ^ q * p.offset at hA
    omega
  let a : TriplingSignedLift := ⟨p.anchor, p.lowerHalvings + 1, q⟩
  let z : TriplingSignedLift := ⟨1, p.lowerHalvings + 1 - p.clock, q + p.anchorOdds⟩
  have hx : a.value w = X := by
    change 2 ^ (p.lowerHalvings + 1) * 3 ^ q * w - p.anchor = X
    omega
  have hprec : a.twos = p.clock + z.twos := by dsimp [a, z]; omega
  have hter : z.threes = a.threes + p.anchorOdds := rfl
  have ha : a.offset < a.stride * w := by
    change p.anchor < 2 ^ (p.lowerHalvings + 1) * 3 ^ q * w
    omega
  have hr : shortcutStep^[p.clock] (a.value w) = z.value w := by
    let v := 2 ^ z.twos * 3 ^ a.threes * w
    have hstart : a.stride * w = 2 ^ p.clock * v := by
      simp only [TriplingSignedLift.stride, hprec, pow_add, v]
      ring
    have hend : z.stride * w = 3 ^ p.anchorOdds * v := by
      simp only [TriplingSignedLift.stride, hter, pow_add, v]
      ring
    rw [TriplingSignedLift.value, TriplingSignedLift.value, hstart, hend]
    rw [hstart] at ha
    exact triplingSignedClock_replay hclock ha
  have hUpper := g2g4UpperLabel hp hu hphase hX
  have hlast := (g2g4Label hp (hx ▸ hr)).trans (g2g4MinusOneLabel hp z.twos z.threes hwpos)
  change p.lowerHalvings + 1 - p.clock + (q + p.anchorOdds) = p.targetPhase at hJ
  change P X ↔ P (3 ^ (p.lowerHalvings + 1 - p.clock + (q + p.anchorOdds)) * w - 1) at hlast
  rw [hJ] at hlast
  have hwordMod : (32 * 2 ^ p.lowerHalvings * w) ≡ p.offset [MOD 9] := by
    have hd : (9 : ℕ) ∣ 3 ^ p.odds := Nat.pow_dvd_pow 3 ho2
    unfold Nat.ModEq
    rw [mul_assoc, hshape, Nat.add_mod, Nat.mul_mod (3 ^ p.odds), Nat.mod_eq_zero_of_dvd hd,
      zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod]
  have hmodHelper : (2 ^ p.helperHalvings * w) % 9 = 1 := by
    change 2 ^ p.helperHalvings * w ≡ 1 [MOD 9]
    change (p.residueMultiplier * (32 * 2 ^ p.lowerHalvings)) ≡ 2 ^ p.helperHalvings [MOD 9] at hmod
    calc
      _ ≡ (p.residueMultiplier * (32 * 2 ^ p.lowerHalvings)) * w [MOD 9] := hmod.symm.mul_right _
      _ ≡ p.residueMultiplier * p.offset [MOD 9] := by rw [mul_assoc]; exact hwordMod.mul_left _
      _ ≡ 1 [MOD 9] := hmodC
  have hprice := (hW.2.1 (2 ^ p.helperHalvings * w)).trans_lt (g2g4CapPrice hW hwpos hC hshape hcost)
  have heven := g2g4EvenHelper hp hwpos hmodHelper hprice hbelow
  have hprice' : p.helperHalvings + 2 = p.targetPhase ∨ (8 ≤ p.helperHalvings + 2 ∧
      1048576 * (648 * 2 ^ (p.targetPhase - 1) * w) < W (2 ^ d * u)) := by
    rcases hcost' with he | ⟨hi, hc⟩
    · exact Or.inl he
    · exact Or.inr ⟨hi, g2g4CapPrice hW hwpos hC hshape hc⟩
  have hwindow := triplingNegativePhase_capWindow hp hW hwpos hK hprice' hbelow
  have hlow := (g2g4Label hp (shortcutFork_halvings d u)).trans
    ((g2g4Label hp hw).trans (g2g4Label hp (shortcutFork_halvings p.lowerHalvings w)))
  exact hlow.trans (heven.trans (hwindow.trans (hUpper.trans hlast).symm))

/-- The shared profiles where the exact residue and full-cap slope tests pass. -/
def triplingG2G4NegativeProfiles : List TriplingG2G4NegativeProfile :=
  [⟨17, 31, 5, 211, 63075403, 75, 31, 74, 41, 45, 7⟩,
   ⟨19, 7, 4, 73, 589201993, 167, 87, 166, 99, 104, 1⟩,
   ⟨21, 15, 4, 65, 4721687209, 105, 46, 104, 60, 65, 5⟩,
   ⟨25, 31, 5, 211, 413837723593, 197, 100, 196, 115, 122, 7⟩,
   ⟨29, 15, 4, 65, 30978989782759, 227, 115, 226, 140, 142, 5⟩,
   ⟨36, 13, 2, 11, 103190061766686895, 291, 148, 290, 180, 184, 5⟩,
   ⟨38, 5, 2, 19, 1604136414736678105, 276, 136, 275, 172, 174, 1⟩,
   ⟨39, 23, 3, 19, 1604136414736678105, 276, 136, 275, 172, 174, 1⟩,
   ⟨41, 31, 5, 211, 17814357026812583173, 205, 89, 204, 123, 127, 7⟩]

private theorem g2g4Profiles_valid (p : TriplingG2G4NegativeProfile)
    (h : p ∈ triplingG2G4NegativeProfiles) : p.Valid ∧ p.Budget (p.depth - 3) := by
  simp only [triplingG2G4NegativeProfiles, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Eighteen unbounded branches in the shortest upper two-odd case, indexed
by the dyadic depth and initial upper phase. -/
def TriplingG2G4NegativeCovered (b : ℕ) : Prop :=
  ∃ d u : ℕ, ∃ p ∈ triplingG2G4NegativeProfiles,
    b = 2 ^ d * u ∧ 0 < u ∧ d ≤ 39 ∧ (p.depth = d + 2 ∨ p.depth = d + 3) ∧
    u % 32 = p.seed ∧ 2 ^ p.lowerHalvings ∣ shortcutStep^[5] u

theorem triplingAgreement_of_g2G4NegativeCovered {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (h : TriplingG2G4NegativeCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, p, hpList, rfl, hu, _, hphase, hseed, hdiv⟩ := h
  obtain ⟨hv, hpPrice⟩ := g2g4Profiles_valid p hpList
  have hd : p.depth - 3 ≤ d := by omega
  have hle : (2 : ℕ) ^ (p.depth - 3 + p.lowerHalvings + 4) ≤ 2 ^ (d + p.lowerHalvings + 4) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hc, hq⟩ := hpPrice
  have hbudget : p.Budget d := ⟨hc.trans hle, hq.imp_right (fun ⟨hi, h⟩ => ⟨hi, h.trans hle⟩)⟩
  exact triplingAgreement_of_g2G4NegativeReturn hp hW p hv hphase hu hseed hdiv hbudget hbelow

#print axioms triplingNegativePhase_capWindow
#print axioms triplingAgreement_of_g2G4NegativeReturn
#print axioms triplingAgreement_of_g2G4NegativeCovered

end CollatzConjecture
