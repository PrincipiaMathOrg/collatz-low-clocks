import Collatz.Ledger.TriplingG2G4NegativeReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 600

private theorem shortOddRunLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x z h : ℕ} (he : shortcutStep^[h] x = z) : P x ↔ P z := by
  subst z
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem shortOddRunAvoid {c m n r : ℕ} (hd : n ∣ m) (h : c % n ≠ r % n) : c % m ≠ r := by
  intro he
  apply h
  rw [← Nat.mod_mod_of_dvd c hd, he]

private theorem shortOddRunLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h32 : c % 32 = 2 ∨ c % 32 = 6) (h81 : c % 81 = 19 ∨ c % 81 = 55) : W c = c := by
  have havoid (m r : ℕ) (hd : 32 ∣ m) (h2 : r % 32 ≠ 2) (h6 : r % 32 ≠ 6) : c % m ≠ r :=
    shortOddRunAvoid hd (by
      rcases h32 with he | he
      · rw [he]; exact h2.symm
      · rw [he]; exact h6.symm)
  have hternary (r : ℕ) (h19 : r % 81 ≠ 19) (h55 : r % 81 ≠ 55) : c % 4782969 ≠ r :=
    shortOddRunAvoid (by decide : 81 ∣ 4782969)
      (by
        rcases h81 with he | he
        · rw [he]; exact h19.symm
        · rw [he]; exact h55.symm)
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 32)]
    rcases h32 with he | he <;> rw [he] <;> decide
  have h16 : c % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 16 ∣ 32)]
    rcases h32 with he | he <;> rw [he] <;> decide
  have hlight : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h16,
      havoid 8192 2031 (by decide) (by decide) (by decide),
      hternary 1 (by decide) (by decide), hternary 4782952 (by decide) (by decide),
      havoid 1099511627776 1099511627759 (by decide) (by decide) (by decide),
      havoid 1099511627776 1099511627768 (by decide) (by decide) (by decide),
      havoid 1099511627776 1099511627775 (by decide) (by decide) (by decide),
      havoid 1099511627776 0 (by decide) (by decide) (by decide), ite_false, one_mul]
  exact le_antisymm (hW.2.2 c hlight (Or.inl h4) (havoid 262144 194543 (by decide) (by decide) (by decide)))
    ((extendedTriplingWeight_ge c).trans (hW.1 c))

private theorem shortOddRunMinusOne {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {h q t : ℕ} (ht : 0 < t) :
    P ((TriplingSignedLift.mk 1 h q).value t) ↔ P (3 ^ (h + q) * t - 1) := by
  have he := adaptive_odd_shift h (3 ^ q * t) (by positivity)
  exact shortOddRunLabel hp (by
    simpa only [TriplingSignedLift.value, TriplingSignedLift.stride, pow_add, mul_assoc] using he)

/-- A signed mixer with a protected base and a common negative one upper anchor. -/
structure TriplingOddRunMixer (s : TriplingSignedBasin) where
  offset : ℕ
  lowerClock : ℕ
  lowerOdds : ℕ
  upperClock : ℕ
  upperOdds : ℕ
  offset_cases : offset = 26 ∨ offset = 62
  lower_profile : TriplingSignedClock offset s.offset lowerClock lowerOdds
  upper_profile : TriplingSignedClock (9 * offset + 1) 1 upperClock upperOdds

def triplingOddRunMixerFive : TriplingOddRunMixer .minusFive :=
  ⟨26, 7, 3, 11, 2, by decide, by decide, by decide⟩

def triplingOddRunMixerSeventeen : TriplingOddRunMixer .minusSeventeen :=
  ⟨62, 5, 2, 17, 5, by decide, by decide, by decide⟩

private theorem shortOddRunMixerPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {s : TriplingSignedBasin} (m : TriplingOddRunMixer s) {h p t : ℕ} (hh : 5 ≤ h) (hp : 4 ≤ p)
    (ht : 0 < t) :
    let c := (TriplingSignedLift.mk m.offset h p).value t
    0 < c ∧ c % 9 = 1 ∧ W c = c := by
  let Z := (2 : ℕ) ^ h * 3 ^ p * t
  let c := Z - m.offset
  have ha : m.offset ≤ 62 := by rcases m.offset_cases with hr | hr <;> omega
  have hZ : 62 < Z := by
    have h2 : (2 : ℕ) ^ 5 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    have h3 : (3 : ℕ) ^ 4 ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) hp
    exact (by decide : 62 < 2 ^ 5 * 3 ^ 4).trans_le
      ((Nat.mul_le_mul h2 h3).trans (Nat.le_mul_of_pos_right _ ht))
  have hcpos : 0 < c := Nat.sub_pos_of_lt (ha.trans_lt hZ)
  have hcZ : c + m.offset = Z := Nat.sub_add_cancel (ha.trans hZ.le)
  have hZ32 : Z % 32 = 0 := Nat.mod_eq_zero_of_dvd
    (((show (32 : ℕ) ∣ 2 ^ h from Nat.pow_dvd_pow 2 hh).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have hZ81 : Z % 81 = 0 := Nat.mod_eq_zero_of_dvd
    ((dvd_mul_of_dvd_right (show (81 : ℕ) ∣ 3 ^ p from Nat.pow_dvd_pow 3 hp) (2 ^ h)).trans (dvd_mul_right _ _))
  rw [← hcZ, Nat.add_mod] at hZ32 hZ81
  have h32 : c % 32 = 2 ∨ c % 32 = 6 := by
    rcases m.offset_cases with hr | hr <;> rw [hr] at hZ32 <;> omega
  have h81 : c % 81 = 19 ∨ c % 81 = 55 := by
    rcases m.offset_cases with hr | hr <;> rw [hr] at hZ81 <;> omega
  have hc9 : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81)]
    rcases h81 with hr | hr <;> rw [hr]
  exact ⟨hcpos, hc9, shortOddRunLight hW h32 h81⟩

/-- Pay for a signed mixed-cycle helper by its ordinary numerical value. -/
theorem triplingOddRunMixer_link {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {s : TriplingSignedBasin} (m : TriplingOddRunMixer s) {b h p t : ℕ}
    (hh : 5 ≤ h) (hp4 : 4 ≤ p) (ht : 0 < t) (hl : m.lowerClock ≤ h) (hr : m.upperClock ≤ h)
    (hprice : 2 ^ h * 3 ^ p * t < b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((TriplingSignedLift.mk s.offset (h - m.lowerClock) (p + m.lowerOdds)).value t) ↔
      P (3 ^ (h - m.upperClock + (p + 2 + m.upperOdds)) * t - 1) := by
  let c : TriplingSignedLift := ⟨m.offset, h, p⟩
  let l : TriplingSignedLift := ⟨s.offset, h - m.lowerClock, p + m.lowerOdds⟩
  let r : TriplingSignedLift := ⟨1, h - m.upperClock, p + 2 + m.upperOdds⟩
  have ha : m.offset ≤ 62 := by rcases m.offset_cases with he | he <;> omega
  have hstride : m.offset < c.stride := by
    have h2 : (2 : ℕ) ^ 5 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    have h3 : (3 : ℕ) ^ 4 ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) hp4
    exact ha.trans_lt ((by decide : 62 < 2 ^ 5 * 3 ^ 4).trans_le (Nat.mul_le_mul h2 h3))
  have hupper : c.upper.offset < c.upper.stride := by
    have he : c.upper.stride = 9 * c.stride := by dsimp [TriplingSignedLift.upper, TriplingSignedLift.stride]; rw [pow_add]; ring
    change 9 * m.offset + 1 < c.upper.stride
    rw [he]
    omega
  have hlift : TriplingSignedLanding c l m.lowerClock m.lowerOdds :=
    ⟨hstride, by dsimp [c, l]; omega, rfl, m.lower_profile⟩
  have hrlift : TriplingSignedLanding c.upper r m.upperClock m.upperOdds :=
    ⟨hupper, by dsimp [c, r, TriplingSignedLift.upper]; omega, rfl, m.upper_profile⟩
  obtain ⟨hpos, hc9, hwc⟩ := shortOddRunMixerPrice hW m hh hp4 ht
  have hlow : P (c.value t) ↔ P (l.value t) := shortOddRunLabel hp (triplingSignedLanding_replay hlift ht)
  have hhigh : P (c.upper.value t) ↔ P (r.value t) := shortOddRunLabel hp (triplingSignedLanding_replay hrlift ht)
  have hWb := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hcost : W (c.value t) < W b := by
    change W (c.value t) = c.value t at hwc
    rw [hwc]
    exact (Nat.sub_le _ _).trans_lt (hprice.trans_le hWb)
  have hpaid := hbelow (c.value t) hpos hc9 hcost
  rw [← c.upper_value] at hpaid
  exact hlow.symm.trans (hpaid.trans (hhigh.trans (shortOddRunMinusOne hp ht)))

/-- Two protected lifts give an adjacent negative one edge at numerical prices. -/
theorem triplingNegativePhase_adjacentLight {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b i t : ℕ} (hi : 10 ≤ i) (ht : 0 < t) (hprice : 1458 * 2 ^ i * t < b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * t - 1) ↔ P (3 ^ (i + 1) * t - 1) := by
  have hA : 2 ^ (i + 1) * 3 ^ 6 * t = 1458 * 2 ^ i * t := by rw [pow_succ]; ring
  have hB : 2 ^ (i + 4) * 3 ^ 4 * t = 1296 * 2 ^ i * t := by rw [pow_add]; ring
  have hpA : 2 ^ (i + 1) * 3 ^ 6 * t < b := by rwa [hA]
  have hpB : 2 ^ (i + 4) * 3 ^ 4 * t < b := by
    rw [hB]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1296 ≤ 1458))).trans_lt hprice
  have hLA := triplingOddRunMixer_link hp hW triplingOddRunMixerFive (h := i + 1) (p := 6)
    (by omega) (by decide) ht (by change 7 ≤ i + 1; omega) (by change 11 ≤ i + 1; omega) hpA hbelow
  have hLB := triplingOddRunMixer_link hp hW triplingOddRunMixerFive (h := i + 4) (p := 4)
    (by omega) (by decide) ht (by change 7 ≤ i + 4; omega) (by change 11 ≤ i + 4; omega) hpB hbelow
  have hlink := triplingSignedBasin_label hp .minusFive (h := i + 1 - 7) (h' := i + 4 - 7)
    (q := 9) (q' := 7) ht (by decide) (by decide)
    (by dsimp [TriplingSignedBasin.index, TriplingSignedBasin.odds, TriplingSignedBasin.clock]; omega)
  change P ((TriplingSignedLift.mk 5 (i + 1 - 7) 9).value t) ↔ P (3 ^ (i + 1 - 11 + 10) * t - 1) at hLA
  change P ((TriplingSignedLift.mk 5 (i + 4 - 7) 7).value t) ↔ P (3 ^ (i + 4 - 11 + 8) * t - 1) at hLB
  rw [show i + 1 - 11 + 10 = i by omega] at hLA
  rw [show i + 4 - 11 + 8 = i + 1 by omega] at hLB
  exact hLA.symm.trans (hlink.trans hLB)

/-- The highest protected edge pays for a finite interval of negative one phases. -/
theorem triplingNegativePhase_lightWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b i j t : ℕ} (hij : i ≤ j) (ht : 0 < t)
    (hprice : i = j ∨ (10 ≤ i ∧ 1458 * 2 ^ (j - 1) * t < b))
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ i * t - 1) ↔ P (3 ^ j * t - 1) := by
  rcases hprice with rfl | ⟨hi, hcost⟩
  · rfl
  have hstep (k : ℕ) (hik : i ≤ k) (hkj : k < j) :
      P (3 ^ k * t - 1) ↔ P (3 ^ (k + 1) * t - 1) := by
    apply triplingNegativePhase_adjacentLight hp hW (hi.trans hik) ht _ hbelow
    apply lt_of_le_of_lt _ hcost
    gcongr
    omega
  have hchain (k : ℕ) (hk : i + k ≤ j) : P (3 ^ i * t - 1) ↔ P (3 ^ (i + k) * t - 1) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (hstep (i + k) (by omega) (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact hchain k le_rfl

abbrev TriplingOddRunWindowBudget (b i j t : ℕ) : Prop :=
  i = j ∨ (10 ≤ min i j ∧ 1458 * 2 ^ (max i j - 1) * t < b)

private theorem triplingNegativePhase_lightWindowBetween {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b i j t : ℕ} (ht : 0 < t) (hprice : TriplingOddRunWindowBudget b i j t)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ i * t - 1) ↔ P (3 ^ j * t - 1) := by
  rcases le_total i j with hij | hji
  · exact triplingNegativePhase_lightWindow hp hW hij ht
      (by simpa only [min_eq_left hij, max_eq_right hij, TriplingOddRunWindowBudget] using hprice) hbelow
  · exact (triplingNegativePhase_lightWindow hp hW hji ht (by
      simpa only [min_eq_right hji, max_eq_left hji, TriplingOddRunWindowBudget, eq_comm] using hprice) hbelow).symm

private theorem shortOddRunTwiceOdd {x : ℕ} (ho : Odd x) : 2 * shortcutStep x = 3 * x + 1 := by
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
  have := Nat.odd_iff.mp ho
  omega

private theorem shortOddRunInitialUpper {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {D d u X : ℕ} (hphase : D = d + 2 ∨ D = d + 3) (hu : 0 < u)
    (hX : 3 ^ (D + 2) * u + 11 = 16 * X) : P (9 * (2 ^ d * u) - 1) ↔ P X := by
  let n := 3 ^ D * u - 1
  have hn : 3 ^ D * u = 1 + n := by
    have hpos : 0 < 3 ^ D * u := by positivity
    dsimp [n]
    omega
  have he : 9 * n + 20 = 16 * X := by
    rw [← hX, pow_add, show (3 : ℕ) ^ 2 = 9 by decide,
      show 3 ^ D * 9 * u = 9 * (3 ^ D * u) by ring, hn]
    omega
  have hd : 4 ∣ 9 * n := by
    have h : 4 ∣ 9 * n + 20 := by rw [he]; exact (by decide : 4 ∣ 16).trans (dvd_mul_right _ _)
    simpa using Nat.dvd_sub h (by decide : 4 ∣ 20)
  obtain ⟨v, hv⟩ := (by decide : Nat.Coprime 4 9).dvd_of_dvd_mul_left hd
  have hshape : 3 ^ D * u = 1 + 2 ^ 2 * v := by rw [hn, hv]; rfl
  have hV : 9 * v + 5 = 4 * X := by
    rw [hv] at he
    omega
  have hv4 : v % 4 = 3 := by have := Nat.mod_add_div v 4; omega
  have h1 := shortOddRunTwiceOdd (x := v) (Nat.odd_iff.mpr (by omega))
  have h2 := shortOddRunTwiceOdd (x := shortcutStep v) (Nat.odd_iff.mpr (by omega))
  have hlast : shortcutStep^[2] v = X := by change shortcutStep (shortcutStep v) = X; omega
  exact (triplingUpperHalving_upperLabel hp hu (by decide) hphase hshape).trans (shortOddRunLabel hp hlast)

/-- The lower five-step word and the accompanying shifted upper reference. -/
structure TriplingG2G4ClockFiveProfile (D : ℕ) where
  seed : ℕ
  odds : ℕ
  offset : ℕ
  anchor : ℕ
  seed_lt : seed < 32
  upper_residue : (3 ^ (D + 2) * seed + 11) % 32 = 16
  lower_endpoint : 32 * shortcutStep^[5] seed = 3 ^ odds * seed + offset
  lower_slope : shortcutSlope 5 seed = 3 ^ odds
  odds_le : odds ≤ D + 2
  anchor_eq : 16 * anchor + 11 = 3 ^ (D + 2 - odds) * offset

namespace TriplingG2G4ClockFiveProfile

def ternaryExponent {D : ℕ} (p : TriplingG2G4ClockFiveProfile D) : ℕ := D + 2 - p.odds

def oddAnchor {D : ℕ} (p : TriplingG2G4ClockFiveProfile D) (S : ℕ) : ℕ :=
  p.anchor + 2 ^ (S + 1) * 3 ^ p.ternaryExponent

end TriplingG2G4ClockFiveProfile

private theorem shortOddRunLowerWord {D u : ℕ} (p : TriplingG2G4ClockFiveProfile D)
    (hseed : u % 32 = p.seed) : 32 * shortcutStep^[5] u = 3 ^ p.odds * u + p.offset := by
  let j := u / 32
  have hu : u = p.seed + 2 ^ 5 * j := by simpa [j, hseed] using (Nat.mod_add_div u 32).symm
  rw [hu, shortcutIterate_add_pow, Nat.mul_add 32, p.lower_endpoint, p.lower_slope]
  ring

/-- An exact slope and offset allowance pay for every helper in a variable odd run. -/
theorem triplingG2G4OddRun_numericalBudget {D d u S j t K : ℕ} (p : TriplingG2G4ClockFiveProfile D)
    (hseed : u % 32 = p.seed) (hy : shortcutStep^[5] u = 2 ^ S * (2 ^ j * t - 1)) (ht : 0 < t)
    (hslope : 3 ^ p.odds * K + 1 ≤ 2 ^ (d + S + 5))
    (hmargin : 2 ^ d * (2 ^ (S + 5) + p.offset) < 2 ^ j * t) : K * (2 ^ j * t) < 2 ^ d * u := by
  have hword := shortOddRunLowerWord p hseed
  rw [hy] at hword
  have hpos : 1 ≤ 2 ^ j * t := Nat.succ_le_of_lt (by positivity)
  have hrestore : (2 ^ j * t - 1) + 1 = 2 ^ j * t := Nat.sub_add_cancel hpos
  have hsource : 3 ^ p.odds * (2 ^ d * u) + 2 ^ d * (2 ^ (S + 5) + p.offset) =
      2 ^ (d + S + 5) * (2 ^ j * t) := calc
    _ = 2 ^ d * ((3 ^ p.odds * u + p.offset) + 2 ^ (S + 5)) := by ring
    _ = 2 ^ (d + S + 5) * ((2 ^ j * t - 1) + 1) := by
      rw [← hword, pow_add (2 : ℕ) (d + S) 5, pow_add (2 : ℕ) d S, pow_add (2 : ℕ) S 5]
      norm_num
      ring
    _ = _ := by rw [hrestore]
  have hslack := Nat.mul_le_mul_right (2 ^ j * t) hslope
  rw [add_mul, one_mul, mul_assoc] at hslack
  exact Nat.lt_of_mul_lt_mul_left (by omega : 3 ^ p.odds * (K * (2 ^ j * t)) < 3 ^ p.odds * (2 ^ d * u))

private theorem shortOddRunLandings {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {D d u S j t : ℕ} (p : TriplingG2G4ClockFiveProfile D) (hphase : D = d + 2 ∨ D = d + 3)
    (hu : 0 < u) (hseed : u % 32 = p.seed) (hy : shortcutStep^[5] u = 2 ^ S * (2 ^ j * t - 1))
    (ht : 0 < t) :
    (P (2 ^ d * u) ↔ P (3 ^ j * t - 1)) ∧
      (P (9 * (2 ^ d * u) - 1) ↔
        P ((TriplingSignedLift.mk (p.oddAnchor S) (S + j + 1) p.ternaryExponent).value t)) ∧
      p.oddAnchor S < (TriplingSignedLift.mk (p.oddAnchor S) (S + j + 1) p.ternaryExponent).stride * t := by
  let N := 3 ^ (D + 2) * u + 11
  let X := N / 16
  have hN32 : N % 32 = 16 := by
    have hn : Nat.ModEq 32 u p.seed := by
      change u % 32 = p.seed % 32
      rw [hseed, Nat.mod_eq_of_lt p.seed_lt]
    have he := ((hn.mul_left (3 ^ (D + 2))).add_right 11)
    change N % 32 = (3 ^ (D + 2) * p.seed + 11) % 32 at he
    exact he.trans p.upper_residue
  have hN16 : N % 16 = 0 := by rw [← Nat.mod_mod_of_dvd N (by decide : 16 ∣ 32), hN32]
  have hX : 3 ^ (D + 2) * u + 11 = 16 * X := by
    have h := Nat.mod_add_div N 16
    rw [hN16, zero_add] at h
    exact h.symm
  have hNpos : 16 ≤ N := hN32 ▸ Nat.mod_le N 32
  have hNX : N = 16 * X := hX
  have hXp : 0 < X := by omega
  have hword := shortOddRunLowerWord p hseed
  have hXy : X + p.anchor = 2 * (3 ^ p.ternaryExponent * shortcutStep^[5] u) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (16 : ℕ))
    have hsum : p.ternaryExponent + p.odds = D + 2 := Nat.sub_add_cancel p.odds_le
    have hmul : 3 ^ p.ternaryExponent * (3 ^ p.odds * u) = 3 ^ (D + 2) * u := by
      rw [← mul_assoc, ← pow_add, hsum]
    calc
      _ = 16 * X + 16 * p.anchor := by ring
      _ = 3 ^ p.ternaryExponent * (3 ^ p.odds * u) + 3 ^ p.ternaryExponent * p.offset := by
        rw [hmul, ← hX]
        have h := p.anchor_eq
        change 16 * p.anchor + 11 = 3 ^ p.ternaryExponent * p.offset at h
        omega
      _ = 3 ^ p.ternaryExponent * (32 * shortcutStep^[5] u) := by rw [hword, mul_add]
      _ = _ := by ring
  have hrestore : (2 ^ j * t - 1) + 1 = 2 ^ j * t :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  let a : TriplingSignedLift := ⟨p.oddAnchor S, S + j + 1, p.ternaryExponent⟩
  have hXlift : X + a.offset = a.stride * t := calc
    _ = X + p.anchor + 2 ^ (S + 1) * 3 ^ p.ternaryExponent := by dsimp [a, TriplingG2G4ClockFiveProfile.oddAnchor]; ring
    _ = (2 ^ (S + 1) * 3 ^ p.ternaryExponent) * ((2 ^ j * t - 1) + 1) := by rw [hXy, hy, pow_succ]; ring
    _ = _ := by rw [hrestore]; dsimp [a, TriplingSignedLift.stride]; rw [pow_succ, pow_add]; ring
  have hLiftEq : a.value t = X := by change a.stride * t - a.offset = X; omega
  refine ⟨?_, ?_, by change a.offset < a.stride * t; omega⟩
  · have hlow := (shortOddRunLabel hp (shortcutFork_halvings d u)).trans (shortOddRunLabel hp hy)
    exact hlow.trans ((shortOddRunLabel hp (shortcutFork_halvings S _)).trans
      (shortOddRunLabel hp (adaptive_odd_shift j t ht)))
  · rw [show (TriplingSignedLift.mk (p.oddAnchor S) (S + j + 1) p.ternaryExponent).value t = X from hLiftEq]
    exact shortOddRunInitialUpper hp hphase hu hX

private theorem shortOddRunReplay {a z h q t clock odds : ℕ}
    (hclock : TriplingSignedClock a z clock odds) (hprec : clock ≤ h)
    (hpos : a < (TriplingSignedLift.mk a h q).stride * t) :
    shortcutStep^[clock] ((TriplingSignedLift.mk a h q).value t) =
      (TriplingSignedLift.mk z (h - clock) (q + odds)).value t := by
  let w := 2 ^ (h - clock) * 3 ^ q * t
  have hstart : (TriplingSignedLift.mk a h q).stride * t = 2 ^ clock * w := calc
    _ = 2 ^ (clock + (h - clock)) * 3 ^ q * t := by rw [Nat.add_sub_of_le hprec]; rfl
    _ = _ := by dsimp [w]; rw [pow_add]; ring
  have hend : (TriplingSignedLift.mk z (h - clock) (q + odds)).stride * t = 3 ^ odds * w := by
    dsimp [TriplingSignedLift.stride, w]
    rw [pow_add]
    ring
  rw [hstart] at hpos
  rw [TriplingSignedLift.value, TriplingSignedLift.value, hstart, hend]
  exact triplingSignedClock_replay hclock hpos

/-- A short lower halving run followed by a variable odd run gives a mixed-cycle comparison. -/
theorem triplingAgreement_of_g2G4MixedOddRun {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {D d u S j t clock odds h q : ℕ} (p : TriplingG2G4ClockFiveProfile D)
    {s : TriplingSignedBasin} (m : TriplingOddRunMixer s) (hphase : D = d + 2 ∨ D = d + 3)
    (hu : 0 < u) (hseed : u % 32 = p.seed) (hy : shortcutStep^[5] u = 2 ^ S * (2 ^ j * t - 1))
    (ht : 0 < t) (hclock : TriplingSignedClock (p.oddAnchor S) s.offset clock odds)
    (hprec : clock ≤ S + j + 1) (htern : 3 ≤ p.ternaryExponent + odds)
    (hh : 5 ≤ h) (hq : 4 ≤ q) (hl : m.lowerClock ≤ h) (hr : m.upperClock ≤ h)
    (hindex : s.index (S + j + 1 - clock) (p.ternaryExponent + odds) =
      s.index (h - m.lowerClock) (q + m.lowerOdds))
    (hmix : 2 ^ h * 3 ^ q * t < 2 ^ d * u)
    (hwindow : TriplingOddRunWindowBudget (2 ^ d * u) j (h - m.upperClock + (q + 2 + m.upperOdds)) t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hleft, hright, hA⟩ := shortOddRunLandings hp p hphase hu hseed hy ht
  have huLabel := shortOddRunLabel hp (shortOddRunReplay hclock hprec hA)
  have hsLabel := triplingSignedBasin_label hp s ht htern (by omega) hindex
  have hmixLabel := triplingOddRunMixer_link hp hW m hh hq ht hl hr hmix hbelow
  have hnLabel := triplingNegativePhase_lightWindowBetween hp hW ht hwindow hbelow
  exact hleft.trans (hnLabel.trans ((hright.trans (huLabel.trans (hsLabel.trans hmixLabel))).symm))

/-- A variable odd run can already reach the same signed basin without a mixer. -/
theorem triplingAgreement_of_g2G4MinusOneOddRun {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {D d u S j t clock odds : ℕ} (p : TriplingG2G4ClockFiveProfile D)
    (hphase : D = d + 2 ∨ D = d + 3) (hu : 0 < u) (hseed : u % 32 = p.seed)
    (hy : shortcutStep^[5] u = 2 ^ S * (2 ^ j * t - 1)) (ht : 0 < t)
    (hclock : TriplingSignedClock (p.oddAnchor S) 1 clock odds) (hprec : clock ≤ S + j + 1)
    (hwindow : TriplingOddRunWindowBudget (2 ^ d * u) j (S + j + 1 - clock + (p.ternaryExponent + odds)) t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hleft, hright, hA⟩ := shortOddRunLandings hp p hphase hu hseed hy ht
  have huLabel := shortOddRunLabel hp (shortOddRunReplay hclock hprec hA)
  have hpU := (hright.trans huLabel).trans (shortOddRunMinusOne hp ht)
  exact hleft.trans ((triplingNegativePhase_lightWindowBetween hp hW ht hwindow hbelow).trans hpU.symm)

private theorem shortOddRunSeed21Price {D d u S j t : ℕ} (p : TriplingG2G4ClockFiveProfile D)
    (hO : p.odds = 1) (hC : p.offset = 1) (hd : 7 ≤ d) (hj : d + S + 6 ≤ j)
    (hseed : u % 32 = p.seed) (hy : shortcutStep^[5] u = 2 ^ S * (2 ^ j * t - 1))
    (ht : 0 < t) : 729 * (2 ^ j * t) < 2 ^ d * u := by
  refine triplingG2G4OddRun_numericalBudget p hseed hy ht ?_ ?_
  · rw [hO]
    exact (by decide : 3 ^ 1 * 729 + 1 ≤ 2 ^ 12).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [hC]
    have hpos : 1 < (2 : ℕ) ^ (S + 5) :=
      (by decide : 1 < (2 : ℕ) ^ 5).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hsmall : (2 : ℕ) ^ (S + 5) + 1 < 2 ^ (S + 6) := by
      rw [show S + 6 = (S + 5) + 1 by omega, pow_succ (2 : ℕ) (S + 5)]
      omega
    calc
      _ < 2 ^ d * 2 ^ (S + 6) := Nat.mul_lt_mul_of_pos_left hsmall (by positivity)
      _ = 2 ^ (d + S + 6) := by rw [show d + S + 6 = d + (S + 6) by omega, pow_add (2 : ℕ) d (S + 6)]
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      _ ≤ _ := Nat.le_mul_of_pos_right _ ht

private theorem shortOddRunWindowFromPrice {j i t b : ℕ} (hi : 10 ≤ i) (hij : i ≤ j)
    (hprice : 729 * (2 ^ j * t) < b) : TriplingOddRunWindowBudget b j i t := by
  right
  rw [min_eq_right hij, max_eq_left hij]
  refine ⟨hi, ?_⟩
  have hpow : (2 : ℕ) ^ j = 2 ^ (j - 1) * 2 := by
    have hj : 1 ≤ j := by omega
    conv => lhs; rw [← Nat.sub_add_cancel hj, pow_succ]
  rw [hpow] at hprice
  convert hprice using 1; ring

private theorem shortOddRunMixerFromPrice {j l p t : ℕ} (hl : l ≤ j)
    (hcost : 3 ^ p ≤ 729 * 2 ^ l) : 2 ^ (j - l) * 3 ^ p * t ≤ 729 * (2 ^ j * t) := calc
  _ ≤ 2 ^ (j - l) * (729 * 2 ^ l) * t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcost)
  _ = 729 * ((2 ^ (j - l) * 2 ^ l) * t) := by ring
  _ = _ := by rw [← pow_add, Nat.sub_add_cancel hl]

private def shortOddRunProfileTen : TriplingG2G4ClockFiveProfile 10 :=
  ⟨21, 1, 1, 11071, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def shortOddRunProfileThirtyFour : TriplingG2G4ClockFiveProfile 34 :=
  ⟨21, 1, 1, 3126971568687481, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- A genuinely short lower halving run can enter the negative seventeen basin. -/
theorem triplingAgreement_of_g2G4OddRunTenZero {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d u j t : ℕ} (hd : d = 7 ∨ d = 8) (hseed : u % 32 = 21)
    (hy : shortcutStep^[5] u = 2 ^ j * t - 1) (hj : 91 ≤ j) (ht : 0 < t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hlow : shortcutStep^[5] u = 2 ^ 0 * (2 ^ j * t - 1) := by simpa only [pow_zero, one_mul] using hy
  have hprice := shortOddRunSeed21Price (d := d) shortOddRunProfileTen rfl rfl (by omega) (by omega) hseed hlow ht
  have hwin := shortOddRunWindowFromPrice (i := j - 10) (by omega) (by omega) hprice
  have hmix := (shortOddRunMixerFromPrice (j := j) (l := 9) (p := 9) (t := t) (by omega) (by decide)).trans_lt hprice
  apply triplingAgreement_of_g2G4MixedOddRun hp hW shortOddRunProfileTen triplingOddRunMixerSeventeen
    (clock := 92) (odds := 49) (h := j - 9) (q := 9) (S := 0)
    (by omega) (by omega) hseed hlow ht (by decide) (by omega) (by decide)
    (by omega) (by decide) (by change 5 ≤ j - 9; omega) (by change 17 ≤ j - 9; omega) _ hmix _ hbelow
  · change 7 * (0 + j + 1 - 92) + 11 * (11 + 49) = 7 * (j - 9 - 5) + 11 * (9 + 2)
    omega
  · change TriplingOddRunWindowBudget (2 ^ d * u) j (j - 9 - 17 + (9 + 2 + 5)) t
    rwa [show j - 9 - 17 + (9 + 2 + 5) = j - 10 by omega]

/-- One lower halving and a variable odd run can instead enter the negative five basin. -/
theorem triplingAgreement_of_g2G4OddRunTenOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d u j t : ℕ} (hd : d = 7 ∨ d = 8) (hseed : u % 32 = 21)
    (hy : shortcutStep^[5] u = 2 ^ 1 * (2 ^ j * t - 1)) (hj : 34 ≤ j) (ht : 0 < t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hprice := shortOddRunSeed21Price (d := d) shortOddRunProfileTen rfl rfl (by omega) (by omega) hseed hy ht
  have hwin := shortOddRunWindowFromPrice (i := j - 6) (by omega) (by omega) hprice
  have hmix := (shortOddRunMixerFromPrice (j := j) (l := 3) (p := 4) (t := t) (by omega) (by decide)).trans_lt hprice
  apply triplingAgreement_of_g2G4MixedOddRun hp hW shortOddRunProfileTen triplingOddRunMixerFive
    (clock := 36) (odds := 12) (h := j - 3) (q := 4) (S := 1)
    (by omega) (by omega) hseed hy ht (by decide) (by omega) (by decide)
    (by omega) (by decide) (by change 7 ≤ j - 3; omega) (by change 11 ≤ j - 3; omega) _ hmix _ hbelow
  · change 2 * (1 + j + 1 - 36) + 3 * (11 + 12) = 2 * (j - 3 - 7) + 3 * (4 + 3)
    omega
  · change TriplingOddRunWindowBudget (2 ^ d * u) j (j - 3 - 11 + (4 + 2 + 2)) t
    rwa [show j - 3 - 11 + (4 + 2 + 2) = j - 6 by omega]

/-- At exponent thirty-four, the variable lower odd run already shares the negative one basin. -/
theorem triplingAgreement_of_g2G4OddRunThirtyFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d u j t : ℕ} (hd : d = 31 ∨ d = 32) (hseed : u % 32 = 21)
    (hy : shortcutStep^[5] u = 2 ^ j * t - 1) (hj : 290 ≤ j) (ht : 0 < t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hlow : shortcutStep^[5] u = 2 ^ 0 * (2 ^ j * t - 1) := by simpa only [pow_zero, one_mul] using hy
  have hprice := shortOddRunSeed21Price (d := d) shortOddRunProfileThirtyFour rfl rfl
    (by omega) (by omega) hseed hlow ht
  have hwin := shortOddRunWindowFromPrice (i := j - 107) (by omega) (by omega) hprice
  apply triplingAgreement_of_g2G4MinusOneOddRun hp hW shortOddRunProfileThirtyFour
    (S := 0) (clock := 291) (odds := 148) (by omega) (by omega) hseed hlow ht (by decide) (by omega) _ hbelow
  change TriplingOddRunWindowBudget (2 ^ d * u) j (0 + j + 1 - 291 + (35 + 148)) t
  rwa [show 0 + j + 1 - 291 + (35 + 148) = j - 107 by omega]

/-- Exact short lower halving classes with unbounded succeeding odd-run length. -/
def TriplingG2G4OddRunCovered (b : ℕ) : Prop :=
  ∃ d u S j t : ℕ, b = 2 ^ d * u ∧ u % 32 = 21 ∧ Odd t ∧
    shortcutStep^[5] u = 2 ^ S * (2 ^ j * t - 1) ∧
    (((d = 7 ∨ d = 8) ∧ ((S = 0 ∧ 91 ≤ j) ∨ (S = 1 ∧ 34 ≤ j))) ∨
      ((d = 31 ∨ d = 32) ∧ S = 0 ∧ 290 ≤ j))

theorem triplingAgreement_of_g2G4OddRunCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hcase : TriplingG2G4OddRunCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, S, j, t, rfl, hseed, ht, hy, hcase⟩ := hcase
  rcases hcase with ⟨hd, ⟨rfl, hj⟩ | ⟨rfl, hj⟩⟩ | ⟨hd, rfl, hj⟩
  · exact triplingAgreement_of_g2G4OddRunTenZero hp hW hd hseed (by simpa using hy) hj ht.pos hbelow
  · exact triplingAgreement_of_g2G4OddRunTenOne hp hW hd hseed hy hj ht.pos hbelow
  · exact triplingAgreement_of_g2G4OddRunThirtyFour hp hW hd hseed (by simpa using hy) hj ht.pos hbelow

#print axioms triplingOddRunMixer_link
#print axioms triplingNegativePhase_adjacentLight
#print axioms triplingNegativePhase_lightWindow
#print axioms triplingG2G4OddRun_numericalBudget
#print axioms triplingAgreement_of_g2G4MixedOddRun
#print axioms triplingAgreement_of_g2G4MinusOneOddRun
#print axioms triplingAgreement_of_g2G4OddRunCovered

end CollatzConjecture
