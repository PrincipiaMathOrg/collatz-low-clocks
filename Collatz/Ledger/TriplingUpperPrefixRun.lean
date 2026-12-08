import Collatz.Ledger.TriplingUpperHalvingDepthZero

namespace CollatzConjecture

open Function

private theorem upperPrefixLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j x y : ℕ} (h : shortcutStep^[j] x = y) : P x ↔ P y := by
  subst y
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A positive seed records the orbit of the signed rational `-A / 3^M`
up to the first chosen landing at 1. -/
structure TriplingShiftedPositiveLanding (M : ℕ) (A : ℤ) where
  clock : ℕ
  excess : ℕ
  seed : ℕ
  offset : ℤ
  seed_lt : seed < 2 ^ clock
  residue : (3 : ℤ) ^ M * seed + A = 2 ^ clock * offset
  destination : (shortcutStep^[clock] seed : ℤ) = 1 + 3 ^ excess * offset
  slope : shortcutSlope clock seed = 3 ^ (M + excess)

/-- Exact signed reference replay past the entire clock. -/
theorem triplingShiftedPositive_lift {M : ℕ} {A : ℤ} {u H X : ℕ}
    (profile : TriplingShiftedPositiveLanding M A)
    (hshape : (3 : ℤ) ^ M * u + A = 2 ^ (profile.clock + H) * X) :
    shortcutStep^[profile.clock] u = 1 + 2 ^ H * (3 ^ profile.excess * X) := by
  let t := profile.clock
  have hs : (3 : ℤ) ^ M * u + A = 2 ^ t * (2 ^ H * X) := by
    rw [← mul_assoc, ← pow_add]
    exact hshape
  have hd : (2 : ℤ) ^ t ∣ (3 : ℤ) ^ M * u - (3 : ℤ) ^ M * profile.seed := by
    refine ⟨2 ^ H * X - profile.offset, ?_⟩
    calc
      _ = ((3 : ℤ) ^ M * u + A) - ((3 : ℤ) ^ M * profile.seed + A) := by ring
      _ = _ := by rw [hs, profile.residue]; ring
  have hm : Nat.ModEq (2 ^ t) (3 ^ M * profile.seed) (3 ^ M * u) := by
    have hi : Int.ModEq (2 ^ t) ((3 : ℤ) ^ M * profile.seed) ((3 : ℤ) ^ M * u) :=
      Int.modEq_iff_dvd.mpr hd
    exact_mod_cast hi
  have hc : Nat.Coprime (2 ^ t) (3 ^ M) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hres := hm.cancel_left_of_coprime hc
  change profile.seed % 2 ^ t = u % 2 ^ t at hres
  rw [Nat.mod_eq_of_lt profile.seed_lt] at hres
  let q := u / 2 ^ t
  have hrep : u = profile.seed + 2 ^ t * q := by
    simpa [q, ← hres] using (Nat.mod_add_div u (2 ^ t)).symm
  have hcast : (u : ℤ) = profile.seed + 2 ^ t * q := by exact_mod_cast hrep
  have hscaled : (2 : ℤ) ^ t * (profile.offset + 3 ^ M * q) = 2 ^ t * (2 ^ H * X) := by
    calc
      _ = ((3 : ℤ) ^ M * profile.seed + A) + 3 ^ M * (2 ^ t * q) := by
        rw [profile.residue]
        ring
      _ = (3 : ℤ) ^ M * u + A := by rw [hcast]; ring
      _ = _ := hs
  have heq : profile.offset + (3 : ℤ) ^ M * q = 2 ^ H * X :=
    mul_left_cancel₀ (by positivity : (2 : ℤ) ^ t ≠ 0) hscaled
  have hNat : shortcutStep^[t] u = shortcutStep^[t] profile.seed + 3 ^ (M + profile.excess) * q := by
    rw [hrep, shortcutIterate_add_pow, profile.slope]
  have hInt : (shortcutStep^[t] u : ℤ) = 1 + 2 ^ H * (3 ^ profile.excess * X) := calc
    _ = (shortcutStep^[t] profile.seed : ℤ) + 3 ^ (M + profile.excess) * q := by exact_mod_cast hNat
    _ = 1 + 3 ^ profile.excess * (profile.offset + 3 ^ M * q) := by
      rw [profile.destination, pow_add]
      ring
    _ = _ := by rw [heq]; ring
  exact_mod_cast hInt

/-- Clearing the clocks of a prefix and its following halving run gives a signed reference. -/
theorem triplingUpperPrefix_shape {D g u v h m z w H X : ℕ}
    (hu : 3 ^ D * u = 1 + 2 ^ g * v) (ha : 2 ^ h * w = 3 ^ m * v + z)
    (hw : w = 2 ^ H * X) :
    (3 : ℤ) ^ (D + m) * u + ((2 : ℤ) ^ g * z - 3 ^ m) = 2 ^ (g + h + H) * X := by
  have huInt : (3 : ℤ) ^ D * u = 1 + 2 ^ g * v := by exact_mod_cast hu
  have haInt : (2 : ℤ) ^ h * w = 3 ^ m * v + z := by exact_mod_cast ha
  have hwInt : (w : ℤ) = 2 ^ H * X := by exact_mod_cast hw
  calc
    _ = (2 : ℤ) ^ g * (3 ^ m * v + z) := by
      rw [pow_add, mul_comm ((3 : ℤ) ^ D) (3 ^ m), mul_assoc, huInt]
      ring
    _ = _ := by rw [← haInt, hwInt, pow_add, pow_add]; ring

/-- Exact guard and price of a depth-zero helper after any known upper prefix. -/
theorem triplingAgreement_of_upperPrefixHalvingReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u g v h m z w H X L : ℕ}
    (profile : TriplingShiftedPositiveLanding (D + m) ((2 : ℤ) ^ g * z - 3 ^ m))
    (hphase : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u) (hg : 2 ≤ g)
    (hu : 3 ^ D * u = 1 + 2 ^ g * v) (hx : Odd X)
    (hrun : shortcutStep^[h] v = w) (ha : 2 ^ h * w = 3 ^ m * v + z) (hw : w = 2 ^ H * X)
    (hclock : profile.clock + 6 ≤ g + h + H) (hdrop : L + 9 ≤ g + h + H)
    (hmod : (2 ^ (g + h + H - L) * X) % 81 = 8)
    (hhelper : W ((1 + 2 ^ (g + h + H - L) * X) / 9) < W b)
    (hprice : 1048576 * (1 + 24 * (3 ^ max ((g + h + H - profile.clock) / 2 - 2 + profile.excess)
      ((g + h + H - L - 3) / 2 - 2) * X)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let G := g + h + H
  let t := profile.clock
  let E := profile.excess
  let Y := (2 : ℕ) ^ (G - L) * X
  let c := (1 + Y) / 9
  let k := (G - t) / 2 - 2
  let j := (G - L - 3) / 2 - 2
  let e := (G - t) % 2
  let e' := (G - L - 3) % 2
  change Y % 81 = 8 at hmod
  change t + 6 ≤ G at hclock
  change L + 9 ≤ G at hdrop
  have hY := Nat.mod_add_div Y 81
  rw [hmod] at hY
  have hc : 9 * c = 1 + Y := by dsimp [c]; omega
  have hcpos : 0 < c := by omega
  have hc9 : c % 9 = 1 := by omega
  have hk : 0 < k := by dsimp [k]; omega
  have hj : 0 < j := by dsimp [j]; omega
  have he : e ≤ 1 := by dsimp [e]; omega
  have he' : e' ≤ 1 := by dsimp [e']; omega
  have hkg : G = t + (2 * (k + 2) + e) := by dsimp [k, e]; omega
  have hjg : G - L = 3 + (2 * (j + 2) + e') := by dsimp [j, e']; omega
  have huPos : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hu
    omega
  have hul : P (9 * b - 1) ↔ P X := by
    rw [hb]
    exact (triplingUpperHalving_upperLabel hp huPos hg hphase hu).trans
      ((upperPrefixLabel hp hrun).trans (upperPrefixLabel hp (hw ▸ shortcutFork_halvings H X)))
  have hcu : P (9 * c - 1) ↔ P X := by
    rw [show 9 * c - 1 = Y by omega]
    exact upperPrefixLabel hp (shortcutFork_halvings (G - L) X)
  have hshape := triplingUpperPrefix_shape hu ha hw
  change (3 : ℤ) ^ (D + m) * u + (2 ^ g * z - 3 ^ m) = 2 ^ G * X at hshape
  rw [hkg] at hshape
  have hblift := triplingShiftedPositive_lift profile hshape
  have hclift : shortcutStep^[3] c = 1 + 2 ^ (2 * (j + 2) + e') * (3 ^ 0 * X) := by
    have hland : TriplingUpperHalvingLanding 2 3 0 := ⟨1, 1, by decide, by decide, by decide, by decide⟩
    apply triplingUpperHalving_lift hland
    rw [← hjg]
    exact hc
  rw [show 2 ^ (2 * (k + 2) + e) * (3 ^ profile.excess * X) =
    4 ^ (k + 2) * (2 ^ e * (3 ^ E * X)) by dsimp [E]; rw [pow_add, pow_mul]; ring] at hblift
  rw [show 2 ^ (2 * (j + 2) + e') * (3 ^ 0 * X) =
    4 ^ (j + 2) * (2 ^ e' * (3 ^ 0 * X)) by rw [pow_add, pow_mul]; ring] at hclift
  have hbl : P b ↔ P u := by rw [hb]; exact upperPrefixLabel hp (shortcutFork_halvings d u)
  exact triplingAgreement_of_mixedUpperHalvingEndpoints hp hW hj hk he he' hx hcpos hc9 hhelper
    (by simpa only [Nat.add_zero] using hprice) hbelow
    (hbl.trans (upperPrefixLabel hp hblift)) (upperPrefixLabel hp hclift) (hcu.trans hul.symm)

private theorem upperPrefixShortcutUnit {n : ℕ} (hn : n % 3 ≠ 0) : shortcutStep n % 3 ≠ 0 := by
  intro hz
  have hs := Nat.mod_add_div (shortcutStep n) 3
  have hm := Nat.mod_add_div n 3
  by_cases he : Even n
  · have hstep : 2 * shortcutStep n = n := by
      have := Nat.even_iff.mp he
      rw [shortcutStep, ite_eq_left he]
      omega
    omega
  · have hstep : 2 * shortcutStep n = 3 * n + 1 := by
      have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
      rw [shortcutStep, ite_eq_right he]
      omega
    omega

/-- The odd cofactor remains a unit modulo three after an arbitrary actual prefix. -/
theorem triplingUpperPrefix_unit {D g u v h w H X : ℕ}
    (hD : 0 < D) (hu : 3 ^ D * u = 1 + 2 ^ g * v)
    (hrun : shortcutStep^[h] v = w) (hw : w = 2 ^ H * X) : X % 3 ≠ 0 := by
  have hv : v % 3 ≠ 0 := by
    intro hv0
    have hl : (3 ^ D * u) % 3 = 0 := Nat.mod_eq_zero_of_dvd
      ((Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _))
    have hr : (2 ^ g * v) % 3 = 0 := by rw [Nat.mul_mod, hv0, mul_zero, Nat.zero_mod]
    rw [hu, Nat.add_mod, hr] at hl
    exact (by decide : (1 % 3 + 0) % 3 ≠ 0) hl
  have hn : ∀ j, shortcutStep^[j] v % 3 ≠ 0 := by
    intro j
    induction j with
    | zero => exact hv
    | succ j ih => rw [iterate_succ_apply']; exact upperPrefixShortcutUnit ih
  have hX := hn h
  rw [hrun, hw, Nat.mul_mod] at hX
  intro hz
  rw [hz, mul_zero, Nat.zero_mod] at hX
  exact hX rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem upperPrefixUnits81 : ∀ r : Fin 81, r.val % 3 ≠ 0 →
    ∃ e : Fin 54, (2 ^ e.val * r.val) % 81 = 8 := by decide

/-- Any interval of 54 consecutive drops below the total clock gives a helper residue. -/
theorem triplingUpperPrefix_chooseDrop {L₀ G X : ℕ} (hG : L₀ + 53 ≤ G) (hx : X % 3 ≠ 0) :
    ∃ L, L₀ ≤ L ∧ L ≤ L₀ + 53 ∧ (2 ^ (G - L) * X) % 81 = 8 := by
  let T := G - (L₀ + 53)
  let Y := (2 : ℕ) ^ T * X
  have hY : Y % 3 ≠ 0 := by
    intro hy
    have hcop : Nat.Coprime 3 (2 ^ T) := (by decide : Nat.Coprime 3 2).pow_right _
    exact hx (Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hy)))
  have hr : (Y % 81) % 3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81)]
  obtain ⟨e, he⟩ := upperPrefixUnits81 ⟨Y % 81, Nat.mod_lt _ (by decide)⟩ hr
  change (2 ^ e.val * (Y % 81)) % 81 = 8 at he
  have he' : (2 ^ e.val * Y) % 81 = 8 := by
    simpa only [Nat.mul_mod, Nat.mod_mod] using he
  have hLt := e.isLt
  let L := L₀ + 53 - e.val
  have hL : G - L = e.val + T := by dsimp [L, T]; omega
  exact ⟨L, by dsimp [L]; omega, by dsimp [L]; omega, by rw [hL, pow_add, mul_assoc]; exact he'⟩

/-- A quantitative positive-phase budget with an arbitrary prefix size bound. -/
theorem triplingUpperPrefix_positiveBudget {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {B F J G X b : ℕ} (hLong : 6 * (B + 25 + 2 * F) ≤ G) (hJ : J ≤ G / 2 + F)
    (hX : 0 < X) (hsize : 2 ^ G * X < 2 ^ B * b) :
    1048576 * (1 + 24 * (3 ^ J * X)) < W b := by
  let K := G / 2
  let C := B + 25 + 2 * F
  have hK : 3 * C ≤ K := by dsimp [C, K]; omega
  have hpow : (2 : ℕ) ^ C * 3 ^ K ≤ 4 ^ K := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hK
    have hfirst : (2 : ℕ) ^ C * 3 ^ (3 * C) ≤ 4 ^ (3 * C) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    rw [hr, pow_add (3 : ℕ) (3 * C) r, pow_add (4 : ℕ) (3 * C) r, ← mul_assoc]
    exact Nat.mul_le_mul hfirst (Nat.pow_le_pow_left (by decide) r)
  have hconst : (2 : ℕ) ^ B * (1048576 * 25) * 3 ^ F ≤ 2 ^ C := calc
    _ ≤ 2 ^ B * 2 ^ 25 * 2 ^ (2 * F) := by
      have hF : (3 : ℕ) ^ F ≤ 2 ^ (2 * F) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by decide)) hF
    _ = _ := by
      change _ = (2 : ℕ) ^ (B + 25 + 2 * F)
      rw [pow_add (2 : ℕ) (B + 25) (2 * F), pow_add (2 : ℕ) B 25]
  have hKpow : (4 : ℕ) ^ K ≤ 2 ^ G := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega)
  have hq : 0 < 3 ^ J * X := by positivity
  have hscaled : (2 : ℕ) ^ B * (1048576 * (1 + 24 * (3 ^ J * X))) < 2 ^ B * b := calc
    _ ≤ (2 ^ B * (1048576 * 25)) * (3 ^ J * X) := by
      have hp : 1 + 24 * (3 ^ J * X) ≤ 25 * (3 ^ J * X) := by omega
      simpa only [mul_assoc] using Nat.mul_le_mul_left (2 ^ B) (Nat.mul_le_mul_left 1048576 hp)
    _ ≤ (2 ^ B * (1048576 * 25)) * (3 ^ (K + F) * X) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hJ))
    _ = (2 ^ B * (1048576 * 25) * 3 ^ F) * (3 ^ K * X) := by rw [pow_add]; ring
    _ ≤ (2 ^ C * 3 ^ K) * X := by
      simpa only [mul_assoc] using Nat.mul_le_mul_right (3 ^ K * X) hconst
    _ ≤ 2 ^ G * X := Nat.mul_le_mul_right _ (hpow.trans hKpow)
    _ < _ := hsize
  exact (Nat.lt_of_mul_lt_mul_left hscaled).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))

/-- A long run pays for a helper and both replays with only a size bound for the prefix. -/
theorem triplingAgreement_of_upperPrefixHalvingReturnWithCap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u g v h m z w H X B F : ℕ}
    (profile : TriplingShiftedPositiveLanding (D + m) ((2 : ℤ) ^ g * z - 3 ^ m))
    (hphase : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u) (hg : 2 ≤ g)
    (hu : 3 ^ D * u = 1 + 2 ^ g * v) (hx : Odd X)
    (hrun : shortcutStep^[h] v = w) (ha : 2 ^ h * w = 3 ^ m * v + z) (hw : w = 2 ^ H * X)
    (hclock : profile.clock + 6 ≤ g + h + H) (hE : profile.excess ≤ profile.clock / 2 + F)
    (hLong : 6 * (B + 25 + 2 * F) ≤ g + h + H) (hsize : 2 ^ (g + h + H) * X < 2 ^ B * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let G := g + h + H
  change 6 * (B + 25 + 2 * F) ≤ G at hLong
  change profile.clock + 6 ≤ G at hclock
  have hx3 := triplingUpperPrefix_unit (show 0 < D by omega) hu hrun hw
  obtain ⟨L, hL, hLmax, hmod⟩ := triplingUpperPrefix_chooseDrop (L₀ := B + 20)
    (show B + 20 + 53 ≤ G by omega) hx3
  have hdrop : L + 9 ≤ G := by omega
  let Y := (2 : ℕ) ^ (G - L) * X
  let c := (1 + Y) / 9
  have hY := Nat.mod_add_div Y 81
  change Y % 81 = 8 at hmod
  rw [hmod] at hY
  have hc : 9 * c = 1 + Y := by dsimp [c]; omega
  have hX := hx.pos
  have hYpos : 0 < Y := by dsimp [Y]; positivity
  have hcle : c ≤ Y := by omega
  have hfac : 2 ^ L * Y = 2 ^ G * X := by
    dsimp [Y]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (show L ≤ G by omega)]
  have hscaled : (2 : ℕ) ^ B * (1048576 * c) < 2 ^ B * b := calc
    _ ≤ 2 ^ B * (1048576 * Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcle)
    _ = 2 ^ (B + 20) * Y := by rw [pow_add, mul_assoc]; rfl
    _ ≤ 2 ^ L * Y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hL)
    _ < _ := by rwa [hfac]
  have hhelper : W c < W b := (hW.2.1 c).trans_lt
    ((Nat.lt_of_mul_lt_mul_left hscaled).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hJ : max ((G - profile.clock) / 2 - 2 + profile.excess) ((G - L - 3) / 2 - 2) ≤ G / 2 + F := by
    rw [max_le_iff]
    omega
  exact triplingAgreement_of_upperPrefixHalvingReturn hp hW profile hphase hb hg hu hx hrun ha hw
    hclock hdrop hmod hhelper (triplingUpperPrefix_positiveBudget hW hLong hJ hX hsize) hbelow

#print axioms triplingShiftedPositive_lift
#print axioms triplingUpperPrefix_shape
#print axioms triplingAgreement_of_upperPrefixHalvingReturn
#print axioms triplingUpperPrefix_chooseDrop
#print axioms triplingAgreement_of_upperPrefixHalvingReturnWithCap

end CollatzConjecture
