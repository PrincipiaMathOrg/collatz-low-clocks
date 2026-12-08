import Collatz.Ledger.TriplingShortUpperAdjacentReturn

namespace CollatzConjecture

open Function

private theorem adjacentGeneral_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem adjacentGeneral_belowWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    (b : ℕ) : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)

private theorem adjacentGeneral_oddParent {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x : ℕ} (hx : Odd x) : P x ↔ P (3 * x + 1) := by
  have he : Even (3 * x + 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hx; omega)
  have h : shortcutStep x = shortcutStep (3 * x + 1) := by
    simp [shortcutStep, Nat.not_even_iff_odd.mpr hx, he]
  have hpx := hp x
  rw [h] at hpx
  exact hpx.trans (hp (3 * x + 1)).symm

private theorem adjacentGeneral_replay {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k x : ℕ) : P (1 + 4 ^ k * x) ↔ P (1 + 3 ^ k * x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have ht : shortcutStep^[2] (1 + 4 * (4 ^ k * x)) = 1 + 3 * (4 ^ k * x) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, shortcutIterate_add_pow,
        show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
    rw [show 4 ^ (k + 1) * x = 4 * (4 ^ k * x) by rw [pow_succ]; ring,
      show 3 ^ (k + 1) * x = 3 ^ k * (3 * x) by rw [pow_succ]; ring]
    rw [show 3 * (4 ^ k * x) = 4 ^ k * (3 * x) by ring] at ht
    exact (adjacentGeneral_label hp ht).trans (ih (3 * x))

private theorem adjacentReturn_mod81 {b : ℕ} (h243 : b % 243 = 154) : b % 81 = 73 := by
  rw [← Nat.mod_mod_of_dvd b (show 81 ∣ 243 by decide), h243]

set_option maxHeartbeats 800000 in
/-- The lower-label attachment with `d-27` upper halvings fits the full cap at every eligible depth. -/
theorem triplingAdjacent_lowerComparison {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d u : ℕ} (hd : 27 ≤ d) (hu : 0 < u) (h243 : (2 ^ d * u) % 243 = 154) :
    let a := (1 + 2 ^ (d - 27) * u) / 9
    0 < a ∧ a % 9 = 1 ∧ W a < W (2 ^ d * u) ∧ 9 * a - 1 = 2 ^ (d - 27) * u := by
  let s := 2 ^ (d - 27) * u
  let a := (1 + s) / 9
  change 0 < a ∧ a % 9 = 1 ∧ W a < W (2 ^ d * u) ∧ 9 * a - 1 = s
  have hs : 0 < s := by dsimp [s]; positivity
  have hb : 2 ^ d * u = 2 ^ 27 * s := by
    have he : d = 27 + (d - 27) := by omega
    have hpow := (congrArg (fun n : ℕ => (2 : ℕ) ^ n) he).trans (pow_add _ _ _)
    rw [hpow, mul_assoc]
  have hm : Nat.ModEq 81 (2 ^ 27 * s) 73 := by
    rw [← hb]
    exact adjacentReturn_mod81 h243
  have hmul := hm.mul_left 80
  rw [← mul_assoc] at hmul
  have hcanon := (show Nat.ModEq 81 (80 * 2 ^ 27) 1 by decide).mul_right s
  have hs8 : s % 81 = 8 := by simpa [Nat.ModEq] using hcanon.symm.trans hmul
  have hsplit : s = 8 + 81 * (s / 81) := by
    rw [← hs8]
    exact (Nat.mod_add_div s 81).symm
  have ha : a = 1 + 9 * (s / 81) := by dsimp [a]; omega
  have hcap : 1048576 * a < 2 ^ d * u := by
    rw [hb]
    exact (Nat.mul_le_mul_left 1048576 (show a ≤ s by omega)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by decide) hs)
  exact ⟨by omega, by omega, (hW.2.1 a).trans_lt
    (hcap.trans_le (adjacentGeneral_belowWeight hW _)), by omega⟩

private theorem adjacentGeneral_noShortShift (k : Fin 78) (hk : 28 ≤ (k : ℕ)) :
    (2 ^ (k : ℕ) * 73) % 81 ≠ 8 := by
  have h : ∀ j : Fin 78, 28 ≤ (j : ℕ) → (2 ^ (j : ℕ) * 73) % 81 ≠ 8 := by decide
  exact h k hk

/-- Below depth 27 even the full cap cannot pay an admissible halving-only lower attachment. -/
theorem triplingAdjacent_noHalvingComparisonBelow27 {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d u e a : ℕ} (hd : d < 27) (h243 : (2 ^ d * u) % 243 = 154) (ha9 : a % 9 = 1)
    (ha : 9 * a - 1 = 2 ^ e * u) : ¬ W a < W (2 ^ d * u) := by
  intro hs
  have hcost := (adjacentGeneral_belowWeight hW a).trans_lt (hs.trans_le (hW.2.1 _))
  have he : e < d + 24 := by
    by_contra! hbigger
    have h := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hbigger)
    rw [show (2 : ℕ) ^ (d + 24) * u = 2 ^ 24 * (2 ^ d * u) by rw [pow_add]; ring, ← ha] at h
    omega
  let k := e + 54 - d
  have hk : k + d = e + 54 := by dsimp [k]; omega
  have hleft := (show Nat.ModEq 81 (2 ^ d * u) 73 from adjacentReturn_mod81 h243).mul_left (2 ^ k)
  have hright : Nat.ModEq 81 (2 ^ k * (2 ^ d * u)) (2 ^ e * u) := by
    rw [← mul_assoc, ← pow_add, hk, pow_add]
    simpa only [mul_one] using ((show Nat.ModEq 81 (2 ^ 54) 1 by decide).mul_left (2 ^ e)).mul_right u
  have haEq : a = 1 + 9 * (a / 9) := by rw [← ha9]; exact (Nat.mod_add_div a 9).symm
  have ha8 : Nat.ModEq 81 (2 ^ e * u) 8 := by
    rw [← ha]
    change (9 * a - 1) % 81 = 8 % 81
    omega
  have h := hleft.symm.trans (hright.trans ha8)
  have hlt : k < 78 := by dsimp [k]; omega
  have hle : 28 ≤ k := by dsimp [k]; omega
  exact adjacentGeneral_noShortShift ⟨k, hlt⟩ hle h

/-- From depth 30 the same three lower shortcuts give a positive-cycle reference. -/
theorem triplingAdjacent_lowerReplay {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d u : ℕ} (hd : 30 ≤ d) (hu : 0 < u) (h243 : (2 ^ d * u) % 243 = 154)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P u ↔ P (1 + 2 ^ (d - 30) * u) := by
  let s := 2 ^ (d - 30) * u
  let a := (1 + 2 ^ (d - 27) * u) / 9
  obtain ⟨ha, ha9, hacost, hA⟩ := triplingAdjacent_lowerComparison hW (show 27 ≤ d by omega) hu h243
  change 0 < a at ha
  change a % 9 = 1 at ha9
  change W a < W (2 ^ d * u) at hacost
  change 9 * a - 1 = 2 ^ (d - 27) * u at hA
  have hscale : 2 ^ (d - 27) * u = 8 * s := by
    have he : d - 27 = 3 + (d - 30) := by omega
    rw [he, pow_add]
    exact mul_assoc _ _ _
  have hb : 2 ^ d * u = 2 ^ 30 * s := by
    have he : d = 30 + (d - 30) := by omega
    have hpow := (congrArg (fun n : ℕ => (2 : ℕ) ^ n) he).trans (pow_add _ _ _)
    rw [hpow, mul_assoc]
  have hm : Nat.ModEq 81 (2 ^ 30 * s) 73 := by
    rw [← hb]
    exact adjacentReturn_mod81 h243
  have hmul := hm.mul_left 10
  rw [← mul_assoc] at hmul
  have hcanon := (show Nat.ModEq 81 (10 * 2 ^ 30) 1 by decide).mul_right s
  have hs : s % 81 = 1 := by simpa [Nat.ModEq] using hcanon.symm.trans hmul
  let k := s / 81
  have hk : s = 1 + 81 * k := by rw [← hs]; exact (Nat.mod_add_div s 81).symm
  have haShape : a = 1 + 72 * k := by rw [hscale] at hA; omega
  have hl : shortcutStep^[3] a = 1 + s := by
    rw [haShape, show 72 * k = 2 ^ 3 * (9 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[3] 1 = 2 by decide, show shortcutSlope 3 1 = 9 by decide, hk]
    ring
  have hr : P (9 * a - 1) ↔ P u := by
    rw [hA]
    exact adjacentGeneral_label hp (shortcutFork_halvings (d - 27) u)
  exact hr.symm.trans ((hbelow a ha ha9 hacost).symm.trans (adjacentGeneral_label hp hl))

private theorem adjacentReturn_upperPhase {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {d u : ℕ} (hu : 0 < u) (hphase : (3 ^ d * u) % 4 = 1) :
    P (2 * (2 ^ d * u) - 1) ↔ P (9 * (2 ^ d * u) - 1) := by
  let x := 3 ^ d * u
  have h3x : (3 * x) % 4 = 3 := by
    change x % 4 = 1 at hphase
    rw [Nat.mul_mod, hphase]
  have hl := adaptive_odd_shift (d + 1) u hu
  rw [show (2 : ℕ) ^ (d + 1) * u = 2 * (2 ^ d * u) by rw [pow_succ]; ring,
    show (3 : ℕ) ^ (d + 1) * u = 3 * x by dsimp [x]; rw [pow_succ]; ring] at hl
  have hr := adaptive_odd_shift d (9 * u) (Nat.mul_pos (by decide) hu)
  rw [show (2 : ℕ) ^ d * (9 * u) = 9 * (2 ^ d * u) by ring,
    show (3 : ℕ) ^ d * (9 * u) = 3 * (3 * x) by dsimp [x]; ring] at hr
  exact (adjacentGeneral_label hp hl).trans ((adaptive_free_phase hp h3x).trans
    (adjacentGeneral_label hp hr).symm)

/-- The two attachments reduce the adjacent ternary lift to explicit positive-cycle inputs. -/
theorem triplingAgreement_of_adjacentTernaryReplay {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d u : ℕ} (hd : 30 ≤ d) (hu : 0 < u) (hphase : (3 ^ d * u) % 4 = 1)
    (h243 : (2 ^ d * u) % 243 = 154)
    (h1 : ((16 * (2 ^ d * u) - 7) / 27) % 4782969 ≠ 1)
    (h17 : ((16 * (2 ^ d * u) - 7) / 27) % 4782969 ≠ 4782952)
    (hbridge : P (1 + 2 ^ (d - 30) * u) ↔ P (1 + 2 ^ d * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  calc
    P (2 ^ d * u) ↔ P u := adjacentGeneral_label hp (shortcutFork_halvings d u)
    _ ↔ P (1 + 2 ^ (d - 30) * u) := triplingAdjacent_lowerReplay hp hW hd hu h243 hbelow
    _ ↔ P (1 + 2 ^ d * u) := hbridge
    _ ↔ P (2 ^ d * u + 1) := by rw [Nat.add_comm]
    _ ↔ P (2 * (2 ^ d * u) - 1) := triplingAgreement_of_adjacentHighAttachment hp hW h243 h1 h17 hbelow
    _ ↔ P (9 * (2 ^ d * u) - 1) := adjacentReturn_upperPhase hp hu hphase

private theorem adjacentGeneral_coordinate {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {i e u : ℕ} (he : e ≤ 1) (hu : Odd u)
    (hmixed : e = 1 → (P (3 ^ i * u) ↔ P (2 + 3 ^ (i + 2) * u))) :
    P (1 + 2 ^ (2 * (i + 1) + e) * u) ↔ P (3 ^ i * u) := by
  have hb : (2 : ℕ) ^ (2 * (i + 1) + e) * u = 4 ^ (i + 1) * (2 ^ e * u) := by
    rw [pow_add, pow_mul]
    ring
  rw [hb]
  have h := adjacentGeneral_replay hp (i + 1) (2 ^ e * u)
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · rw [show 1 + 3 ^ (i + 1) * (2 ^ 0 * u) = 3 * (3 ^ i * u) + 1 by rw [pow_succ]; ring] at h
    exact h.trans (adjacentGeneral_oddParent hp (((by decide : Odd 3).pow).mul hu)).symm
  · have hs : shortcutStep^[1] (1 + 3 ^ (i + 1) * (2 ^ 1 * u)) = 2 + 3 ^ (i + 2) * u := by
      have hePow : (3 : ℕ) ^ (i + 2) = 3 ^ (i + 1) * 3 := by
        rw [show i + 2 = (i + 1) + 1 by omega, pow_succ]
      rw [show 1 + 3 ^ (i + 1) * (2 ^ 1 * u) = 1 + 2 ^ 1 * (3 ^ (i + 1) * u) by ring,
        shortcutIterate_add_pow, show shortcutStep^[1] 1 = 2 by decide,
        show shortcutSlope 1 1 = 3 by decide, hePow]
      ring
    exact h.trans ((adjacentGeneral_label hp hs).trans (hmixed rfl).symm)

/-- The upper and lower attachments have direct positive phase indices fifteen apart. -/
theorem triplingAgreement_of_adjacentTernaryPhases {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d i j e u : ℕ} (hd : d = 2 * (i + 16) + e) (hj : j = i + 15) (he : e ≤ 1)
    (hu : Odd u) (hphase : (3 ^ d * u) % 4 = 1) (h243 : (2 ^ d * u) % 243 = 154)
    (h1 : ((16 * (2 ^ d * u) - 7) / 27) % 4782969 ≠ 1)
    (h17 : ((16 * (2 ^ d * u) - 7) / 27) % 4782969 ≠ 4782952)
    (hmixedLow : e = 1 → (P (3 ^ i * u) ↔ P (2 + 3 ^ (i + 2) * u)))
    (hmixedHigh : e = 1 → (P (3 ^ j * u) ↔ P (2 + 3 ^ (j + 2) * u)))
    (hbridge : P (3 ^ i * u) ↔ P (3 ^ j * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hl := adjacentGeneral_coordinate hp he hu hmixedLow
  have hr := adjacentGeneral_coordinate hp he hu hmixedHigh
  rw [show 2 * (i + 1) + e = d - 30 by omega] at hl
  rw [show 2 * (j + 1) + e = d by omega] at hr
  exact triplingAgreement_of_adjacentTernaryReplay hp hW (by omega) hu.pos hphase h243 h1 h17
    (hl.trans (hbridge.trans hr.symm)) hbelow

/-- At even depths the pure positive phase bridge is the only label hypothesis. -/
theorem triplingAgreement_of_adjacentTernaryEvenPhases {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d i u : ℕ} (hd : d = 2 * (i + 16))
    (hu : Odd u) (hphase : (3 ^ d * u) % 4 = 1) (h243 : (2 ^ d * u) % 243 = 154)
    (h1 : ((16 * (2 ^ d * u) - 7) / 27) % 4782969 ≠ 1)
    (h17 : ((16 * (2 ^ d * u) - 7) / 27) % 4782969 ≠ 4782952)
    (hbridge : P (3 ^ i * u) ↔ P (3 ^ (i + 15) * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  exact triplingAgreement_of_adjacentTernaryPhases hp hW (e := 0) (by omega) rfl (by decide)
    hu hphase h243 h1 h17 (by omega) (by omega) hbridge hbelow

/-- The direct comparison for an odd endpoint at phase index `i`. -/
def triplingPositiveMixedBase (i u : ℕ) : ℕ := 1 + 12 * (3 ^ (i - 1) * u)

/-- A light comparison whose two arms reach those of the direct odd endpoint comparison. -/
def triplingPositiveMixedProxy (i u : ℕ) : ℕ := 172 + 2 ^ 24 * (3 ^ (i - 9) * u)

private theorem adjacentGeneral_mixedEndpoint {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i u : ℕ} (hi : 1 ≤ i) (hu : Odd u)
    (hpaid : P (triplingPositiveMixedBase i u) ↔ P (9 * triplingPositiveMixedBase i u - 1)) :
    P (3 ^ i * u) ↔ P (2 + 3 ^ (i + 2) * u) := by
  let q := 3 ^ (i - 1) * u
  have hq : Odd q := ((by decide : Odd 3).pow).mul hu
  have hp3 : P (3 * q) ↔ P (3 * (3 * q) + 1) := adjacentGeneral_oddParent hp ((by decide : Odd 3).mul hq)
  have hl := adjacentGeneral_replay hp 1 (3 * q)
  rw [show 1 + 4 ^ 1 * (3 * q) = 1 + 12 * q by ring,
    show 1 + 3 ^ 1 * (3 * q) = 3 * (3 * q) + 1 by ring] at hl
  change P (1 + 12 * q) ↔ P (9 * (1 + 12 * q) - 1) at hpaid
  rw [show 9 * (1 + 12 * q) - 1 = 2 ^ 2 * (27 * q + 2) by omega] at hpaid
  have h := hp3.trans (hl.symm.trans (hpaid.trans (adjacentGeneral_label hp (shortcutFork_halvings 2 _))))
  have hf : (3 : ℕ) ^ i = 3 ^ (i - 1) * 3 := by
    rw [← pow_succ]
    exact congrArg (fun e : ℕ => (3 : ℕ) ^ e) (by omega)
  have hf' : (3 : ℕ) ^ (i + 2) = 3 ^ (i - 1) * 27 := by
    rw [← show (3 : ℕ) ^ 3 = 27 by decide, ← pow_add]
    exact congrArg (fun e : ℕ => (3 : ℕ) ^ e) (by omega)
  rw [show 3 * q = 3 ^ i * u by dsimp [q]; rw [hf]; ring,
    show 27 * q + 2 = 2 + 3 ^ (i + 2) * u by dsimp [q]; rw [hf']; ring] at h
  exact h

/-- An odd endpoint can use its direct comparison when that comparison fits the rank. -/
theorem triplingPositive_mixedEndpoint_ofPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b i u : ℕ} (hi : 2 ≤ i) (hu : Odd u)
    (hcost : W (triplingPositiveMixedBase i u) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ i * u) ↔ P (2 + 3 ^ (i + 2) * u) := by
  let q := 3 ^ (i - 1) * u
  have hq : 3 ∣ q := (show (3 : ℕ) ∣ 3 ^ (i - 1) from
    Nat.pow_dvd_pow 3 (show 1 ≤ i - 1 by omega)).trans (dvd_mul_right _ _)
  have hm := Nat.mod_eq_zero_of_dvd hq
  have hc9 : triplingPositiveMixedBase i u % 9 = 1 := by
    change (1 + 12 * q) % 9 = 1
    omega
  have hcp : 0 < triplingPositiveMixedBase i u := by unfold triplingPositiveMixedBase; omega
  exact adjacentGeneral_mixedEndpoint hp (by omega) hu (hbelow _ hcp hc9 hcost)

private theorem adjacentGeneral_avoid {x m r n a : ℕ} (hm : n ∣ m) (hx : x % n = a)
    (hr : r % n ≠ a) : x % m ≠ r := by
  intro h
  have he := congrArg (fun y : ℕ => y % n) h
  rw [Nat.mod_mod_of_dvd _ hm, hx] at he
  exact hr he.symm

private theorem adjacentGeneral_proxyWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {x : ℕ} (h16 : x % 16 = 12) (h81 : x % 81 = 10) : W x = x := by
  have avoid16 (m r : ℕ) (hm : 16 ∣ m) (hr : r % 16 ≠ 12) : x % m ≠ r :=
    adjacentGeneral_avoid hm h16 hr
  have avoid81 (r : ℕ) (hr : r % 81 ≠ 10) : x % 4782969 ≠ r :=
    adjacentGeneral_avoid (show 81 ∣ 4782969 by decide) h81 hr
  have hx1 : x % 16 ≠ 1 := by omega
  have hx4 : x % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd x (show 4 ∣ 16 by decide), h16]
    decide
  have hc : extendedTriplingWeight x = x := by
    simp only [extendedTriplingWeight, avoid16 8192 2031 (by decide) (by decide), hx1,
      avoid81 1 (by decide), avoid81 4782952 (by decide),
      avoid16 1099511627776 1099511627759 (by decide) (by decide),
      avoid16 1099511627776 1099511627768 (by decide) (by decide),
      avoid16 1099511627776 1099511627775 (by decide) (by decide),
      avoid16 1099511627776 0 (by decide) (by decide), ite_false, one_mul]
  exact le_antisymm (hW.2.2 x hc (Or.inl hx4) (avoid16 262144 194543 (by decide) (by decide)))
    (adjacentGeneral_belowWeight hW x)

/-- From index 13 the odd endpoint's proxy avoids the raised rank and needs only a strict numerical budget. -/
theorem triplingPositive_mixedEndpoint_ofProxy {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b i u : ℕ} (hi : 13 ≤ i) (hu : Odd u) (hcost : triplingPositiveMixedProxy i u < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ i * u) ↔ P (2 + 3 ^ (i + 2) * u) := by
  let q := 4 * (3 ^ (i - 9) * u)
  let x := triplingPositiveMixedProxy i u
  let y := triplingPositiveMixedBase i u
  have hxf : x = 172 + 2 ^ 22 * q := by dsimp [x, triplingPositiveMixedProxy, q]; ring
  have hyf : y = 1 + 3 ^ 9 * q := by
    have he : i - 1 = 8 + (i - 9) := by omega
    dsimp [y, triplingPositiveMixedBase, q]
    rw [he, pow_add]
    ring
  have hx16 : x % 16 = 12 := by rw [hxf]; omega
  have hq : 81 ∣ q := dvd_mul_of_dvd_right
    ((show (81 : ℕ) ∣ 3 ^ (i - 9) from Nat.pow_dvd_pow 3 (show 4 ≤ i - 9 by omega)).trans
      (dvd_mul_right _ _)) 4
  have hx81 : x % 81 = 10 := by
    obtain ⟨k, hk⟩ := hq
    rw [hxf, hk]
    omega
  have hx9 : x % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd x (show 9 ∣ 81 by decide), hx81]
  have hpaid := hbelow x (by omega) hx9 ((adjacentGeneral_proxyWeight hW hx16 hx81).le.trans_lt
    (hcost.trans_le (adjacentGeneral_belowWeight hW b)))
  have hl : shortcutStep^[22] x = y := by
    rw [hxf, shortcutIterate_add_pow, show shortcutStep^[22] 172 = 1 by decide,
      show shortcutSlope 22 172 = 3 ^ 9 by decide, hyf]
  have hr : shortcutStep^[22] (9 * x - 1) = 9 * y - 1 := by
    rw [show 9 * x - 1 = 1547 + 2 ^ 22 * (9 * q) by rw [hxf]; omega,
      shortcutIterate_add_pow, show shortcutStep^[22] 1547 = 8 by decide,
      show shortcutSlope 22 1547 = 3 ^ 9 by decide, hyf]
    omega
  exact adjacentGeneral_mixedEndpoint hp (by omega) hu
    ((adjacentGeneral_label hp hl).symm.trans (hpaid.trans (adjacentGeneral_label hp hr)))

private theorem adjacentGeneral_oddBudgets {i u : ℕ} (hi : 2 ≤ i) (hu : 0 < u) :
    1048576 * triplingPositiveMixedBase i u < 2 ^ (2 * (i + 16) + 1) * u ∧
    triplingPositiveMixedProxy (i + 15) u < 2 ^ (2 * (i + 16) + 1) * u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h3 : 0 < (3 : ℕ) ^ k := by positivity
  have hpow : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
  have hb : (2 : ℕ) ^ (2 * (2 + k + 16) + 1) * u = 4 ^ k * (2 ^ 37 * u) := by
    rw [show 2 * (2 + k + 16) + 1 = 37 + 2 * k by omega, pow_add, pow_mul]
    ring
  constructor
  · have hl : 1048576 * (1 + 36 * u) < 2 ^ 37 * u := by
      norm_num [Nat.mul_add, Nat.mul_assoc]
      omega
    rw [hb]
    calc
      1048576 * triplingPositiveMixedBase (2 + k) u = 1048576 * (1 + 3 ^ k * (36 * u)) := by
        unfold triplingPositiveMixedBase
        rw [show 2 + k - 1 = 1 + k by omega, pow_add]
        ring
      _ ≤ 1048576 * (3 ^ k * (1 + 36 * u)) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_add, Nat.mul_one]
        omega
      _ = 3 ^ k * (1048576 * (1 + 36 * u)) := by ring
      _ < 3 ^ k * (2 ^ 37 * u) := Nat.mul_lt_mul_of_pos_left hl h3
      _ ≤ 4 ^ k * (2 ^ 37 * u) := Nat.mul_le_mul_right _ hpow
  · have hr : 172 + 2 ^ 24 * (3 ^ 8 * u) < 2 ^ 37 * u := by
      norm_num [Nat.mul_assoc]
      omega
    rw [hb]
    calc
      triplingPositiveMixedProxy (2 + k + 15) u = 172 + 3 ^ k * (2 ^ 24 * (3 ^ 8 * u)) := by
        unfold triplingPositiveMixedProxy
        rw [show 2 + k + 15 - 9 = 8 + k by omega, pow_add]
        ring
      _ ≤ 3 ^ k * (172 + 2 ^ 24 * (3 ^ 8 * u)) := by
        rw [Nat.mul_add]
        have h172 := Nat.mul_le_mul_right 172 (show 1 ≤ 3 ^ k by omega)
        omega
      _ < 3 ^ k * (2 ^ 37 * u) := Nat.mul_lt_mul_of_pos_left hr h3
      _ ≤ 4 ^ k * (2 ^ 37 * u) := Nat.mul_le_mul_right _ hpow

/-- At odd depths from 37, the two mixed endpoint prices follow from the binary depth alone. -/
theorem triplingAgreement_of_adjacentTernaryOddPhases {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d i u : ℕ} (hd : d = 2 * (i + 16) + 1) (hi : 2 ≤ i)
    (hu : Odd u) (hphase : (3 ^ d * u) % 4 = 1) (h243 : (2 ^ d * u) % 243 = 154)
    (h1 : ((16 * (2 ^ d * u) - 7) / 27) % 4782969 ≠ 1)
    (h17 : ((16 * (2 ^ d * u) - 7) / 27) % 4782969 ≠ 4782952)
    (hbridge : P (3 ^ i * u) ↔ P (3 ^ (i + 15) * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hl, hr⟩ := adjacentGeneral_oddBudgets hi hu.pos
  rw [← hd] at hl hr
  have hlcost := (hW.2.1 _).trans_lt (hl.trans_le (adjacentGeneral_belowWeight hW _))
  have hlow := triplingPositive_mixedEndpoint_ofPrice hp hi hu hlcost hbelow
  have hhigh := triplingPositive_mixedEndpoint_ofProxy hp hW (by omega) hu hr hbelow
  exact triplingAgreement_of_adjacentTernaryPhases hp hW hd rfl (by decide) hu hphase h243 h1 h17
    (fun _ => hlow) (fun _ => hhigh) hbridge hbelow

#print axioms triplingAdjacent_lowerComparison
#print axioms triplingAdjacent_noHalvingComparisonBelow27
#print axioms triplingAdjacent_lowerReplay
#print axioms triplingAgreement_of_adjacentTernaryReplay
#print axioms triplingAgreement_of_adjacentTernaryPhases
#print axioms triplingPositive_mixedEndpoint_ofPrice
#print axioms triplingPositive_mixedEndpoint_ofProxy
#print axioms triplingAgreement_of_adjacentTernaryEvenPhases
#print axioms triplingAgreement_of_adjacentTernaryOddPhases


end CollatzConjecture
