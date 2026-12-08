import Collatz.Ledger.TriplingResonantDepthZero
import Collatz.Ledger.TriplingFreePhase

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000

private theorem reserveReturnLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem reserveReturnLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h32 : c % 32 = 10 ∨ c % 32 = 30)
    (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) : W c = c := by
  have hav {m r : ℕ} (hd : 32 ∣ m) (h10 : r % 32 ≠ 10) (h30 : r % 32 ≠ 30) : c % m ≠ r := by
    intro h
    have hmod : c % 32 = r % 32 := by rw [← Nat.mod_mod_of_dvd c hd, h]
    rcases h32 with h32 | h32 <;> rw [hmod] at h32
    · exact h10 h32
    · exact h30 h32
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 32)]
    rcases h32 with h32 | h32 <;> rw [h32] <;> decide
  have h16 : c % 16 ≠ 1 := by
    intro h
    apply h4
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16), h]
  have hlight : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h16, h1, h17,
      hav (m := 8192) (r := 2031) (by decide) (by decide) (by decide),
      hav (m := 1099511627776) (r := 1099511627759) (by decide) (by decide) (by decide),
      hav (m := 1099511627776) (r := 1099511627768) (by decide) (by decide) (by decide),
      hav (m := 1099511627776) (r := 1099511627775) (by decide) (by decide) (by decide),
      hav (m := 1099511627776) (r := 0) (by decide) (by decide) (by decide), ite_false, one_mul]
  exact le_antisymm
    (hW.2.2 c hlight (Or.inl h4) (hav (m := 262144) (r := 194543) (by decide) (by decide) (by decide)))
    ((extendedTriplingWeight_ge c).trans (hW.1 c))

private theorem reserveReturnPayTen {P : ℕ → Prop} {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (hpos : 0 < c) (h32 : c % 32 = 10) (h81 : c % 81 = 10) (hsmall : c < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P c ↔ P (9 * c - 1) := by
  have htern (r : ℕ) (hr : r % 81 ≠ 10) : c % 4782969 ≠ r := by
    intro h
    apply hr
    rw [← h81, ← Nat.mod_mod_of_dvd c (by decide : 81 ∣ 4782969), h]
  have hlight := reserveReturnLight hW (Or.inl h32) (htern 1 (by decide)) (htern 4782952 (by decide))
  have hc9 : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81), h81]
  exact hbelow c hpos hc9 (hlight.symm ▸ hsmall.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))

private theorem reserveReturnDyadic {R h t : ℕ} (hh : 8 ≤ h)
    (hR : R = 2 ^ h * t) (hr : R % 729 = 1) : ∃ j : ℕ, R = 256 * (7 + 9 * j) := by
  let x := 2 ^ (h - 8) * t
  have hx : R = 256 * x := by
    rw [hR, show h = 8 + (h - 8) by omega, pow_add]
    simp [x, mul_assoc]
  have hx9 : x % 9 = 7 := by
    have h9 : R % 9 = 1 := by rw [← Nat.mod_mod_of_dvd R (by decide : 9 ∣ 729), hr]
    have hxmod := Nat.mod_add_div x 9
    rw [hx] at h9
    omega
  exact ⟨x / 9, by have := Nat.mod_add_div x 9; omega⟩

/-- The even-precision reserve comparison has lower arm `2R` and upper
arm `27R/8-1`. The affine price is measured against the actual outer base. -/
theorem triplingD4Reserve_evenBridge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b R h t : ℕ} (hh : 8 ≤ h) (ht : 0 < t) (hR : R = 2 ^ h * t) (hr : R % 729 = 1)
    (hprice : 128 * R < 9 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P t ↔ P (3 ^ h * t - 1) := by
  obtain ⟨j, hj⟩ := reserveReturnDyadic hh hR hr
  let c := 25482 + 32768 * j
  have hc : 9 * c + 38 = 128 * R := by dsimp [c]; omega
  have hc32 : c % 32 = 10 := by dsimp [c]; omega
  have hc81 : c % 81 = 10 := by have := Nat.mod_add_div R 729; omega
  have hpaid := reserveReturnPayTen hW (c := c) (by dsimp [c]; omega) hc32 hc81 (by omega) hbelow
  have hcl : shortcutStep^[6] c = 2 * R := by
    rw [show c = 25482 + 2 ^ 6 * (512 * j) by dsimp [c]; norm_num; ring, shortcutIterate_add_pow,
      show shortcutStep^[6] 25482 = 3584 by decide, show shortcutSlope 6 25482 = 9 by decide]
    omega
  have hcr : shortcutStep^[10] (9 * c - 1) = 864 * (7 + 9 * j) - 1 := by
    rw [show 9 * c - 1 = 229337 + 2 ^ 10 * (288 * j) by dsimp [c]; omega,
      shortcutIterate_add_pow, show shortcutStep^[10] 229337 = 6047 by decide,
      show shortcutSlope 10 229337 = 27 by decide]
    omega
  have hleft : P c ↔ P t := by
    have hs : 2 * R = 2 ^ (h + 1) * t := by rw [hR, pow_succ]; ring
    rw [hs] at hcl
    exact (reserveReturnLabel hp hcl).trans (reserveReturnLabel hp (shortcutFork_halvings _ _))
  have hjpow : 7 + 9 * j = 2 ^ (h - 8) * t := by
    have hfac : R = 256 * (2 ^ (h - 8) * t) := by
      rw [hR]
      nth_rw 1 [show h = 8 + (h - 8) by omega]
      rw [pow_add]
      norm_num
      ring
    omega
  have hcr' : shortcutStep^[10] (9 * c - 1) = 2 ^ (h - 3) * (3 ^ 3 * t) - 1 := by
    rw [hcr, hjpow, show h - 3 = 5 + (h - 8) by omega, pow_add]
    congr 1
    norm_num
    ring
  have hright : P (9 * c - 1) ↔ P (3 ^ h * t - 1) := by
    apply (reserveReturnLabel hp hcr').trans
    have hs := adaptive_odd_shift (h - 3) (3 ^ 3 * t) (by positivity)
    rw [show 3 ^ (h - 3) * (3 ^ 3 * t) = 3 ^ h * t by
      rw [← mul_assoc, ← pow_add, show h - 3 + 3 = h by omega]] at hs
    exact reserveReturnLabel hp hs
  exact hleft.symm.trans (hpaid.trans hright)

/-- The odd-precision reserve comparison starts at the negative-one
phase `h+1` and meets the target's upper arm at the negative-five lift. -/
theorem triplingD4Reserve_oddBridge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b R h t : ℕ} (hh : 8 ≤ h) (ht : 0 < t) (hR : R = 2 ^ h * t) (hr : R % 729 = 1)
    (hprice : 256 * R < 9 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ (h + 1) * t - 1) ↔ P (9 * R - 7) := by
  obtain ⟨j, hj⟩ := reserveReturnDyadic hh hR hr
  let c := 50954 + 65536 * j
  have hc : 9 * c + 166 = 256 * R := by dsimp [c]; omega
  have hc32 : c % 32 = 10 := by dsimp [c]; omega
  have hc81 : c % 81 = 10 := by have := Nat.mod_add_div R 729; omega
  have hpaid := reserveReturnPayTen hW (c := c) (by dsimp [c]; omega) hc32 hc81 (by omega) hbelow
  have hcl : shortcutStep^[7] c = 2 * R - 1 := by
    rw [show c = 50954 + 2 ^ 7 * (512 * j) by dsimp [c]; norm_num; ring, shortcutIterate_add_pow,
      show shortcutStep^[7] 50954 = 3583 by decide, show shortcutSlope 7 50954 = 9 by decide]
    omega
  have hcr : shortcutStep^[16] (9 * c - 1) = 15304 + 19683 * j := by
    rw [show 9 * c - 1 = 458585 + 2 ^ 16 * (9 * j) by dsimp [c]; omega,
      shortcutIterate_add_pow, show shortcutStep^[16] 458585 = 15304 by decide,
      show shortcutSlope 16 458585 = 2187 by decide]
    ring
  have huv : shortcutStep^[8] (9 * R - 7) = 15304 + 19683 * j := by
    rw [show 9 * R - 7 = 16121 + 2 ^ 8 * (81 * j) by omega, shortcutIterate_add_pow,
      show shortcutStep^[8] 16121 = 15304 by decide, show shortcutSlope 8 16121 = 243 by decide]
    ring
  have hleft : P c ↔ P (3 ^ (h + 1) * t - 1) := by
    have hs : 2 * R = 2 ^ (h + 1) * t := by rw [hR, pow_succ]; ring
    rw [hs] at hcl
    exact (reserveReturnLabel hp hcl).trans (reserveReturnLabel hp (adaptive_odd_shift _ _ ht))
  exact hleft.symm.trans (hpaid.trans ((reserveReturnLabel hp hcr).trans (reserveReturnLabel hp huv).symm))

private theorem reserveReturnTernaryFactor {R k : ℕ} (hR : 0 < R)
    (he : 1 + 4782969 * k = 3 * R - 2) : R = 1 + 1594323 * k := by
  omega

/-- The first odd-precision parity uses the free phase at `4R-3`.
Its two-step lower return `3R-2` is the only paid comparison. -/
theorem triplingD4Reserve_oddFreeSwap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b R h t : ℕ} (hh : 8 ≤ h) (ht : 0 < t) (hR : R = 2 ^ h * t)
    (hmod : R % 9 = 1) (htern : R % 1594323 ≠ 1) (hphase : (3 ^ h * t) % 4 = 3)
    (hprice : 3 * R ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ (h + 1) * t - 1) ↔ P (9 * R - 7) := by
  let x := 2 ^ (h - 8) * t
  have hx : R = 256 * x := by
    rw [hR, show h = 8 + (h - 8) by omega, pow_add]
    simp [x, mul_assoc]
  have hxpos : 0 < x := by dsimp [x]; positivity
  let c := 4 * R - 3
  let a := 3 * R - 2
  let u := 384 * x - 1
  have ha : a = 2 * u := by dsimp [a, u]; omega
  have hu : Odd u := by apply Nat.odd_iff.mpr; dsimp [u]; omega
  have h3u : (3 ^ 1 * u) % 4 = 1 := by dsimp [u]; omega
  have ha32 : a % 32 = 30 := by dsimp [a]; omega
  have ha9 : a % 9 = 1 := by dsimp [a]; omega
  have ha1 : a % 4782969 ≠ 1 := by
    intro he
    apply htern
    have hsum := Nat.mod_add_div a 4782969
    rw [he] at hsum
    have h' := reserveReturnTernaryFactor (R := R) (by omega) hsum
    rw [h']
    exact Nat.add_mul_mod_self_left _ _ _
  have ha17 : a % 4782969 ≠ 4782952 := by
    intro he
    have hsum := Nat.mod_add_div R 9
    rw [hmod] at hsum
    have ha27 : a % 27 = 1 := by
      rw [show a = 1 + 27 * (R / 9) by dsimp [a]; omega]
      exact Nat.add_mul_mod_self_left _ _ _
    rw [← Nat.mod_mod_of_dvd a (by decide : 27 ∣ 4782969), he] at ha27
    contradiction
  have hWb := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have haprice : W a < W b := by
    rw [reserveReturnLight hW (Or.inr ha32) ha1 ha17]
    exact (show a < b by dsimp [a]; omega).trans_le hWb
  have hpaid := hbelow a (by dsimp [a]; omega) ha9 haprice
  rw [ha] at hpaid
  have hcshape : 3 * c + 1 = 4 * (2 ^ 1 * u) := by dsimp [c, u]; omega
  have hcompare := triplingAgreement_of_freePhase hp hcshape hu h3u hpaid
  have hlow : shortcutStep^[2] c = a := by
    rw [show c = 1 + 2 ^ 2 * (R - 1) by dsimp [c]; omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
    dsimp [a]
    omega
  have hhi : 9 * c - 1 = 2 ^ 2 * (9 * R - 7) := by dsimp [c]; omega
  have hlower : P a ↔ P (3 ^ h * t - 1) := by
    have hu' : u = 2 ^ (h - 1) * (3 * t) - 1 := by
      have hpow : (2 : ℕ) ^ h = 2 * 2 ^ (h - 1) :=
        (congrArg (fun i : ℕ => (2 : ℕ) ^ i) (by omega : h = 1 + (h - 1))).trans (pow_add _ _ _)
      have hr : R = 2 * (2 ^ (h - 1) * t) := by rw [hR, hpow]; ring
      rw [show 2 ^ (h - 1) * (3 * t) = 3 * (2 ^ (h - 1) * t) by ring]
      dsimp [u]
      omega
    have hs := adaptive_odd_shift (h - 1) (3 * t) (by positivity)
    rw [← hu', show 3 ^ (h - 1) * (3 * t) = 3 ^ h * t by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h)]] at hs
    rw [ha]
    exact (reserveReturnLabel hp (shortcutFork_halvings 1 u)).trans (reserveReturnLabel hp hs)
  have hfree := adaptive_free_phase hp hphase
  rw [show 3 * (3 ^ h * t) = 3 ^ (h + 1) * t by rw [pow_succ]; ring] at hfree
  rw [hhi] at hcompare
  exact hfree.symm.trans (hlower.symm.trans ((reserveReturnLabel hp hlow).symm.trans
    (hcompare.trans (reserveReturnLabel hp (shortcutFork_halvings 2 _)))))

private theorem reserveReturnMixedLabels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {d s w : ℕ} (hd : d = 1 ∨ d = 2) (hs : 8 ≤ s) (hw : Odd w) :
    let b := 2 ^ d * (1 + 2 ^ s * w)
    let k := (s - 4) / 2
    (P b ↔ P (triplingMixedPhaseLabel w (k + 1) (s % 2))) ∧
      (P (9 * b - 1) ↔ P (triplingMixedPhaseLabel w (k + 2) (s % 2))) := by
  let k := (s - 4) / 2
  let u := 1 + 2 ^ s * w
  let v := 5 + 81 * (2 ^ (s - 4) * w)
  have hs4 : (2 : ℕ) ^ s = 2 ^ 4 * 2 ^ (s - 4) :=
    (congrArg (fun i : ℕ => (2 : ℕ) ^ i) (by omega : s = 4 + (s - 4))).trans (pow_add _ _ _)
  have hsv : (2 : ℕ) ^ (s - 4) = 2 ^ 4 * 2 ^ (s - 8) :=
    (congrArg (fun i : ℕ => (2 : ℕ) ^ i) (by omega : s - 4 = 4 + (s - 8))).trans (pow_add _ _ _)
  have hphase : 4 = d + 2 ∨ 4 = d + 3 := hd.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  have huv : 3 ^ 4 * u = 1 + 2 ^ 4 * v := by dsimp [u, v]; rw [hs4]; ring
  have hv1 : shortcutStep^[4] v = 1 + 2 ^ (s - 8) * (3 ^ 5 * w) := by
    rw [show v = 5 + 2 ^ 4 * (81 * (2 ^ (s - 8) * w)) by dsimp [v]; rw [hsv]; ring,
      shortcutIterate_add_pow, show shortcutStep^[4] 5 = 1 by decide, show shortcutSlope 4 5 = 3 by decide]
    ring
  have hlo := triplingRationalBridgePhase hp (n := s) (E := 0) (i := k + 1) hw (by dsimp [k]; omega)
  have hup := triplingRationalBridgePhase hp (n := s - 8) (E := 5) (i := k + 2) hw
    (by dsimp [k]; omega)
  rw [show (s - 8) % 2 = s % 2 by omega] at hup
  exact ⟨(reserveReturnLabel hp (shortcutFork_halvings d u)).trans (by simpa [u] using hlo),
    (triplingUpperHalving_upperLabel hp (show 0 < u by dsimp [u]; positivity) (by decide) hphase huv).trans
      ((reserveReturnLabel hp hv1).trans hup)⟩

private theorem reserveReturnOddParent {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x : ℕ} (hx : Odd x) : P x ↔ P (3 * x + 1) := by
  have ht := Nat.odd_iff.mp hx
  have he : Even (3 * x + 1) := Nat.even_iff.mpr (by omega)
  have hmeet : shortcutStep x = shortcutStep (3 * x + 1) := by
    simp [shortcutStep, Nat.not_even_iff_odd.mpr hx, he]
  rw [hp (3 * x + 1), ← hmeet]
  exact hp x

/-- The long-reserve portion of the phase-four resonant family with an exact
affine comparison price, or an available ordinary adjacent swap. -/
def TriplingD4ReserveEndpointCovered (b : ℕ) : Prop :=
  ∃ d s w R h t : ℕ, (d = 1 ∨ d = 2) ∧ 8 ≤ s ∧ Odd w ∧
    b = 2 ^ d * (1 + 2 ^ s * w) ∧ R = 1 + 9 * (3 ^ ((s - 4) / 2) * w) ∧
    R = 2 ^ h * t ∧ 38 ≤ h ∧ Odd t ∧
    ((s % 2 = 0 ∧ R % 729 = 1 ∧ 128 * R < 9 * b) ∨
      (s % 2 = 1 ∧ ((R % 729 = 1 ∧ 256 * R < 9 * b) ∨
        (R % 1594323 ≠ 1 ∧ (3 ^ h * t) % 4 = 3 ∧ 3 * R ≤ b))))

/-- Protected affine comparisons or a free swap settle the stated portion
of the phase-four long-reserve overlap under any compatible rank. -/
theorem triplingAgreement_of_d4ReserveEndpointCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingD4ReserveEndpointCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, s, w, R, h, t, hd, hs, hw, rfl, hq, hR, hh, ht, hcov⟩ := hc
  let q := 3 ^ ((s - 4) / 2) * w
  change R = 1 + 9 * q at hq
  obtain ⟨hlo, hhi⟩ := reserveReturnMixedLabels hp hd hs hw
  rcases hcov with ⟨hs2, hr, hprice⟩ | ⟨hs2, hodd⟩
  · rw [hs2, triplingMixedPhaseLabel, ite_eq_left rfl, pow_succ] at hlo
    rw [hs2, triplingMixedPhaseLabel, ite_eq_left rfl, pow_add] at hhi
    change P (2 ^ d * (1 + 2 ^ s * w)) ↔ P (3 ^ ((s - 4) / 2) * 3 * w) at hlo
    change P (9 * (2 ^ d * (1 + 2 ^ s * w)) - 1) ↔ P (3 ^ ((s - 4) / 2) * 9 * w) at hhi
    have hL : P (2 ^ d * (1 + 2 ^ s * w)) ↔ P t := by
      rw [show 3 ^ ((s - 4) / 2) * 3 * w = 3 * q by dsimp [q]; ring] at hlo
      have hqodd : Odd (3 * q) := (by decide : Odd (3 : ℕ)).mul (((by decide : Odd (3 : ℕ)).pow).mul hw)
      have ha := reserveReturnOddParent hp hqodd
      rw [show 3 * (3 * q) + 1 = R by omega] at ha
      rw [hR] at ha
      exact hlo.trans (ha.trans (reserveReturnLabel hp (shortcutFork_halvings h t)))
    have hU : P (9 * (2 ^ d * (1 + 2 ^ s * w)) - 1) ↔ P (3 ^ h * t - 1) := by
      rw [show 3 ^ ((s - 4) / 2) * 9 * w = 9 * q by dsimp [q]; ring,
        show 9 * q = R - 1 by omega] at hhi
      rw [hR] at hhi
      exact hhi.trans (reserveReturnLabel hp (adaptive_odd_shift h t ht.pos))
    exact hL.trans ((triplingD4Reserve_evenBridge hp hW (by omega) ht.pos hR hr hprice hbelow).trans hU.symm)
  · rw [hs2, triplingMixedPhaseLabel, ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at hlo hhi
    have hslo : 2 + 3 ^ ((s - 4) / 2 + 1 + 2) * w = 3 * R - 1 := by
      rw [show (s - 4) / 2 + 1 + 2 = (s - 4) / 2 + 3 by omega, pow_add]
      change 2 + 3 ^ ((s - 4) / 2) * 27 * w = 3 * R - 1
      rw [show 3 ^ ((s - 4) / 2) * 27 * w = 27 * q by dsimp [q]; ring]
      omega
    have hshi : 2 + 3 ^ ((s - 4) / 2 + 2 + 2) * w = 9 * R - 7 := by
      rw [show (s - 4) / 2 + 2 + 2 = (s - 4) / 2 + 4 by omega, pow_add]
      change 2 + 3 ^ ((s - 4) / 2) * 81 * w = 9 * R - 7
      rw [show 3 ^ ((s - 4) / 2) * 81 * w = 81 * q by dsimp [q]; ring]
      omega
    rw [hslo] at hlo
    rw [hshi] at hhi
    have hL : P (2 ^ d * (1 + 2 ^ s * w)) ↔ P (3 ^ (h + 1) * t - 1) := by
      have he : 3 * R = 2 ^ h * (3 * t) := by rw [hR]; ring
      rw [he] at hlo
      have ha := adaptive_odd_shift h (3 * t) (Nat.mul_pos (by decide) ht.pos)
      rw [show 3 ^ h * (3 * t) = 3 ^ (h + 1) * t by rw [pow_succ]; ring] at ha
      exact hlo.trans (reserveReturnLabel hp ha)
    have hcmp : P (3 ^ (h + 1) * t - 1) ↔ P (9 * R - 7) := by
      rcases hodd with ⟨hr, hprice⟩ | ⟨hr, hphase, hprice⟩
      · exact triplingD4Reserve_oddBridge hp hW (by omega) ht.pos hR hr hprice hbelow
      · exact triplingD4Reserve_oddFreeSwap hp hW (by omega) ht.pos hR (by omega) hr hphase hprice hbelow
    exact hL.trans (hcmp.trans hhi.symm)

#print axioms triplingD4Reserve_evenBridge
#print axioms triplingD4Reserve_oddBridge
#print axioms triplingD4Reserve_oddFreeSwap
#print axioms triplingAgreement_of_d4ReserveEndpointCovered

end CollatzConjecture
