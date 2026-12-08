import Collatz.Ledger.TriplingG2G4OddRun
import Collatz.Ledger.TriplingResonantDepthZero

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 3500000

private theorem reserveEvenLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem reserveEvenLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {a : ℕ} (h32 : a % 32 = 8 ∨ a % 32 = 12 ∨ a % 32 = 30) (h27 : a % 27 = 19) :
    W a = a := by
  have hav {m r : ℕ} (hm : 32 ∣ m) (h8 : r % 32 ≠ 8) (h12 : r % 32 ≠ 12) (h30 : r % 32 ≠ 30) :
      a % m ≠ r := by
    intro he
    rw [← Nat.mod_mod_of_dvd a hm, he] at h32
    rcases h32 with ha | ha | ha
    · exact h8 ha
    · exact h12 ha
    · exact h30 ha
  have htern (r : ℕ) (hr : r % 27 ≠ 19) : a % 4782969 ≠ r := by
    intro he
    rw [← Nat.mod_mod_of_dvd a (by decide : 27 ∣ 4782969), he] at h27
    exact hr h27
  have h4 : a % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd a (by decide : 4 ∣ 32)]
    rcases h32 with he | he | he <;> rw [he] <;> decide
  have h16 : a % 16 ≠ 1 := by
    intro he
    apply h4
    rw [← Nat.mod_mod_of_dvd a (by decide : 4 ∣ 16), he]
  have hl : extendedTriplingWeight a = a := by
    simp only [extendedTriplingWeight, h16, htern 1 (by decide), htern 4782952 (by decide),
      hav (m := 8192) (r := 2031) (by decide) (by decide) (by decide) (by decide),
      hav (m := 1099511627776) (r := 1099511627759) (by decide) (by decide) (by decide) (by decide),
      hav (m := 1099511627776) (r := 1099511627768) (by decide) (by decide) (by decide) (by decide),
      hav (m := 1099511627776) (r := 1099511627775) (by decide) (by decide) (by decide) (by decide),
      hav (m := 1099511627776) (r := 0) (by decide) (by decide) (by decide) (by decide), ite_false, one_mul]
  exact le_antisymm (hW.2.2 a hl (Or.inl h4)
    (hav (m := 262144) (r := 194543) (by decide) (by decide) (by decide) (by decide)))
    ((extendedTriplingWeight_ge a).trans (hW.1 a))

private theorem reserveEvenPay {P : ℕ → Prop} {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b a : ℕ} (ha : 0 < a) (hsmall : a < b) (h32 : a % 32 = 8 ∨ a % 32 = 12 ∨ a % 32 = 30)
    (h27 : a % 27 = 19) (hbelow : TriplingAgreementBelowWith W P b) : P a ↔ P (9 * a - 1) := by
  have h9 : a % 9 = 1 := by rw [← Nat.mod_mod_of_dvd a (by decide : 9 ∣ 27), h27]
  have hprice : W a < W b := by
    rw [reserveEvenLight hW h32 h27]
    exact hsmall.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))
  exact hbelow a ha h9 hprice

private theorem reserveEvenShift {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h t x n e : ℕ} (hh : 17 ≤ h) (ht : 0 < t) (hn : n ≤ 17)
    (hx : x = 2 ^ (h - 17) * t) :
    P (2 ^ (17 - n) * (3 ^ e * x) - 1) ↔ P (3 ^ (h - n + e) * t - 1) := by
  have hs : 2 ^ (17 - n) * (3 ^ e * x) = 2 ^ (h - n) * (3 ^ e * t) := by
    rw [hx, show 2 ^ (17 - n) * (3 ^ e * (2 ^ (h - 17) * t)) =
      (2 ^ (17 - n) * 2 ^ (h - 17)) * (3 ^ e * t) by ring, ← pow_add,
      show 17 - n + (h - 17) = h - n by omega]
  rw [hs]
  have ht3 : 0 < 3 ^ e * t := by positivity
  have hstep := adaptive_odd_shift (h - n) (3 ^ e * t) ht3
  rw [show 3 ^ (h - n) * (3 ^ e * t) = 3 ^ (h - n + e) * t by rw [← mul_assoc, ← pow_add]] at hstep
  exact reserveEvenLabel hp hstep

private theorem reserveEvenFreeBack {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h t j : ℕ} (hh : 3 ≤ h) (hj : j = 1 ∨ j = 3) (hsigma : (3 ^ h * t) % 4 = 1) :
    P (3 ^ (h - j) * t - 1) ↔ P (3 ^ (h - j + 1) * t - 1) := by
  have hjh : j ≤ h := by omega
  have hfac : 3 ^ h * t = 3 ^ j * (3 ^ (h - j) * t) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hjh]
  have hm : (3 ^ (h - j) * t) % 4 = 3 := by
    rw [hfac] at hsigma
    rcases hj with rfl | rfl <;> norm_num at hsigma <;> omega
  have he := adaptive_free_phase hp hm
  rw [show 3 * (3 ^ (h - j) * t) = 3 ^ (h - j + 1) * t by rw [pow_succ]; ring] at he
  exact he

private theorem reserveEvenZeroAnchor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b R h t : ℕ} (hh : 38 ≤ h) (ht : 0 < t) (hR : R = 2 ^ h * t) (h9 : R % 9 = 1)
    (hnum : 16 * R < 3 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P t ↔ P (3 ^ (h - 8) * t - 1) := by
  let c := 2 ^ (h - 24) * t
  have hc : R = 2 ^ 24 * c := by
    change R = 2 ^ 24 * (2 ^ (h - 24) * t)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : 24 ≤ h)]
    exact hR
  have hcpositive : 0 < c := by dsimp [c]; positivity
  have hc9 : c % 9 = 1 := by rw [hc, Nat.mul_mod, show 2 ^ 24 % 9 = 1 by decide, one_mul, Nat.mod_mod] at h9; exact h9
  have hccost : W c < W b :=
    (hW.2.1 c).trans_lt ((show 1048576 * c < b by
      change R = 16777216 * c at hc
      omega).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hpaid := hbelow c hcpositive hc9 hccost
  have hUL : P (9 * c - 1) ↔ P (3 ^ (h - 22) * t - 1) := by
    have he : 9 * c = 2 ^ (h - 24) * (3 ^ 2 * t) := by dsimp [c]; ring
    have hs := adaptive_odd_shift (h - 24) (3 ^ 2 * t) (by positivity)
    rw [← he, show 3 ^ (h - 24) * (3 ^ 2 * t) = 3 ^ (h - 22) * t by
      rw [← mul_assoc, ← pow_add, show h - 24 + 2 = h - 22 by omega]] at hs
    exact reserveEvenLabel hp hs
  let z := 2 ^ (h - 9) * t
  have hz : R = 512 * z := by
    dsimp [z]
    rw [show (512 : ℕ) = 2 ^ 9 by decide, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : 9 ≤ h)]
    exact hR
  have hcost : 1458 * 2 ^ (h - 8 - 1) * t < b := by
    rw [show h - 8 - 1 = h - 9 by omega, mul_assoc]
    change 1458 * z < b
    omega
  have hwin := triplingNegativePhase_lightWindow hp hW (b := b) (i := h - 22) (j := h - 8)
    (by omega) ht (Or.inr ⟨by omega, hcost⟩) hbelow
  have hL : P c ↔ P t := reserveEvenLabel hp (shortcutFork_halvings (h - 24) t)
  exact hL.symm.trans (hpaid.trans (hUL.trans hwin))

/-- Three protected inverse probes, two free adjacent mergers and a light
phase window settle the even-precision endpoint with phase `1 mod 4`. -/
theorem triplingD4Reserve_evenSwap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b R h t : ℕ} (hh : 38 ≤ h) (ht : 0 < t) (hR : R = 2 ^ h * t)
    (hmod : R % 81 = 1) (hsigma : (3 ^ h * t) % 4 = 1) (hnum : 16 * R < 3 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P t ↔ P (3 ^ h * t - 1) := by
  let x := 2 ^ (h - 17) * t
  have hRx : R = 131072 * x := by
    rw [hR, show h = 17 + (h - 17) by omega, pow_add]
    norm_num [x, mul_assoc]
  have hx81 : x % 81 = 29 := by
    have hr : R % 81 = (14 * x) % 81 := by
      rw [hRx, Nat.mul_mod, show 131072 % 81 = 14 by decide]
      exact (Nat.mul_mod 14 x 81).symm
    have he : (14 * x) % 81 = 1 := hr.symm.trans hmod
    have hcong : (29 * (14 * x)) % 81 = 29 := by rw [Nat.mul_mod, he]
    rwa [show 29 * (14 * x) = x + 81 * (5 * x) by ring, Nat.add_mul_mod_self_left] at hcong
  let j := x / 81
  have hj : x = 29 + 81 * j := by dsimp [j]; have := Nat.mod_add_div x 81; omega
  let c := 20272456 + 56623104 * j
  let a := 2850814 + 7962624 * j
  let e := 5068108 + 14155776 * j
  have hcshape : 3 * c + 40 = 16 * R := by dsimp [c]; omega
  have hashape : 4 * a + 8 = 3 * R := by dsimp [a]; omega
  have heshape : 3 * e + 28 = 4 * R := by dsimp [e]; omega
  have hc := reserveEvenPay hW (a := c) (by dsimp [c]; omega) (by omega)
    (Or.inl (by dsimp [c]; omega)) (by dsimp [c]; omega) hbelow
  have ha := reserveEvenPay hW (a := a) (by dsimp [a]; omega) (by omega)
    (Or.inr (Or.inr (by dsimp [a]; omega))) (by dsimp [a]; omega) hbelow
  have he := reserveEvenPay hW (a := e) (by dsimp [e]; omega) (by omega)
    (Or.inr (Or.inl (by dsimp [e]; omega))) (by dsimp [e]; omega) hbelow
  have hcL : shortcutStep^[5] c = 65536 * x - 1 := by
    rw [show c = 20272456 + 2 ^ 5 * (1769472 * j) by dsimp [c]; omega, shortcutIterate_add_pow,
      show shortcutStep^[5] 20272456 = 1900543 by decide, show shortcutSlope 5 20272456 = 3 by decide]
    omega
  have haL : shortcutStep^[1] a = 49152 * x - 1 := by
    rw [show a = 2850814 + 2 ^ 1 * (3981312 * j) by dsimp [a]; omega, shortcutIterate_add_pow,
      show shortcutStep^[1] 2850814 = 1425407 by decide, show shortcutSlope 1 2850814 = 1 by decide]
    omega
  have hcU : shortcutStep^[14] (9 * c - 1) = 8118139 + 22674816 * j := by
    rw [show 9 * c - 1 = 182452103 + 2 ^ 14 * (31104 * j) by dsimp [c]; omega,
      shortcutIterate_add_pow, show shortcutStep^[14] 182452103 = 8118139 by decide,
      show shortcutSlope 14 182452103 = 729 by decide]
    ring
  have haU : shortcutStep^[8] (9 * a - 1) = 8118139 + 22674816 * j := by
    rw [show 9 * a - 1 = 25657325 + 2 ^ 8 * (279936 * j) by dsimp [a]; omega,
      shortcutIterate_add_pow, show shortcutStep^[8] 25657325 = 8118139 by decide,
      show shortcutSlope 8 25657325 = 81 by decide]
    ring
  have heL : shortcutStep^[6] e = 24576 * x - 1 := by
    rw [show e = 5068108 + 2 ^ 6 * (221184 * j) by dsimp [e]; omega, shortcutIterate_add_pow,
      show shortcutStep^[6] 5068108 = 712703 by decide, show shortcutSlope 6 5068108 = 9 by decide]
    omega
  have heU : shortcutStep^[19] (9 * e - 1) = 19683 * x - 1 := by
    rw [show 9 * e - 1 = 45612971 + 2 ^ 19 * (243 * j) by dsimp [e]; omega, shortcutIterate_add_pow,
      show shortcutStep^[19] 45612971 = 570806 by decide, show shortcutSlope 19 45612971 = 6561 by decide]
    omega
  have hl1 : P c ↔ P (3 ^ (h - 1) * t - 1) := by
    exact (reserveEvenLabel hp hcL).trans (by
      simpa using reserveEvenShift hp (n := 1) (e := 0) (by omega) ht (by decide) (x := x) rfl)
  have hl2 : P a ↔ P (3 ^ (h - 2) * t - 1) := by
    exact (reserveEvenLabel hp haL).trans (by
      have hs := reserveEvenShift hp (n := 3) (e := 1) (by omega) ht (by decide) (x := x) rfl
      rw [show h - 3 + 1 = h - 2 by omega] at hs
      simpa only [show (2 : ℕ) ^ (17 - 3) = 16384 by decide, pow_one, ← mul_assoc,
        show 16384 * 3 = 49152 by decide] using hs)
  have hl3 : P e ↔ P (3 ^ (h - 3) * t - 1) := by
    exact (reserveEvenLabel hp heL).trans (by
      have hs := reserveEvenShift hp (n := 4) (e := 1) (by omega) ht (by decide) (x := x) rfl
      rw [show h - 4 + 1 = h - 3 by omega] at hs
      simpa only [show (2 : ℕ) ^ (17 - 4) = 8192 by decide, pow_one, ← mul_assoc,
        show 8192 * 3 = 24576 by decide] using hs)
  have hu3 : P (9 * e - 1) ↔ P (3 ^ (h - 8) * t - 1) := by
    exact (reserveEvenLabel hp heU).trans (by
      have hs := reserveEvenShift hp (n := 17) (e := 9) (by omega) ht (by decide) (x := x) rfl
      rw [show h - 17 + 9 = h - 8 by omega] at hs
      simpa using hs)
  have hf1 := reserveEvenFreeBack hp (j := 1) (by omega) (Or.inl rfl) hsigma
  have hf2 := reserveEvenFreeBack hp (j := 3) (by omega) (Or.inr rfl) hsigma
  rw [show h - 1 + 1 = h by omega] at hf1
  rw [show h - 3 + 1 = h - 2 by omega] at hf2
  have h9 : R % 9 = 1 := by rw [← Nat.mod_mod_of_dvd R (by decide : 9 ∣ 81), hmod]
  have hzero := reserveEvenZeroAnchor hp hW hh ht hR h9 hnum hbelow
  have hM := (reserveEvenLabel hp hcU).trans (reserveEvenLabel hp haU).symm
  exact hzero.trans (hu3.symm.trans (he.symm.trans (hl3.trans (hf2.trans
    (hl2.symm.trans (ha.trans (hM.symm.trans (hc.symm.trans (hl1.trans hf1)))))))))

/-- Even phase four has a zero label on the lower arm and a negative-one
label on the upper arm throughout the normalized long reserve. -/
theorem triplingD4Reserve_evenEndpoint {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d k w R h t : ℕ} (hd : d = 1 ∨ d = 2) (hk : 2 ≤ k) (hw : Odd w)
    (hshape : R = 1 + 9 * (3 ^ k * w)) (hR : R = 2 ^ h * t) (ht : 0 < t) :
    let b := 2 ^ d * (1 + 2 ^ (2 * k + 4) * w)
    (P b ↔ P (9 * b - 1)) ↔ (P t ↔ P (3 ^ h * t - 1)) := by
  let u := 1 + 2 ^ (2 * k + 4) * w
  let v := 5 + 81 * (2 ^ (2 * k) * w)
  let q := 3 ^ k * w
  change R = 1 + 9 * q at hshape
  have huv : 3 ^ 4 * u = 1 + 2 ^ 4 * v := by dsimp [u, v]; rw [pow_add]; ring
  have hphase : 4 = d + 2 ∨ 4 = d + 3 := hd.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
  have hl := triplingRationalBridgePhase hp (n := 2 * k + 4) (E := 0) (i := k + 1) hw (by omega)
  have hr := triplingRationalBridgePhase hp (n := 2 * (k - 2)) (E := 5) (i := k + 2) hw (by omega)
  have hl' : P u ↔ P (3 * q) := by
    rw [show (2 * k + 4) % 2 = 0 by omega, triplingMixedPhaseLabel, ite_eq_left rfl] at hl
    simpa [u, q, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hl
  have hr' : P (1 + 2 ^ (2 * (k - 2)) * (3 ^ 5 * w)) ↔ P (R - 1) := by
    rw [show (2 * (k - 2)) % 2 = 0 by omega, triplingMixedPhaseLabel, ite_eq_left rfl, pow_add] at hr
    change P (1 + 2 ^ (2 * (k - 2)) * (3 ^ 5 * w)) ↔ P (3 ^ k * 9 * w) at hr
    rw [show 3 ^ k * 9 * w = 9 * q by dsimp [q]; ring,
      show 9 * q = R - 1 by omega] at hr
    exact hr
  have hv : shortcutStep^[4] v = 1 + 2 ^ (2 * (k - 2)) * (3 ^ 5 * w) := by
    have hpow : (2 : ℕ) ^ (2 * k) = 2 ^ 4 * 2 ^ (2 * (k - 2)) :=
      (congrArg (fun i : ℕ => (2 : ℕ) ^ i) (by omega : 2 * k = 4 + 2 * (k - 2))).trans (pow_add _ _ _)
    rw [show v = 5 + 2 ^ 4 * (81 * (2 ^ (2 * (k - 2)) * w)) by dsimp [v]; rw [hpow]; ring,
      shortcutIterate_add_pow, show shortcutStep^[4] 5 = 1 by decide, show shortcutSlope 4 5 = 3 by decide]
    ring
  have hq : Odd (3 * q) := (by decide : Odd (3 : ℕ)).mul (((by decide : Odd (3 : ℕ)).pow).mul hw)
  have hq2 := Nat.odd_iff.mp hq
  have hR' : R = 3 * (3 * q) + 1 := by omega
  have hm : shortcutStep (3 * q) = shortcutStep R := by
    rw [hR']
    have he : Even (3 * (3 * q) + 1) := Nat.even_iff.mpr (by omega)
    simp [shortcutStep, Nat.not_even_iff_odd.mpr hq, he]
  have hParent : P (3 * q) ↔ P R := by rw [hp R, ← hm]; exact hp _
  have hL : P (2 ^ d * u) ↔ P t :=
    (reserveEvenLabel hp (shortcutFork_halvings d u)).trans
      (hl'.trans (hParent.trans (reserveEvenLabel hp (hR ▸ shortcutFork_halvings h t))))
  have hU : P (9 * (2 ^ d * u) - 1) ↔ P (3 ^ h * t - 1) := by
    have he : P (R - 1) ↔ P (3 ^ h * t - 1) := by
      rw [hR]
      exact reserveEvenLabel hp (adaptive_odd_shift h t ht)
    exact (triplingUpperHalving_upperLabel hp (show 0 < u by dsimp [u]; positivity) (by decide) hphase huv).trans
      ((reserveEvenLabel hp hv).trans (hr'.trans he))
  exact iff_congr hL hU

/-- Price and parity for the even phase-four reserve swap. -/
def TriplingD4ReserveEvenSwapCovered (b : ℕ) : Prop :=
  ∃ d k w R h t : ℕ, (d = 1 ∨ d = 2) ∧ 2 ≤ k ∧ Odd w ∧
    b = 2 ^ d * (1 + 2 ^ (2 * k + 4) * w) ∧ R = 1 + 9 * (3 ^ k * w) ∧
    R = 2 ^ h * t ∧ 38 ≤ h ∧ Odd t ∧ (3 ^ h * t) % 4 = 1 ∧ 16 * R < 3 * b

theorem triplingAgreement_of_d4ReserveEvenSwapCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingD4ReserveEvenSwapCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, k, w, R, h, t, hd, hk, hw, rfl, hshape, hR, hh, ht, hphase, hnum⟩ := hc
  have hmod : R % 81 = 1 := by
    obtain ⟨j, hj⟩ := (show (9 : ℕ) ∣ 3 ^ k from Nat.pow_dvd_pow 3 hk)
    rw [hshape, hj, show 1 + 9 * (9 * j * w) = 1 + 81 * (j * w) by ring,
      Nat.add_mul_mod_self_left]
  exact (triplingD4Reserve_evenEndpoint hp hd hk hw hshape hR ht.pos).mpr
    (triplingD4Reserve_evenSwap hp hW hh ht.pos hR hmod hphase hnum hbelow)

#print axioms triplingD4Reserve_evenSwap
#print axioms triplingD4Reserve_evenEndpoint
#print axioms triplingAgreement_of_d4ReserveEvenSwapCovered

end CollatzConjecture
