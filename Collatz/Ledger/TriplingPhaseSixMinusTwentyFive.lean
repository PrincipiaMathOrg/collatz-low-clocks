import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingPhaseSixSignedDrop

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1200000

private theorem phaseSixMinus25_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem phaseSixMinus25_affine (l a s x v j : ℕ) (hs : 2 ^ l * s = v)
    (ha : shortcutStep^[l] a = x) :
    shortcutStep^[l] (a + v * j) = x + shortcutSlope l a * s * j := by
  rw [← hs, mul_assoc, shortcutIterate_add_pow, ha, ← mul_assoc]

private theorem phaseSixMinus25_oneCycle {t : ℕ} (ht : 0 < t) :
    shortcutStep^[11] (243 * (2048 * t) - 25) = 243 * (2187 * t) - 25 := by
  let j := t - 1
  have hform : t = 1 + j := by dsimp [j]; omega
  have h := phaseSixMinus25_affine 11 497639 243 531416 497664 j (by decide) (by decide)
  have hsl : shortcutSlope 11 497639 = 2187 := by decide
  rw [hsl, show 497639 + 497664 * j = 243 * (2048 * t) - 25 by rw [hform]; omega,
    show 531416 + 2187 * 243 * j = 243 * (2187 * t) - 25 by rw [hform]; omega] at h
  exact h

/-- Each full passage through the signed minus-25 cycle uses eleven binary
digits and adds seven ternary factors to its positive displacement. -/
theorem triplingPhaseSixMinus25_cycle (r : ℕ) {t : ℕ} (ht : 0 < t) :
    shortcutStep^[11 * r] (243 * (2 ^ (11 * r) * t) - 25) =
      243 * (3 ^ (7 * r) * t) - 25 := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
      rw [show 11 * (r + 1) = 11 * r + 11 by ring, iterate_add_apply]
      have hstart : (2 : ℕ) ^ (11 * r + 11) * t = 2048 * (2 ^ (11 * r) * t) := by
        rw [pow_add]
        norm_num
        ring
      rw [hstart, phaseSixMinus25_oneCycle (by positivity), mul_left_comm 2187,
        ih (show 0 < 2187 * t by positivity),
        show 7 * (r + 1) = 7 * r + 7 by ring, pow_add]
      ring_nf

private theorem phaseSixMinus25_helperWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {z : ℕ} (hz : 0 < z) (h32 : 32 ∣ z) (h40 : ¬ 2 ^ 40 ∣ z) :
    W (81 * z - 8) = 81 * z - 8 := by
  let c := 81 * z - 8
  have hc : c + 8 = 81 * z := by dsimp [c]; omega
  have h32' := Nat.mod_eq_zero_of_dvd h32
  have hc32 : c % 32 = 24 := by omega
  have hc81 : c % 81 = 73 := by omega
  have htwo : c % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 32), hc32]
  have avoid {m p a : ℕ} (hm : p ∣ m) (ha : c % p ≠ a % p) : c % m ≠ a := by
    intro he
    apply ha
    rw [← he, Nat.mod_mod_of_dvd c hm]
  have hdeep : c % 1099511627776 ≠ 1099511627768 := by
    intro he
    have hd := Nat.mod_add_div c 1099511627776
    rw [he] at hd
    have hdvd : (2 : ℕ) ^ 40 ∣ 81 * z := by
      refine ⟨1 + c / 1099511627776, ?_⟩
      norm_num
      omega
    exact h40 ((by decide : Nat.Coprime (2 ^ 40) 81).dvd_of_dvd_mul_left hdvd)
  have hcore : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight,
      avoid (m := 8192) (p := 2) (a := 2031) (by decide) (by simp [htwo]),
      avoid (m := 16) (p := 2) (a := 1) (by decide) (by simp [htwo]),
      avoid (m := 4782969) (p := 81) (a := 1) (by decide) (by simp [hc81]),
      avoid (m := 4782969) (p := 81) (a := 4782952) (by decide) (by simp [hc81]),
      avoid (m := 1099511627776) (p := 2) (a := 1099511627759) (by decide) (by simp [htwo]),
      hdeep,
      avoid (m := 1099511627776) (p := 2) (a := 1099511627775) (by decide) (by simp [htwo]),
      avoid (m := 1099511627776) (p := 32) (a := 0) (by decide) (by simp [hc32]),
      ite_false, one_mul]
  exact le_antisymm
    (hW.2.2 c hcore (Or.inl (avoid (p := 2) (by decide) (by simp [htwo])))
      (avoid (p := 2) (by decide) (by simp [htwo])))
    ((extendedTriplingWeight_ge c).trans (hW.1 c))

private theorem phaseSixMinus25_contacts {z : ℕ} (hz : 0 < z) (h32 : 32 ∣ z) :
    shortcutStep^[5] (9 * (81 * z - 8) - 1) = shortcutStep^[5] (243 * z - 25) ∧
      shortcutStep^[3] (81 * z - 8) = shortcutStep^[4] (2 * z - 1) := by
  obtain ⟨w, rfl⟩ := h32
  have hw : 0 < w := by omega
  let j := w - 1
  have hform : w = 1 + j := by dsimp [j]; omega
  have h₁ := phaseSixMinus25_affine 5 23255 729 19622 23328 j (by decide) (by decide)
  have h₂ := phaseSixMinus25_affine 5 7751 243 19622 7776 j (by decide) (by decide)
  have hsl₁ : shortcutSlope 5 23255 = 27 := by decide
  have hsl₂ : shortcutSlope 5 7751 = 81 := by decide
  rw [hsl₁, show 23255 + 23328 * j = 9 * (81 * (32 * w) - 8) - 1 by rw [hform]; omega] at h₁
  rw [hsl₂, show 7751 + 7776 * j = 243 * (32 * w) - 25 by rw [hform]; omega] at h₂
  constructor
  · rw [h₁, h₂]
  · have h₃ := shortcutFork_halvings 3 (324 * w - 1)
    have h₄ := adaptive_odd_shift 4 (4 * w) (by positivity : 0 < 4 * w)
    rw [show 2 ^ 3 * (324 * w - 1) = 81 * (32 * w) - 8 by omega] at h₃
    rw [show 2 ^ 4 * (4 * w) - 1 = 2 * (32 * w) - 1 by norm_num <;> omega,
      show 3 ^ 4 * (4 * w) - 1 = 324 * w - 1 by norm_num <;> omega] at h₄
    exact h₃.trans h₄.symm

/-- A retimed minus-25 arm closes at an affordable protected minus-eight
comparison. The visitor on its other arm costs strictly less than the helper. -/
theorem triplingAgreement_of_phaseSixMinus25CyclePrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b z t r : ℕ} (ht : 0 < t) (hz : z = 2 ^ (11 * r) * t)
    (h32 : 32 ∣ 3 ^ (7 * r) * t) (h40 : ¬ 2 ^ 40 ∣ 3 ^ (7 * r) * t)
    (hleft : 38 * z < W b) (hprice : 81 * (3 ^ (7 * r) * t) - 8 < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P z ↔ P (243 * z - 25) := by
  let y := 3 ^ (7 * r) * t
  let c := 81 * y - 8
  let n := 2 * y - 1
  have hy : 0 < y := by dsimp [y]; positivity
  have hzPos : 0 < z := by rw [hz]; positivity
  have hcPos : 0 < c := by dsimp [c]; omega
  have hnPos : 0 < n := by dsimp [n]; omega
  have hc9 : c % 9 = 1 := by dsimp [c]; omega
  have hnp : 38 * n < c := by dsimp [n, c]; omega
  have hcW := phaseSixMinus25_helperWeight hW hy h32 h40
  have hpay := hbelow c hcPos hc9 (hcW.trans_lt hprice)
  have hZLabel := TriplingInitialInterval38.initial_interval hp hW hbelow hzPos hleft
  have hNLabel := TriplingInitialInterval38.initial_interval hp hW hbelow hnPos (hnp.trans hprice)
  have hcycle : shortcutStep^[11 * r] (243 * z - 25) = 243 * y - 25 := by
    rw [hz]
    exact triplingPhaseSixMinus25_cycle r ht
  obtain ⟨hupper, hlower⟩ := phaseSixMinus25_contacts hy h32
  have hC : P c ↔ P n :=
    (phaseSixMinus25_label hp hlower).trans
      (phaseSixMinus25_label hp (rfl : shortcutStep^[4] n = _)).symm
  have hU : P (9 * c - 1) ↔ P (243 * y - 25) := by
    exact (phaseSixMinus25_label hp hupper).trans (phaseSixMinus25_label hp (rfl : shortcutStep^[5] (243 * y - 25) = _)).symm
  exact hZLabel.trans (hNLabel.symm.trans (hC.symm.trans (hpay.trans
    (hU.trans (phaseSixMinus25_label hp hcycle).symm))))

private theorem phaseSixMinus25_labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {d u v j : ℕ} (hd : d = 3 ∨ d = 4) (hv : Odd v)
    (hshape : 729 * u = 1 + 8 * v) (hy : 9 * u + 7 = 16 * (10 + 32 * j)) :
    (P (2 ^ d * u) ↔ P (1 + 3 * j)) ∧
      (P (9 * (2 ^ d * u) - 1) ↔ P (243 * (1 + 3 * j) - 25)) := by
  let y := 10 + 32 * j
  let k := u / 16
  have hvo := Nat.odd_iff.mp hv
  have hu : u = 1 + 16 * k := by dsimp [k]; omega
  have hyk : y = 1 + 9 * k := by dsimp [y]; omega
  have hlo : shortcutStep^[4] u = y := by
    rw [hu, hyk, show 16 = (2 : ℕ) ^ 4 by decide, shortcutIterate_add_pow,
      show shortcutStep^[4] 1 = 1 by decide, show shortcutSlope 4 1 = 9 by decide]
  have hstep : shortcutStep v = 243 * y - 106 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    dsimp [y]
    omega
  have hR := triplingUpperHalving_upperLabel hp (show 0 < u by omega) (by decide : 2 ≤ 3)
    (show 6 = d + 2 ∨ 6 = d + 3 by omega) (show 3 ^ 6 * u = 1 + 2 ^ 3 * v from hshape)
  have hnextL : shortcutStep^[5] y = 1 + 3 * j := by
    rw [show y = 10 + 2 ^ 5 * j from rfl, shortcutIterate_add_pow,
      show shortcutStep^[5] 10 = 1 by decide, show shortcutSlope 5 10 = 3 by decide]
  have hnextR : shortcutStep^[5] (243 * y - 106) = 243 * (1 + 3 * j) - 25 := by
    rw [show 243 * y - 106 = 2324 + 2 ^ 5 * (243 * j) by dsimp [y]; omega,
      shortcutIterate_add_pow, show shortcutStep^[5] 2324 = 218 by decide,
      show shortcutSlope 5 2324 = 3 by decide]
    omega
  exact ⟨(phaseSixMinus25_label hp (shortcutFork_halvings d u)).trans
      ((phaseSixMinus25_label hp hlo).trans (phaseSixMinus25_label hp hnextL)),
    hR.trans ((phaseSixMinus25_label hp (show shortcutStep^[1] v = _ from hstep)).trans
      (phaseSixMinus25_label hp hnextR))⟩

private theorem phaseSixMinus25_priceBound {C N r : ℕ} (hr : r ≤ N)
    (hN : 81 * 3 ^ (7 * N) ≤ C * 2 ^ (11 * N)) :
    81 * 3 ^ (7 * r) ≤ C * 2 ^ (11 * r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hk : (2 : ℕ) ^ (11 * k) ≤ 3 ^ (7 * k) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [Nat.mul_add, Nat.mul_add, pow_add, pow_add, ← mul_assoc, ← mul_assoc] at hN
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hk).trans hN) (by positivity)

private theorem phaseSixMinus25_rawPrice {d u j r t : ℕ} (hd : d = 3 ∨ d = 4)
    (hy : 9 * u + 7 = 16 * (10 + 32 * j)) (hZ : 1 + 3 * j = 2 ^ (11 * r) * t)
    (hz : 32 ≤ 1 + 3 * j) (hr : (d = 3 → r ≤ 9) ∧ (d = 4 → r ≤ 20)) :
    81 * (3 ^ (7 * r) * t) - 8 < 2 ^ d * u := by
  have hmul (C : ℕ) (hc : 81 * 3 ^ (7 * r) ≤ C * 2 ^ (11 * r)) :
      81 * (3 ^ (7 * r) * t) ≤ C * (1 + 3 * j) := by
    rw [hZ]
    simpa only [mul_assoc] using Nat.mul_le_mul_right t hc
  rcases hd with rfl | rfl
  · have h := hmul 147 (phaseSixMinus25_priceBound (hr.1 rfl) (by decide))
    norm_num
    omega
  · have h := hmul 302 (phaseSixMinus25_priceBound (hr.2 rfl) (by decide))
    norm_num
    omega

/-- For the phase-six minus-25 pair, these are the entire two funded bands
obtained by retiming until the current helper is outside the minus-eight reserve. -/
def TriplingPhaseSixMinus25CycleCovered (b : ℕ) : Prop :=
  ∃ d u v j h w : ℕ, b = 2 ^ d * u ∧ (d = 3 ∨ d = 4) ∧
    729 * u = 1 + 8 * v ∧ Odd v ∧ 9 * u + 7 = 16 * (10 + 32 * j) ∧
    1 + 3 * j = 2 ^ h * w ∧ Odd w ∧ 5 ≤ h ∧ (d = 3 → h ≤ 138) ∧ (d = 4 → h ≤ 259)

theorem triplingAgreement_of_phaseSixMinus25CycleCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingPhaseSixMinus25CycleCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, v, j, h, w, rfl, hd, hshape, hv, hy, hzw, hw, hh, h3, h4⟩ := h
  let r := (h - 29) / 11
  let s := h - 11 * r
  let t := 2 ^ s * w
  have hsum : h = 11 * r + s := by dsimp [r, s]; omega
  have hs : 5 ≤ s := by dsimp [r, s]; omega
  have hs' : s < 40 := by dsimp [r, s]; omega
  have hr : (d = 3 → r ≤ 9) ∧ (d = 4 → r ≤ 20) := by
    constructor
    · intro hd3
      have := h3 hd3
      dsimp [r]
      omega
    · intro hd4
      have := h4 hd4
      dsimp [r]
      omega
  have hZ : 1 + 3 * j = 2 ^ (11 * r) * t := by
    rw [hzw, hsum, pow_add]
    dsimp [t]
    ring
  have hZ32 : 32 ≤ 1 + 3 * j := by
    rw [hzw]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hh).trans
      (Nat.le_mul_of_pos_right _ hw.pos)
  have hT : 3 ^ (7 * r) * t = 2 ^ s * (3 ^ (7 * r) * w) := by dsimp [t]; ring
  have h32 : 32 ∣ 3 ^ (7 * r) * t := by
    rw [hT]
    exact (Nat.pow_dvd_pow 2 hs).trans (dvd_mul_right _ _)
  have h40 : ¬ 2 ^ 40 ∣ 3 ^ (7 * r) * t := by
    rw [hT]
    have hOdd : Odd ((3 : ℕ) ^ (7 * r)) := (by decide : Odd (3 : ℕ)).pow
    exact adaptive_not_dvd_of_short hs' (hOdd.mul hw)
  have href : 8 * u ≤ 2 ^ d * u := by
    rcases hd with rfl | rfl
    · exact le_rfl
    · norm_num
      omega
  have hWbase := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 _)
  have hlp : 38 * (1 + 3 * j) < W (2 ^ d * u) :=
    (show 38 * (1 + 3 * j) < 8 * u by omega).trans_le (href.trans hWbase)
  have hcp := (phaseSixMinus25_rawPrice hd hy hZ hZ32 hr).trans_le hWbase
  obtain ⟨hl, hu⟩ := phaseSixMinus25_labels hp hd hv hshape hy
  have ht : 0 < t := Nat.mul_pos (by positivity) hw.pos
  exact hl.trans ((triplingAgreement_of_phaseSixMinus25CyclePrice hp hW ht
    hZ h32 h40 hlp hcp hbelow).trans hu.symm)

#print axioms triplingPhaseSixMinus25_cycle
#print axioms triplingAgreement_of_phaseSixMinus25CyclePrice
#print axioms triplingAgreement_of_phaseSixMinus25CycleCovered

end CollatzConjecture
