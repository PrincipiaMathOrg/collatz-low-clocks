import Collatz.Community.Ledger.TriplingCrossClockSignedFold

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000

private theorem shellThirtyNine_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b k : ℕ} (h : shortcutStep^[k] a = b) : P a ↔ P b := by
  subst b
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The charged helper's upper arm and the first six-gap endpoint
share the same ordinary donor after their actual signed exits. -/
theorem triplingShellThirtyNine_leftReplay {u : ℕ} (hu : 0 < u)
    (hbits : 2 ^ 17 ∣ 3 ^ 44 * u - 1) :
    let r := 2 ^ 37 * u
    ∃ donor, 2 ^ 17 * donor = 3 ^ 35 * u + 42805 ∧
      shortcutStep^[56] (243 * (4 * r) - 7) = donor ∧
      shortcutStep^[60] (9 * (64 * r - 1) - 1) = donor := by
  have hpos : 0 < (3 : ℕ) ^ 44 * u := Nat.mul_pos (by positivity) hu
  obtain ⟨j, hj⟩ := hbits
  have hform : 3 ^ 44 * u = 1 + 2 ^ 17 * j := by omega
  have hm : 3 ^ 44 * u ≡ 3 ^ 44 * 69265 [MOD 2 ^ 17] := by
    change (3 ^ 44 * u) % (2 ^ 17) = (3 ^ 44 * 69265) % (2 ^ 17)
    rw [hform, Nat.add_mod, Nat.mul_mod _ j]
    norm_num
  have cop : Nat.Coprime (2 ^ 17) (3 ^ 44) := ((by decide : Nat.Coprime 2 3).pow_left 17).pow_right 44
  have hc := hm.cancel_left_of_coprime cop
  change u % (2 ^ 17) = 69265 % (2 ^ 17) at hc
  rw [Nat.mod_eq_of_lt (by decide : 69265 < (2 : ℕ) ^ 17)] at hc
  let k := u / 2 ^ 17
  have huForm : u = 69265 + 2 ^ 17 * k := by
    dsimp only [k]
    rw [← hc]
    exact (Nat.mod_add_div u _).symm
  let r := 2 ^ 37 * u
  let donor := 26439170618303030 + 3 ^ 35 * k
  refine ⟨donor, ?_, ?_, ?_⟩
  · rw [huForm]
    dsimp only [donor]
    ring
  · have hy : 243 * (4 * r) - 7 = 9253157257095413753 + 2 ^ 56 * (243 * k) := by
      dsimp only [r]
      rw [huForm, show 243 * (4 * (2 ^ 37 * (69265 + 2 ^ 17 * k))) =
        9253157257095413760 + 2 ^ 56 * (243 * k) by ring]
      omega
    change shortcutStep^[56] (243 * (4 * r) - 7) = donor
    rw [hy, shortcutIterate_add_pow, show shortcutStep^[56] 9253157257095413753 =
      26439170618303030 by decide +kernel, show shortcutSlope 56 9253157257095413753 = 3 ^ 30 by decide +kernel]
    dsimp only [donor]
    ring
  · have hq : 9 * (64 * r - 1) - 1 = 5483352448649134070 + 2 ^ 60 * (9 * k) := by
      have hr : 64 * r = 609261383183237120 + 2 ^ 60 * k := by
        dsimp only [r]
        rw [huForm]
        ring
      rw [hr]
      clear * - hr
      norm_num at hr ⊢
      omega
    change shortcutStep^[60] (9 * (64 * r - 1) - 1) = donor
    rw [hq, shortcutIterate_add_pow, show shortcutStep^[60] 5483352448649134070 =
      26439170618303030 by decide +kernel, show shortcutSlope 60 5483352448649134070 = 3 ^ 33 by decide +kernel]
    dsimp only [donor]
    ring

/-- The second six-gap endpoint runs to its minus-one exit in 39 ordinary steps. -/
theorem triplingShellThirtyNine_rightReplay {u : ℕ} (hu : 0 < u) :
    shortcutStep^[39] (243 * (4 * (2 ^ 37 * u)) - 1) = 3 ^ 44 * u - 1 := by
  let r := 2 ^ 37 * u
  have hr : 0 < r := Nat.mul_pos (by positivity) hu
  obtain ⟨j, hj⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  have hfirst : shortcutStep^[2] (243 * (4 * r) - 1) = 2187 * r - 1 := by
    rw [hj, show 243 * (4 * (j + 1)) - 1 = 971 + 2 ^ 2 * (243 * j) by omega,
      shortcutIterate_add_pow, show shortcutStep^[2] 971 = 2186 by decide,
      show shortcutSlope 2 971 = 9 by decide]
    omega
  have hlast := adaptive_odd_shift 37 (2187 * u) (by positivity : 0 < 2187 * u)
  rw [show 2 ^ 37 * (2187 * u) = 2187 * r by dsimp only [r]; ring,
    show 3 ^ 37 * (2187 * u) = 3 ^ 44 * u by ring] at hlast
  change shortcutStep^[39] (243 * (4 * r) - 1) = _
  rw [show 39 = 37 + 2 by decide, iterate_add_apply, hfirst, hlast]

private theorem shellThirtyNine_price {u n k a b : ℕ} (hu : 0 < u)
    (hvalue : 2 ^ k * n ≤ a * u + b) (hcost : 38 * (a + b) + 2 ^ k < 2 ^ (44 + k)) :
    38 * n < 2 ^ 44 * u - 1 := by
  let q := (2 : ℕ) ^ k
  have hb : b ≤ b * u := Nat.le_mul_of_pos_right _ hu
  have hq : q ≤ q * u := Nat.le_mul_of_pos_right _ hu
  have hbound : q * (38 * n + 1) ≤ (38 * (a + b) + q) * u := calc
    _ = 38 * (q * n) + q := by ring
    _ ≤ 38 * (a * u + b * u) + q * u :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (hvalue.trans (Nat.add_le_add_left hb _))) hq
    _ = _ := by ring
  rw [pow_add] at hcost
  have hstrict : q * (38 * n + 1) < q * (2 ^ 44 * u) := calc
    _ ≤ (38 * (a + b) + q) * u := hbound
    _ < (2 ^ 44 * q) * u := Nat.mul_lt_mul_of_pos_right hcost hu
    _ = _ := by ring
  have hsmall := Nat.lt_of_mul_lt_mul_left hstrict
  omega

private theorem shellThirtyNine_leftInterval {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B u : ℕ} (hu : 0 < u)
    (hbits : 2 ^ 17 ∣ 3 ^ 44 * u - 1) (hbudget : 2 ^ 44 * u - 1 ≤ W B)
    (hbelow : TriplingAgreementBelowWith W P B) : P (243 * (4 * (2 ^ 37 * u)) - 7) ↔ P 1 := by
  obtain ⟨donor, hd, hleft, _⟩ := triplingShellThirtyNine_leftReplay hu hbits
  have hdpos : 0 < donor := by
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hd
  have hprice := shellThirtyNine_price hu hd.le
    (by decide +kernel : 38 * (3 ^ 35 + 42805) + 2 ^ 17 < (2 : ℕ) ^ (44 + 17))
  exact (shellThirtyNine_label hp hleft).trans
    (TriplingInitialInterval38.initial_interval hp hw hbelow hdpos (hprice.trans_le hbudget))

/-- At high right precision both actual orbits visit the original factor-38 interval. -/
theorem triplingShellThirtyNine_of_precision {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B u : ℕ} (hu : 0 < u)
    (hbits : 2 ^ 31 ∣ 3 ^ 44 * u - 1) (hbudget : 2 ^ 44 * u - 1 ≤ W B)
    (hbelow : TriplingAgreementBelowWith W P B) :
    P (243 * (4 * (2 ^ 37 * u)) - 7) ↔ P (243 * (4 * (2 ^ 37 * u)) - 1) := by
  have hdiv : (2 : ℕ) ^ 17 ∣ 2 ^ (31 : ℕ) := Nat.pow_dvd_pow 2 (by decide)
  have hleft := shellThirtyNine_leftInterval hp hw hu (hdiv.trans hbits) hbudget hbelow
  obtain ⟨v, hv⟩ := hbits
  have hbig : 1 < (3 : ℕ) ^ 44 * u :=
    (by decide : 1 < (3 : ℕ) ^ 44).trans_le (Nat.le_mul_of_pos_right _ hu)
  have hvpos : 0 < v := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hv
    omega
  have hprice := shellThirtyNine_price (n := v) (a := 3 ^ 44) (b := 0) (k := 31) hu
    (by rw [← hv, add_zero]; exact Nat.sub_le _ _) (by decide +kernel)
  have hright : P (243 * (4 * (2 ^ 37 * u)) - 1) ↔ P v := by
    apply (shellThirtyNine_label hp (triplingShellThirtyNine_rightReplay hu)).trans
    rw [hv]
    exact shellThirtyNine_label hp (shortcutFork_halvings 31 v)
  exact hleft.trans (hright.trans (TriplingInitialInterval38.initial_interval hp hw hbelow hvpos
    (hprice.trans_le hbudget))).symm

/-- At an intermediate exact right depth, a shared signed-fold certificate
with a six-bit or larger drop supplies the right interval donor. -/
theorem triplingShellThirtyNine_of_signedFold {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B u v ℓ p : ℕ} {cert : TriplingCrossClockSignedFold.Certificate}
    (hcert : cert.Valid ℓ p) (hu : 0 < u) (hv : Odd v) (hprec : 17 ≤ ℓ) (hp6 : 6 ≤ p) (hp43 : p ≤ 43)
    (hshape : 3 ^ 44 * u = 1 + 2 ^ ℓ * v) (hbudget : 2 ^ 44 * u - 1 ≤ W B)
    (hbelow : TriplingAgreementBelowWith W P B) :
    P (243 * (4 * (2 ^ 37 * u)) - 7) ↔ P (243 * (4 * (2 ^ 37 * u)) - 1) := by
  have hright : 3 ^ 44 * u - 1 = 2 ^ ℓ * v := by omega
  have hdiv : (2 : ℕ) ^ 17 ∣ 2 ^ ℓ := Nat.pow_dvd_pow 2 hprec
  have hbits : 2 ^ 17 ∣ 3 ^ 44 * u - 1 := by rw [hright]; exact hdiv.trans (dvd_mul_right _ _)
  have hleft := shellThirtyNine_leftInterval hp hw hu hbits hbudget hbelow
  let h := 44 - p
  have hex : h + p = 44 := by dsimp only [h]; omega
  have hh : 1 ≤ h := by dsimp only [h]; omega
  have h2 : 2 ≤ (2 : ℕ) ^ h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hh
  have donorPos : 0 < 2 ^ h * u - 1 := by
    have hmul := h2.trans (Nat.le_mul_of_pos_right ((2 : ℕ) ^ h) hu)
    omega
  have hpPrice : 39 < (2 : ℕ) ^ p := (by decide : 39 < (2 : ℕ) ^ 6).trans_le
    (Nat.pow_le_pow_right (by decide) hp6)
  have hprice := shellThirtyNine_price (n := 2 ^ h * u - 1) (a := 2 ^ h) (b := 0) (k := 0) hu (by simp)
    (by simp only [add_zero, pow_zero];
        have ha := Nat.mul_lt_mul_of_pos_right hpPrice (show 0 < (2 : ℕ) ^ h by positivity)
        rw [← pow_add, show p + h = 44 by omega] at ha
        omega)
  have hfold := TriplingCrossClockSignedFold.signedSite hp hcert hu hv (h := h) (by rwa [hex])
  have hlow := TriplingInitialInterval38.initial_interval hp hw hbelow donorPos (hprice.trans_le hbudget)
  have hR : P (243 * (4 * (2 ^ 37 * u)) - 1) ↔ P v := by
    apply (shellThirtyNine_label hp (triplingShellThirtyNine_rightReplay hu)).trans
    rw [hright]
    exact shellThirtyNine_label hp (shortcutFork_halvings ℓ v)
  exact hleft.trans (hR.trans (hfold.symm.trans hlow)).symm

/-- The actual physical depth-38 equation gives the original allowance.
Both ordinary exits are covered on the displayed right precisions. -/
theorem triplingClockThirteenShellThirtyNine {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {U u : ℕ} (hU : 0 < U) (hu : 0 < u)
    (hphysical : 3 ^ 29 * U + 205 = 2 ^ 52 * u)
    (hcase : 2 ^ 31 ∣ 3 ^ 44 * u - 1 ∨
      ∃ ℓ v : ℕ, (ℓ = 17 ∨ ℓ = 21 ∨ ℓ = 28) ∧ Odd v ∧ 3 ^ 44 * u = 1 + 2 ^ ℓ * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 38 * U)) :
    P (243 * (4 * (2 ^ 37 * u)) - 7) ↔ P (243 * (4 * (2 ^ 37 * u)) - 1) := by
  have hb : 2 ^ 44 * u ≤ 2 ^ 38 * U := by
    have hbScaled : 2 ^ 8 * (2 ^ 44 * u) ≤ 2 ^ 8 * (2 ^ 38 * U) := calc
      _ = 2 ^ 52 * u := by ring
      _ = 3 ^ 29 * U + 205 := hphysical.symm
      _ ≤ (3 ^ 29 + 205) * U := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hU) _
      _ ≤ 2 ^ 46 * U := Nat.mul_le_mul_right _ (by decide +kernel)
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hbScaled (by decide)
  have hbudget := (Nat.sub_le (2 ^ 44 * u) 1).trans
    (hb.trans ((extendedTriplingWeight_ge (2 ^ 38 * U)).trans (hw.1 _)))
  rcases hcase with hhigh | ⟨ℓ, v, hℓ | hℓ | hℓ, hv, hshape⟩
  · exact triplingShellThirtyNine_of_precision hp hw hu hhigh hbudget hbelow
  · subst ℓ
    exact triplingShellThirtyNine_of_signedFold hp hw TriplingCrossClockSignedFold.clock17 hu hv
      (by decide) (by decide) (by decide) hshape hbudget hbelow
  · subst ℓ
    exact triplingShellThirtyNine_of_signedFold hp hw TriplingCrossClockSignedFold.clock21 hu hv
      (by decide) (by decide) (by decide) hshape hbudget hbelow
  · subst ℓ
    exact triplingShellThirtyNine_of_signedFold hp hw TriplingCrossClockSignedFold.clock28 hu hv
      (by decide) (by decide) (by decide) hshape hbudget hbelow

#print axioms triplingShellThirtyNine_leftReplay
#print axioms triplingShellThirtyNine_rightReplay
#print axioms triplingShellThirtyNine_of_precision
#print axioms triplingShellThirtyNine_of_signedFold
#print axioms triplingClockThirteenShellThirtyNine

end CollatzConjecture
