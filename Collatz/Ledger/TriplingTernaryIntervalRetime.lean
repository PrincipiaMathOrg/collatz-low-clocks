import Collatz.Ledger.TriplingClockSeventeenInterval

namespace CollatzConjecture

open Function

private theorem retimedIntervalLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i a x : ℕ} (h : shortcutStep^[i] a = x) : P a ↔ P x := by
  subst x
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The ordinary upper donor used by the ternary mixer construction is independent
of the clock, up to the final halvings. -/
theorem triplingTernaryInterval_basicUpperDonor {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {D g u v : ℕ} (hD : 3 ≤ D) (hg : 2 ≤ g) (hu : 0 < u)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    P (4 * (2 ^ (D - 3) * u) - 1) ↔ P v := by
  let Y := 3 ^ (D - 1) * u - 1
  have hlin : 3 * Y + 2 = 4 * (2 ^ (g - 2) * v) := by
    have hpow3 : (3 : ℕ) ^ D = 3 * 3 ^ (D - 1) := by
      conv_lhs => rw [show D = D - 1 + 1 by omega, pow_succ, mul_comm]
    have hpow2 : (2 : ℕ) ^ g = 4 * 2 ^ (g - 2) := by
      conv_lhs => rw [show g = g - 2 + 2 by omega, pow_add, mul_comm]
      norm_num
    simp only [hpow3, hpow2, mul_assoc] at hshape
    have hpos : 0 < (3 : ℕ) ^ (D - 1) * u := by positivity
    dsimp only [Y]
    omega
  let t := Y / 4
  have hY : Y = 2 + 2 ^ 2 * t := by dsimp [t]; omega
  have hstep : shortcutStep^[2] Y = 2 ^ (g - 2) * v := by
    rw [hY, shortcutIterate_add_pow, show shortcutStep^[2] 2 = 2 by decide,
      show shortcutSlope 2 2 = 3 by decide]
    rw [hY] at hlin
    norm_num at hlin
    omega
  have hrun := adaptive_odd_shift (D - 1) u hu
  have hstart : (2 : ℕ) ^ (D - 1) * u = 4 * (2 ^ (D - 3) * u) := by
    rw [show D - 1 = D - 3 + 2 by omega, pow_add]
    norm_num
    ring
  rw [hstart] at hrun
  exact (retimedIntervalLabel hp hrun).trans ((retimedIntervalLabel hp hstep).trans
    (retimedIntervalLabel hp (shortcutFork_halvings (g - 2) v)))

/-- An arbitrary ordinary lower replay at a light ternary mixer may supply the
terminal interval site. Both prices use the original parent. -/
theorem triplingAgreement_of_ternaryIntervalWithReplay {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D g u v a y L : ℕ} (hu : 0 < u) (hg : 2 ≤ g) (hD : 3 ≤ D)
    (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hleft : P (2 ^ d * u) ↔ P 1)
    (ha : 0 < a) (ha9 : a % 9 = 1) (haPrice : W a < W (2 ^ d * u))
    (hlanding : shortcutStep^[L] a = y) (hy : 0 < y) (hyPrice : 38 * y < W (2 ^ d * u))
    (hupper : P (9 * a - 1) ↔ P (4 * (2 ^ (D - 3) * u) - 1))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hlow := (retimedIntervalLabel hp hlanding).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hy hyPrice)
  have hdonor := triplingTernaryInterval_basicUpperDonor hp hD hg hu hshape
  have hright := (triplingUpperHalving_upperLabel hp hu hg hphase hshape).trans
    (hdonor.symm.trans (hupper.symm.trans ((hbelow a ha ha9 haPrice).symm.trans hlow)))
  exact hleft.trans hright.symm

private theorem retimedInterval_unit {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {a : ℕ} (h32 : a % 32 = 12 ∨ a % 32 = 16) (h81 : a % 81 = 10) : W a = a := by
  have avoid {m n r : ℕ} (hm : n ∣ m) (hr : a % n ≠ r % n) : a % m ≠ r := by
    intro he
    apply hr
    rw [← he, Nat.mod_mod_of_dvd a hm]
  have h2 : a % 2 = 0 := by rw [← Nat.mod_mod_of_dvd a (by decide : 2 ∣ 32)]; omega
  have hbase : extendedTriplingWeight a = a := by
    simp only [extendedTriplingWeight, avoid (m := 8192) (n := 2) (r := 2031) (by decide) (by omega),
      avoid (m := 16) (n := 2) (r := 1) (by decide) (by omega),
      avoid (m := 4782969) (n := 81) (r := 1) (by decide) (by omega),
      avoid (m := 4782969) (n := 81) (r := 4782952) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627759) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627768) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627775) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 0) (by decide) (by omega), ite_false, one_mul]
  exact le_antisymm (hW.2.2 a hbase (Or.inl (avoid (n := 2) (by decide) (by omega)))
    (avoid (n := 2) (by decide) (by omega))) ((extendedTriplingWeight_ge a).trans (hW.1 a))

private theorem retimedInterval_twoContacts (k : ℕ) :
    shortcutStep^[7] (12 + 128 * k) = 1 + 9 * k ∧
    shortcutStep^[5] (9 * (12 + 128 * k) - 1) = 4 * (23 + 243 * k) - 1 := by
  constructor
  · rw [show 12 + 128 * k = 12 + 2 ^ 7 * k by norm_num, shortcutIterate_add_pow,
      show shortcutStep^[7] 12 = 1 by decide, show shortcutSlope 7 12 = 9 by decide]
  · rw [show 9 * (12 + 128 * k) - 1 = 107 + 2 ^ 5 * (36 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[5] 107 = 91 by decide,
      show shortcutSlope 5 107 = 27 by decide]
    omega

private theorem retimedInterval_threeContacts (k : ℕ) :
    shortcutStep^[8] (304 + 512 * k) = 11 + 18 * k ∧
    shortcutStep^[8] (9 * (304 + 512 * k) - 1) = 6 * (433 + 729 * k) - 1 := by
  constructor
  · rw [show 304 + 512 * k = 304 + 2 ^ 8 * (2 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[8] 304 = 11 by decide,
      show shortcutSlope 8 304 = 9 by decide]
    omega
  · rw [show 9 * (304 + 512 * k) - 1 = 2735 + 2 ^ 8 * (18 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[8] 2735 = 2597 by decide,
      show shortcutSlope 8 2735 = 243 by decide]
    omega

private theorem retimedInterval_lowerAtLeastSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d u : ℕ} (hd : 6 ≤ d) (hu : 0 < u)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P 1 := by
  have hRank := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 (2 ^ d * u))
  have huPrice : 38 * u < W (2 ^ d * u) :=
    (Nat.mul_lt_mul_of_pos_right ((show 38 < (2 : ℕ) ^ 6 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) hd)) hu).trans_le hRank
  exact (retimedIntervalLabel hp (shortcutFork_halvings d u)).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hu huPrice)

set_option maxHeartbeats 3000000 in
private theorem retimedInterval_lowerAtFive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {g u v : ℕ} (hg : 2 ≤ g) (hb9 : (32 * u) % 9 = 1)
    (hshape : 3 ^ 8 * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (32 * u)) : P (32 * u) ↔ P 1 := by
  have hdiv : 4 ∣ (2 : ℕ) ^ g * v := dvd_mul_of_dvd_left (pow_dvd_pow 2 hg) v
  have hmod := Nat.mod_eq_zero_of_dvd hdiv
  have hleft : (3 ^ 8 * u) % 4 = u % 4 := by
    rw [Nat.mul_mod, show (3 : ℕ) ^ 8 % 4 = 1 by decide, one_mul, Nat.mod_mod]
  have hright : (1 + 2 ^ g * v) % 4 = 1 := by rw [Nat.add_mod, hmod]
  have hu4 : u % 4 = 1 := by rw [← hleft, hshape, hright]
  let t := u / 4
  have hform : u = 1 + 2 ^ 2 * t := by simpa [t, hu4] using (Nat.mod_add_div u 4).symm
  have hT : shortcutStep^[2] u = 1 + 3 * t := by
    rw [hform, shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
      show shortcutSlope 2 1 = 3 by decide]
  have hRank := (extendedTriplingWeight_ge (32 * u)).trans (hW.1 (32 * u))
  have hprice : 38 * (1 + 3 * t) < W (32 * u) := by
    have hform' : u = 1 + 4 * t := hform
    have ht : 0 < t := by clear * - hform' hb9; omega
    apply lt_of_lt_of_le _ hRank
    clear * - hform' ht
    omega
  have hstart : shortcutStep^[5] (32 * u) = u := shortcutFork_halvings 5 u
  have hsite : 0 < 1 + 3 * t := by omega
  have hsmall : P (1 + 3 * t) ↔ P 1 := TriplingInitialInterval38.initial_interval hp hW hbelow hsite hprice
  exact (retimedIntervalLabel hp hstart).trans ((retimedIntervalLabel hp hT).trans hsmall)

def TriplingTernaryIntervalRetimeCovered (b : ℕ) : Prop :=
  ∃ d D g u v : ℕ, 2 ≤ g ∧ b = 2 ^ d * u ∧ 3 ^ D * u = 1 + 2 ^ g * v ∧
    ((6 ≤ d ∧ D = d + 2 ∧ (2 ^ (D - 3) * u) % 19683 = 15089) ∨
      (5 ≤ d ∧ D = d + 3 ∧ (2 ^ (D - 3) * u) % 59049 = 37612))

theorem triplingAgreement_of_ternaryIntervalRetimeCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb9 : b % 9 = 1) (h : TriplingTernaryIntervalRetimeCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, g, u, v, hg, rfl, hshape, hphase⟩ := h
  have hu : 0 < u := by
    by_contra! h
    simp [show u = 0 by omega] at hshape
    omega
  let C := 2 ^ (D - 3) * u
  have hRank := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 (2 ^ d * u))
  rcases hphase with ⟨hd, hD, hres⟩ | ⟨hd, hD, hres⟩
  · change C % 19683 = 15089 at hres
    let k := 62 + 81 * (C / 19683)
    have hC : C = 23 + 243 * k := by dsimp [k]; omega
    let a := 12 + 128 * k
    let y := 1 + 9 * k
    have haPos : 0 < a := by dsimp [a]; omega
    have ha81 : a % 81 = 10 := by dsimp [a, k]; omega
    have ha9 : a % 9 = 1 := by rw [← Nat.mod_mod_of_dvd a (by decide : 9 ∣ 81), ha81]
    have haLight := retimedInterval_unit hW (Or.inl (show a % 32 = 12 by dsimp [a]; omega)) ha81
    have hscale : 2 * C = 2 ^ d * u := by
      dsimp only [C]
      conv_rhs => rw [show d = D - 3 + 1 by omega, pow_succ]
      ring
    have hCbudget : 2 * C ≤ W (2 ^ d * u) := by rw [hscale]; exact hRank
    have hAprice : W a < W (2 ^ d * u) := by
      rw [haLight]
      exact (show a < 2 * C by rw [hC]; dsimp [a]; omega).trans_le hCbudget
    have hYprice : 38 * y < W (2 ^ d * u) :=
      (show 38 * y < 2 * C by rw [hC]; dsimp [y]; omega).trans_le hCbudget
    have hUpper : P (9 * a - 1) ↔ P (4 * C - 1) := by
      rw [hC]
      exact retimedIntervalLabel hp (retimedInterval_twoContacts k).2
    exact triplingAgreement_of_ternaryIntervalWithReplay hp hW hu hg (by omega) (Or.inl hD) hshape
      (retimedInterval_lowerAtLeastSix hp hW hd hu hbelow) haPos ha9 hAprice
      (retimedInterval_twoContacts k).1 (show 0 < y by dsimp [y]; omega) hYprice hUpper hbelow
  · change C % 59049 = 37612 at hres
    let k := 51 + 81 * (C / 59049)
    have hC : C = 433 + 729 * k := by dsimp [k]; omega
    let a := 304 + 512 * k
    let y := 11 + 18 * k
    have haPos : 0 < a := by dsimp [a]; omega
    have ha81 : a % 81 = 10 := by dsimp [a, k]; omega
    have ha9 : a % 9 = 1 := by rw [← Nat.mod_mod_of_dvd a (by decide : 9 ∣ 81), ha81]
    have haLight := retimedInterval_unit hW (Or.inr (show a % 32 = 16 by dsimp [a]; omega)) ha81
    have hscale : C = 2 ^ d * u := by dsimp only [C]; rw [show D - 3 = d by omega]
    have hCbudget : C ≤ W (2 ^ d * u) := by rw [hscale]; exact hRank
    have hAprice : W a < W (2 ^ d * u) := by
      rw [haLight]
      exact (show a < C by rw [hC]; dsimp [a]; omega).trans_le hCbudget
    have hYprice : 38 * y < W (2 ^ d * u) :=
      (show 38 * y < C by rw [hC]; dsimp [y]; omega).trans_le hCbudget
    have hUpper : P (9 * a - 1) ↔ P (4 * C - 1) := by
      have hmiddle : P (9 * a - 1) ↔ P (6 * C - 1) := by
        rw [hC]
        exact retimedIntervalLabel hp (retimedInterval_threeContacts k).2
      have hCpos : 0 < C := by rw [hC]; omega
      have hn : shortcutStep^[1] (4 * C - 1) = 6 * C - 1 := by
        simpa only [pow_one, ← mul_assoc, show (2 : ℕ) * 2 = 4 by decide,
          show (3 : ℕ) * 2 = 6 by decide] using adaptive_odd_shift 1 (2 * C) (by positivity)
      exact hmiddle.trans (retimedIntervalLabel hp hn).symm
    have hLeft : P (2 ^ d * u) ↔ P 1 := by
      by_cases h6 : 6 ≤ d
      · exact retimedInterval_lowerAtLeastSix hp hW h6 hu hbelow
      · have h5 : d = 5 := by omega
        have hD8 : D = 8 := by omega
        rw [h5] at hb9 hbelow ⊢
        exact retimedInterval_lowerAtFive hp hW hg hb9 (by rw [← hD8]; exact hshape) hbelow
    exact triplingAgreement_of_ternaryIntervalWithReplay hp hW hu hg (by omega) (Or.inr hD) hshape
      hLeft haPos ha9 hAprice (retimedInterval_threeContacts k).1
      (show 0 < y by dsimp [y]; omega) hYprice hUpper hbelow

#print axioms triplingTernaryInterval_basicUpperDonor
#print axioms triplingAgreement_of_ternaryIntervalWithReplay
#print axioms triplingAgreement_of_ternaryIntervalRetimeCovered

end CollatzConjecture
