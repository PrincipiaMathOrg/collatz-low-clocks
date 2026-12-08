import Collatz.Ledger.TriplingClockSeventeenInterval

namespace CollatzConjecture

open Function

private theorem ternaryIntervalLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i a x : ℕ} (h : shortcutStep^[i] a = x) : P a ↔ P x := by
  subst x
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem ternaryInterval_cofactorOdd {C p z k : ℕ} (hk : k % 2 = 1)
    (hshape : 32 * C = 3 ^ p * z + k) : Odd z := by
  have hpow : (3 : ℕ) ^ p % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow)
  have hprod : (3 ^ p * z) % 2 = 1 := by omega
  apply Nat.odd_iff.mpr
  have hm := Nat.mul_mod (3 ^ p) z 2
  rw [hprod, hpow, one_mul, Nat.mod_mod] at hm
  exact hm.symm

private theorem ternaryInterval_light {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {j z : ℕ} (hj : 3 ≤ j) (hj' : j < 40) (hz : Odd z) (hz4 : j = 3 → z % 4 = 1)
    (h81 : (2 ^ j * z) % 81 = 10) : W (2 ^ j * z) = 2 ^ j * z := by
  let a := 2 ^ j * z
  change W a = a
  change a % 81 = 10 at h81
  have avoid {m n r : ℕ} (hm : n ∣ m) (hr : a % n ≠ r % n) : a % m ≠ r := by
    intro he
    apply hr
    rw [← he, Nat.mod_mod_of_dvd a hm]
  have h2 : a % 2 = 0 := Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 1 ≤ j by omega)) z)
  have h24 : a % 32 ≠ 24 := by
    by_cases he : j = 3
    · have hm := hz4 he
      dsimp only [a]
      rw [he]
      norm_num
      omega
    · exact avoid (n := 16) (by decide) (by
        have h16 : a % 16 = 0 := Nat.mod_eq_zero_of_dvd
          (dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 4 ≤ j by omega)) z)
        omega)
  have hzero : a % 1099511627776 ≠ 0 := by
    have hmod : a % 2 ^ (j + 1) = 2 ^ j := by
      obtain ⟨t, ht⟩ := hz
      have ha : a = 2 ^ j + 2 ^ (j + 1) * t := by
        dsimp only [a]
        rw [ht, pow_succ]
        ring
      have hlt : (2 : ℕ) ^ j < 2 ^ (j + 1) := by
        rw [pow_succ]
        have : 0 < (2 : ℕ) ^ j := by positivity
        omega
      rw [ha, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _), add_zero,
        Nat.mod_mod, Nat.mod_eq_of_lt hlt]
    exact avoid (pow_dvd_pow 2 (show j + 1 ≤ 40 by omega))
      (by rw [hmod, Nat.zero_mod]; positivity)
  have hbase : extendedTriplingWeight a = a := by
    simp only [extendedTriplingWeight, hzero,
      avoid (m := 8192) (n := 2) (r := 2031) (by decide) (by omega),
      avoid (m := 16) (n := 2) (r := 1) (by decide) (by omega),
      avoid (m := 4782969) (n := 81) (r := 1) (by decide) (by omega),
      avoid (m := 4782969) (n := 81) (r := 4782952) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 2) (r := 1099511627759) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627768) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 2) (r := 1099511627775) (by decide) (by omega), ite_false, one_mul]
  exact le_antisymm (hW.2.2 a hbase (Or.inl (avoid (n := 2) (by decide) (by omega)))
    (avoid (n := 2) (by decide) (by omega))) ((extendedTriplingWeight_ge a).trans (hW.1 a))

private theorem ternaryInterval_upperTwo {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {C j z : ℕ} (hz : 0 < z) (hshape : 32 * C = 3 ^ (j + 3) * z + 7) :
    P (9 * (2 ^ j * z) - 1) ↔ P (4 * C - 1) := by
  let y := 3 ^ (j + 2) * z - 1
  have hrun := adaptive_odd_shift j (9 * z) (by positivity)
  rw [show (2 : ℕ) ^ j * (9 * z) = 9 * (2 ^ j * z) by ring,
    show (3 : ℕ) ^ j * (9 * z) = 3 ^ (j + 2) * z by rw [pow_add]; norm_num; ring] at hrun
  have hlin : 3 * y + 10 = 32 * C := by
    have hpos : 0 < (3 : ℕ) ^ (j + 2) * z := by positivity
    rw [show (3 : ℕ) ^ (j + 3) * z = 3 * (3 ^ (j + 2) * z) by rw [pow_succ]; ring] at hshape
    dsimp only [y]
    omega
  let t := y / 8
  have hy : y = 2 + 2 ^ 3 * t := by dsimp [t]; norm_num; omega
  have hstop : shortcutStep^[3] y = 4 * C - 1 := by
    rw [hy, shortcutIterate_add_pow, show shortcutStep^[3] 2 = 1 by decide,
      show shortcutSlope 3 2 = 3 by decide]
    rw [hy] at hlin
    norm_num at hlin
    omega
  exact (ternaryIntervalLabel hp hrun).trans (ternaryIntervalLabel hp hstop)

private theorem ternaryInterval_upperThree {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {C j z : ℕ} (hz : 0 < z) (hshape : 32 * C = 3 ^ (j + 2) * z + 5) :
    P (9 * (2 ^ j * z) - 1) ↔ P (4 * C - 1) := by
  have hC : 0 < C := by omega
  have hrun := adaptive_odd_shift j (9 * z) (by positivity)
  rw [show (2 : ℕ) ^ j * (9 * z) = 9 * (2 ^ j * z) by ring,
    show (3 : ℕ) ^ j * (9 * z) = 3 ^ (j + 2) * z by rw [pow_add]; norm_num; ring,
    show (3 : ℕ) ^ (j + 2) * z - 1 = 32 * C - 6 by omega] at hrun
  have hstop : shortcutStep^[4] (32 * C - 6) = 6 * C - 1 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 1 ≤ C by omega)
    rw [ht, show 32 * (1 + t) - 6 = 26 + 2 ^ 4 * (2 * t) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 26 = 5 by decide,
      show shortcutSlope 4 26 = 3 by decide]
    omega
  have hbase : shortcutStep^[1] (4 * C - 1) = 6 * C - 1 := by
    simpa only [pow_one, ← mul_assoc, show (2 : ℕ) * 2 = 4 by decide,
      show (3 : ℕ) * 2 = 6 by decide] using (adaptive_odd_shift 1 (2 * C) (by positivity))
  exact (ternaryIntervalLabel hp hrun).trans ((ternaryIntervalLabel hp hstop).trans
    (ternaryIntervalLabel hp hbase).symm)

private theorem ternaryInterval_join {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b C j z : ℕ} (hz : 0 < z) (h81 : (2 ^ j * z) % 81 = 10)
    (haPrice : W (2 ^ j * z) < W b) (hzPrice : 38 * z < W b)
    (hu : P (9 * (2 ^ j * z) - 1) ↔ P (4 * C - 1))
    (hbelow : TriplingAgreementBelowWith W P b) : P (4 * C - 1) ↔ P 1 := by
  have ha9 : (2 ^ j * z) % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81), h81]
  have hpay := hbelow (2 ^ j * z) (by positivity) ha9 haPrice
  have hlow := TriplingInitialInterval38.initial_interval hp hW hbelow hz hzPrice
  exact hu.symm.trans (hpay.symm.trans
    ((ternaryIntervalLabel hp (shortcutFork_halvings j z)).trans hlow))

/-- One protected mixer for the first phase, for every eligible exponent and outer budget. -/
theorem triplingTernaryInterval_phaseTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b C j z : ℕ} (hj : 3 ≤ j) (hj' : j < 40) (hshape : 32 * C = 3 ^ (j + 3) * z + 7)
    (h81 : (2 ^ j * z) % 81 = 10) (hbudget : 2 * C ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (4 * C - 1) ↔ P 1 := by
  have hz := ternaryInterval_cofactorOdd (by decide : 7 % 2 = 1) hshape
  have hzPos : 0 < z := by have h := Nat.odd_iff.mp hz; omega
  have ha := ternaryInterval_light hW hj hj' hz (by
    intro h
    rw [h] at hshape
    norm_num at hshape
    omega) h81
  let t := j - 3
  have hp3 : (3 : ℕ) ^ (j + 3) = 729 * 3 ^ t := by
    rw [show j + 3 = 6 + t by dsimp only [t]; omega, pow_add] <;> norm_num
  have hshape' : 32 * C = 729 * (3 ^ t * z) + 7 := by rwa [hp3, mul_assoc] at hshape
  have hp2 : (2 : ℕ) ^ j = 8 * 2 ^ t := by rw [show j = 3 + t by dsimp only [t]; omega, pow_add] <;> norm_num
  have haBound : 2 ^ j * z ≤ 8 * (3 ^ t * z) := by
    rw [hp2, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z (Nat.pow_le_pow_left (by decide) t))
  have hzBound : z ≤ (3 : ℕ) ^ t * z := by
    have hpow : 0 < (3 : ℕ) ^ t := by positivity
    simpa only [one_mul] using Nat.mul_le_mul_right z (show 1 ≤ (3 : ℕ) ^ t by omega)
  exact ternaryInterval_join hp hW hzPos h81
    (by rw [ha]; exact (show 2 ^ j * z < 2 * C by omega).trans_le hbudget)
    ((show 38 * z < 2 * C by omega).trans_le hbudget) (ternaryInterval_upperTwo hp hzPos hshape) hbelow

/-- One protected mixer for the second phase, for every eligible exponent and outer budget. -/
theorem triplingTernaryInterval_phaseThree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b C j z : ℕ} (hj : 5 ≤ j) (hj' : j < 40) (hshape : 32 * C = 3 ^ (j + 2) * z + 5)
    (h81 : (2 ^ j * z) % 81 = 10) (hbudget : C ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (4 * C - 1) ↔ P 1 := by
  have hz := ternaryInterval_cofactorOdd (by decide : 5 % 2 = 1) hshape
  have hzPos : 0 < z := by have h := Nat.odd_iff.mp hz; omega
  have ha := ternaryInterval_light hW (by omega) hj' hz (by omega) h81
  let t := j - 5
  have hp3 : (3 : ℕ) ^ (j + 2) = 2187 * 3 ^ t := by
    rw [show j + 2 = 7 + t by dsimp only [t]; omega, pow_add] <;> norm_num
  have hshape' : 32 * C = 2187 * (3 ^ t * z) + 5 := by rwa [hp3, mul_assoc] at hshape
  have hp2 : (2 : ℕ) ^ j = 32 * 2 ^ t := by rw [show j = 5 + t by dsimp only [t]; omega, pow_add] <;> norm_num
  have haBound : 2 ^ j * z ≤ 32 * (3 ^ t * z) := by
    rw [hp2, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z (Nat.pow_le_pow_left (by decide) t))
  have hzBound : z ≤ (3 : ℕ) ^ t * z := by
    have hpow : 0 < (3 : ℕ) ^ t := by positivity
    simpa only [one_mul] using Nat.mul_le_mul_right z (show 1 ≤ (3 : ℕ) ^ t by omega)
  exact ternaryInterval_join hp hW hzPos h81
    (by rw [ha]; exact (show 2 ^ j * z < C by omega).trans_le hbudget)
    ((show 38 * z < C by omega).trans_le hbudget) (ternaryInterval_upperThree hp hzPos hshape) hbelow

private theorem ternaryInterval_basicDonor {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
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
  have hY : Y = 2 + 2 ^ 2 * t := by dsimp [t]; norm_num; omega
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
  exact (ternaryIntervalLabel hp hrun).trans ((ternaryIntervalLabel hp hstep).trans
    (ternaryIntervalLabel hp (shortcutFork_halvings (g - 2) v)))

def TriplingTernaryIntervalCovered (b : ℕ) : Prop :=
  ∃ d D g u v j z : ℕ, 6 ≤ d ∧ 2 ≤ g ∧ b = 2 ^ d * u ∧
    3 ^ D * u = 1 + 2 ^ g * v ∧ j < 40 ∧ (2 ^ j * z) % 81 = 10 ∧
    ((D = d + 2 ∧ 3 ≤ j ∧ 32 * (2 ^ (D - 3) * u) = 3 ^ (j + 3) * z + 7) ∨
      (D = d + 3 ∧ 5 ≤ j ∧ 32 * (2 ^ (D - 3) * u) = 3 ^ (j + 2) * z + 5))

/-- The two ternary mixer families apply independently of the upper clock. -/
theorem triplingAgreement_of_ternaryIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingTernaryIntervalCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, g, u, v, j, z, hd, hg, rfl, hshape, hj', h81, hphase⟩ := h
  have hu : 0 < u := by
    by_contra! h
    simp [show u = 0 by omega] at hshape
    omega
  let C := 2 ^ (D - 3) * u
  have hD : D = d + 2 ∨ D = d + 3 := hphase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hRank := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 (2 ^ d * u))
  have hMix : P (4 * C - 1) ↔ P 1 := by
    rcases hphase with ⟨hD1, hj, he⟩ | ⟨hD2, hj, he⟩
    · have hscale : 2 * C = 2 ^ d * u := by
        dsimp only [C]
        have hdecomp : d = D - 3 + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ]
        ring
      exact triplingTernaryInterval_phaseTwo hp hW hj hj' he h81
        (by rw [hscale]; exact hRank) hbelow
    · have hscale : C = 2 ^ d * u := by dsimp only [C]; rw [show D - 3 = d by omega]
      exact triplingTernaryInterval_phaseThree hp hW hj hj' he h81
        (by rw [hscale]; exact hRank) hbelow
  have hprice : 38 * u < W (2 ^ d * u) :=
    (Nat.mul_lt_mul_of_pos_right ((show 38 < (2 : ℕ) ^ 6 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) hd)) hu).trans_le hRank
  have hLeft := (ternaryIntervalLabel hp (shortcutFork_halvings d u)).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hu hprice)
  have hRight := (triplingUpperHalving_upperLabel hp hu hg hD hshape).trans
    ((ternaryInterval_basicDonor hp (by omega) hg hu hshape).symm.trans hMix)
  exact hLeft.trans hRight.symm

def TriplingTernaryIntervalNarrowCovered (b : ℕ) : Prop :=
  ∃ d D g u v : ℕ, 6 ≤ d ∧ 2 ≤ g ∧ b = 2 ^ d * u ∧ 3 ^ D * u = 1 + 2 ^ g * v ∧
    ((D = d + 2 ∧ (2 ^ (D - 3) * u) % 59049 = 36473) ∨
      (D = d + 3 ∧ (2 ^ (D - 3) * u) % 177147 = 53650))

theorem triplingTernaryInterval_of_narrow {b : ℕ} (h : TriplingTernaryIntervalNarrowCovered b) :
    TriplingTernaryIntervalCovered b := by
  obtain ⟨d, D, g, u, v, hd, hg, rfl, hshape, hphase⟩ := h
  let C := 2 ^ (D - 3) * u
  rcases hphase with ⟨hD, hC⟩ | ⟨hD, hC⟩
  · change C % 59049 = 36473 at hC
    let t := C / 59049
    have hf : C = 36473 + 59049 * t := by simpa [t, hC] using (Nat.mod_add_div C 59049).symm
    refine ⟨d, D, g, u, v, 3, 1601 + 2592 * t, hd, hg, rfl, hshape, by decide, ?_,
      Or.inl ⟨hD, by decide, ?_⟩⟩
    · norm_num; omega
    · change 32 * C = 3 ^ (3 + 3) * (1601 + 2592 * t) + 7
      rw [hf]
      norm_num; ring
  · change C % 177147 = 53650 at hC
    let t := C / 177147
    have hf : C = 53650 + 177147 * t := by simpa [t, hC] using (Nat.mod_add_div C 177147).symm
    refine ⟨d, D, g, u, v, 5, 785 + 2592 * t, hd, hg, rfl, hshape, by decide, ?_,
      Or.inr ⟨hD, by decide, ?_⟩⟩
    · norm_num; omega
    · change 32 * C = 3 ^ (5 + 2) * (785 + 2592 * t) + 5
      rw [hf]
      norm_num; ring

theorem triplingAgreement_of_ternaryIntervalNarrowCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingTernaryIntervalNarrowCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_ternaryIntervalCovered hp hW (triplingTernaryInterval_of_narrow h) hbelow

#print axioms triplingTernaryInterval_phaseTwo
#print axioms triplingTernaryInterval_phaseThree
#print axioms triplingAgreement_of_ternaryIntervalCovered
#print axioms triplingTernaryInterval_of_narrow
#print axioms triplingAgreement_of_ternaryIntervalNarrowCovered

end CollatzConjecture
