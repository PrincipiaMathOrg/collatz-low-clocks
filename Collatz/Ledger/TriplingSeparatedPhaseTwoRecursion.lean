import Collatz.Ledger.TriplingTernaryIntervalRetime

namespace CollatzConjecture

open Function

set_option maxHeartbeats 2400000

private theorem separatedPhaseTwoLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i a x : ℕ} (h : shortcutStep^[i] a = x) : P a ↔ P x := by
  subst x
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem separatedPhaseTwoWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {a : ℕ} (h32 : a % 32 = 8 ∨ a % 32 = 10 ∨ a % 32 = 27 ∨ a % 32 = 28)
    (h1 : a % 4782969 ≠ 1) (h17 : a % 4782969 ≠ 4782952) : W a = a := by
  have avoid {m n r : ℕ} (hm : n ∣ m) (hr : a % n ≠ r % n) : a % m ≠ r := by
    intro he
    apply hr
    rw [← he, Nat.mod_mod_of_dvd a hm]
  have h16 : a % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd a (by decide : 16 ∣ 32)]
    rcases h32 with h | h | h | h <;> norm_num [h]
  have h4 : a % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd a (by decide : 4 ∣ 32)]
    rcases h32 with h | h | h | h <;> norm_num [h]
  have hbase : extendedTriplingWeight a = a := by
    simp only [extendedTriplingWeight, h16, h1, h17,
      avoid (m := 8192) (n := 32) (r := 2031) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627759) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627768) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627775) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 0) (by decide) (by omega), ite_false, one_mul]
  exact le_antisymm (hW.2.2 a hbase (Or.inl h4) (avoid (n := 32) (by decide) (by omega)))
    ((extendedTriplingWeight_ge a).trans (hW.1 a))

private theorem separatedPhaseTwoPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {a : ℕ} (h32 : a % 32 = 8 ∨ a % 32 = 10 ∨ a % 32 = 27 ∨ a % 32 = 28)
    (h81 : a % 81 = 10) : W a = a := by
  apply separatedPhaseTwoWeight hW h32
  · intro he
    rw [← Nat.mod_mod_of_dvd a (by decide : 81 ∣ 4782969), he] at h81
    norm_num at h81
  · intro he
    rw [← Nat.mod_mod_of_dvd a (by decide : 81 ∣ 4782969), he] at h81
    norm_num at h81

private theorem separatedPhaseTwoIntervalTransfer {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x a y L R : ℕ} (ha : 0 < a) (ha9 : a % 9 = 1) (haPrice : W a < W b)
    (hL : shortcutStep^[L] a = y) (hy : 0 < y) (hyPrice : 38 * y < W b)
    (hR : shortcutStep^[R] (9 * a - 1) = 9 * x - 1)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * x - 1) ↔ P 1 := by
  have hpay := hbelow a ha ha9 haPrice
  have hlow := (separatedPhaseTwoLabel hp hL).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hy hyPrice)
  exact (separatedPhaseTwoLabel hp hR).symm.trans (hpay.symm.trans hlow)

private theorem separatedPhaseTwo_oneContacts (k : ℕ) :
    shortcutStep^[9] (10 + 63700992 * k) = 1 + 3359232 * k ∧
    shortcutStep^[18] (9 * (10 + 63700992 * k) - 1) = 9 * (1 + 4782969 * k) - 1 := by
  constructor
  · rw [show 10 + 63700992 * k = 10 + 2 ^ 9 * (124416 * k) by norm_num; ring,
      shortcutIterate_add_pow, show shortcutStep^[9] 10 = 1 by decide,
      show shortcutSlope 9 10 = 27 by decide]
    ring
  · rw [show 9 * (10 + 63700992 * k) - 1 = 89 + 2 ^ 18 * (2187 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[18] 89 = 8 by decide,
      show shortcutSlope 18 89 = 19683 by decide]
    omega

private theorem separatedPhaseTwo_minusSeventeenContacts (k : ℕ) :
    shortcutStep^[5] (42467176 + 42467328 * k) = 3981298 + 3981312 * k ∧
    shortcutStep^[19] (9 * (42467176 + 42467328 * k) - 1) = 9 * (4782952 + 4782969 * k) - 1 := by
  constructor
  · rw [show 42467176 + 42467328 * k = 42467176 + 2 ^ 5 * (1327104 * k) by norm_num; ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 42467176 = 3981298 by decide,
      show shortcutSlope 5 42467176 = 3 by decide]
    ring
  · rw [show 9 * (42467176 + 42467328 * k) - 1 = 382204583 + 2 ^ 19 * (729 * k) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[19] 382204583 = 43046567 by decide,
      show shortcutSlope 19 382204583 = 59049 by decide]
    omega

/-- The second coordinate receives the interval label under the outer budget
of the original separated helper, including both ternary charge cases. -/
theorem triplingSeparatedPhaseTwo_secondCoordinate {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (hx : x % 4096 = 1755) (hx9 : x % 9 = 1) (hbudget : 32 * x - 4 ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * x - 1) ↔ P 1 := by
  by_cases h1 : x % 4782969 = 1
  · obtain ⟨k, hk⟩ : ∃ k, x = 1 + 4782969 * k :=
      ⟨x / 4782969, by simpa [h1] using (Nat.mod_add_div x 4782969).symm⟩
    have hkPos : 0 < k := by clear * - hk hx; omega
    let a := 10 + 63700992 * k
    let y := 1 + 3359232 * k
    have ha81 : a % 81 = 10 := by dsimp [a]; omega
    have ha9 : a % 9 = 1 := by rw [← Nat.mod_mod_of_dvd a (by decide : 9 ∣ 81), ha81]
    have ha32 : a % 32 = 10 := by dsimp [a]; omega
    have haUnit := separatedPhaseTwoPrice hW (Or.inr (Or.inl ha32)) ha81
    have haPrice : W a < W b := by
      rw [haUnit]
      exact (show a < 32 * x - 4 by rw [hk]; clear * - a; dsimp [a]; omega).trans_le hbudget
    have hyPrice : 38 * y < W b :=
      (show 38 * y < 32 * x - 4 by rw [hk]; clear * - y hkPos; dsimp [y]; omega).trans_le hbudget
    have hR : shortcutStep^[18] (9 * a - 1) = 9 * x - 1 := by
      rw [hk]
      exact (separatedPhaseTwo_oneContacts k).2
    exact separatedPhaseTwoIntervalTransfer hp hW (show 0 < a by dsimp [a]; omega) ha9 haPrice
      (separatedPhaseTwo_oneContacts k).1 (show 0 < y by dsimp [y]; omega) hyPrice hR hbelow
  by_cases h17 : x % 4782969 = 4782952
  · obtain ⟨k, hk⟩ : ∃ k, x = 4782952 + 4782969 * k :=
      ⟨x / 4782969, by simpa [h17] using (Nat.mod_add_div x 4782969).symm⟩
    let a := 42467176 + 42467328 * k
    let y := 3981298 + 3981312 * k
    have ha81 : a % 81 = 10 := by dsimp [a]; omega
    have ha9 : a % 9 = 1 := by rw [← Nat.mod_mod_of_dvd a (by decide : 9 ∣ 81), ha81]
    have ha32 : a % 32 = 8 := by dsimp [a]; omega
    have haUnit := separatedPhaseTwoPrice hW (Or.inl ha32) ha81
    have haPrice : W a < W b := by
      rw [haUnit]
      exact (show a < 32 * x - 4 by rw [hk]; clear * - a; dsimp [a]; omega).trans_le hbudget
    have hyPrice : 38 * y < W b :=
      (show 38 * y < 32 * x - 4 by rw [hk]; clear * - y; dsimp [y]; omega).trans_le hbudget
    have hR : shortcutStep^[19] (9 * a - 1) = 9 * x - 1 := by
      rw [hk]
      exact (separatedPhaseTwo_minusSeventeenContacts k).2
    exact separatedPhaseTwoIntervalTransfer hp hW (show 0 < a by dsimp [a]; omega) ha9 haPrice
      (separatedPhaseTwo_minusSeventeenContacts k).1 (show 0 < y by dsimp [y]; omega) hyPrice hR hbelow
  obtain ⟨k, hk⟩ : ∃ k, x = 1755 + 4096 * k :=
    ⟨x / 4096, by simpa [hx] using (Nat.mod_add_div x 4096).symm⟩
  have h32 : x % 32 = 27 := by rw [← Nat.mod_mod_of_dvd x (by decide : 32 ∣ 4096), hx]
  have hprice : W x < W b := by
    rw [separatedPhaseTwoWeight hW (Or.inr (Or.inr (Or.inl h32))) h1 h17]
    exact (show x < 32 * x - 4 by omega).trans_le hbudget
  have hL : shortcutStep^[12] x = 938 + 2187 * k := by
    rw [hk, show 1755 + 4096 * k = 1755 + 2 ^ 12 * k by norm_num, shortcutIterate_add_pow,
      show shortcutStep^[12] 1755 = 938 by decide, show shortcutSlope 12 1755 = 2187 by decide]
  have hyPrice : 38 * (938 + 2187 * k) < W b :=
    (show 38 * (938 + 2187 * k) < 32 * x - 4 by rw [hk]; omega).trans_le hbudget
  exact separatedPhaseTwoIntervalTransfer hp hW (show 0 < x by omega) hx9 hprice hL
    (show 0 < 938 + 2187 * k by omega) hyPrice (show shortcutStep^[0] (9 * x - 1) = 9 * x - 1 by rfl) hbelow

private theorem separatedPhaseTwo_residue {C x : ℕ} (h32 : 32 ∣ C)
    (h : 2187 * x = 128 * C + 233) : x % 4096 = 1755 := by
  obtain ⟨k, rfl⟩ := h32
  have hm : Nat.ModEq 4096 (2187 * x) (2187 * 1755) := by
    change (2187 * x) % 4096 = (2187 * 1755) % 4096
    rw [h]
    omega
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 4096 2187) hm

private theorem separatedPhaseTwo_upperFirst {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {C z : ℕ} (hz : 0 < z) (hshape : 2187 * z + 323 = 1024 * C) :
    P (9 * (4 * z) - 1) ↔ P (4 * C - 1) := by
  let Y := 81 * z - 1
  have hlin : 27 * Y + 350 = 1024 * C := by dsimp only [Y]; omega
  let k := Y / 256
  have hform : Y = 6 + 2 ^ 8 * k := by dsimp [k]; omega
  have hT : shortcutStep^[8] Y = 4 * C - 1 := by
    rw [hform, shortcutIterate_add_pow, show shortcutStep^[8] 6 = 1 by decide,
      show shortcutSlope 8 6 = 27 by decide]
    rw [hform] at hlin
    norm_num at hlin
    omega
  have htwo : shortcutStep^[2] (9 * (4 * z) - 1) = Y := by
    have he := adaptive_odd_shift 2 (9 * z) (by positivity)
    norm_num at he
    rw [show 4 * (9 * z) = 9 * (4 * z) by ring,
      show 9 * (9 * z) - 1 = Y by dsimp only [Y]; congr 1; ring] at he
    exact he
  exact (separatedPhaseTwoLabel hp htwo).trans (separatedPhaseTwoLabel hp hT)

private theorem separatedPhaseTwo_joinSecond {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x : ℕ} (hx : x % 4096 = 1755) : P (8 * x - 1) ↔ P (9 * x - 1) := by
  have h4 : x % 4 = 3 := by rw [← Nat.mod_mod_of_dvd x (by decide : 4 ∣ 4096), hx]
  obtain ⟨t, ht⟩ : ∃ t, x = 3 + 4 * t := ⟨x / 4, by simpa [h4] using (Nat.mod_add_div x 4).symm⟩
  have hxPos : 0 < x := by omega
  have h3 : shortcutStep^[3] (8 * x - 1) = 27 * x - 1 := adaptive_odd_shift 3 x hxPos
  have hlow : shortcutStep^[2] (27 * x - 1) = 20 + 27 * t := by
    rw [ht, show 27 * (3 + 4 * t) - 1 = 2 ^ 2 * (20 + 27 * t) by norm_num; omega]
    exact shortcutFork_halvings 2 (20 + 27 * t)
  have hupp : shortcutStep^[2] (9 * x - 1) = 20 + 27 * t := by
    rw [ht, show 9 * (3 + 4 * t) - 1 = 26 + 2 ^ 2 * (9 * t) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[2] 26 = 20 by decide,
      show shortcutSlope 2 26 = 3 by decide]
    ring
  exact (separatedPhaseTwoLabel hp h3).trans
    ((separatedPhaseTwoLabel hp hlow).trans (separatedPhaseTwoLabel hp hupp).symm)

/-- The first separated helper at index two pays for an entire return whenever
its actual price is strictly below the original parent. Its second coordinate
may have either ternary reserve price. -/
theorem triplingAgreement_of_separatedPhaseTwoRecursiveAtPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d g u v x : ℕ} (hd : 6 ≤ d) (hg : 2 ≤ g)
    (hshape : 3 ^ (d + 2) * u = 1 + 2 ^ g * v)
    (hx : 2187 * x = 128 * (2 ^ (d - 1) * u) + 233) (hx9 : x % 9 = 1)
    (hprice : W (32 * x - 4) < W (2 ^ d * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let C := 2 ^ (d - 1) * u
  let z := 8 * x - 1
  let a := 32 * x - 4
  have hu : 0 < u := by
    by_contra! h
    simp [show u = 0 by omega] at hshape
    omega
  have hC32 : 32 ∣ C := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 5 ≤ d - 1 by omega)) u
  have hmod := separatedPhaseTwo_residue hC32 hx
  have hxPos : 0 < x := by clear * - hmod; omega
  have hz : 0 < z := by clear * - z hxPos; dsimp [z]; omega
  have ha : 0 < a := by clear * - a hxPos; dsimp [a]; omega
  have haShape : a = 4 * z := by clear * - a z hxPos; dsimp only [a, z]; omega
  have ha9 : a % 9 = 1 := by clear * - a hxPos hx9; dsimp only [a]; omega
  have hzShape : 2187 * z + 323 = 1024 * C := by
    change 2187 * x = 128 * C + 233 at hx
    dsimp only [z]
    omega
  have hleftPrice : 38 * u < W (2 ^ d * u) := by
    have hRank := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 (2 ^ d * u))
    exact (Nat.mul_lt_mul_of_pos_right ((show 38 < (2 : ℕ) ^ 6 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) hd)) hu).trans_le hRank
  have hLeft := (separatedPhaseTwoLabel hp (shortcutFork_halvings d u)).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hu hleftPrice)
  have hUpper := triplingUpperHalving_upperLabel hp hu hg (Or.inl rfl) hshape
  have hDonor := triplingTernaryInterval_basicUpperDonor hp (by omega : 3 ≤ d + 2) hg hu hshape
  have hDonor' : P (4 * C - 1) ↔ P v := by
    simpa only [show d + 2 - 3 = d - 1 by omega, C] using hDonor
  have hFirst : P (9 * a - 1) ↔ P (4 * C - 1) := by
    rw [haShape]
    exact separatedPhaseTwo_upperFirst hp hz hzShape
  have hLower : P a ↔ P z := by
    rw [haShape]
    exact separatedPhaseTwoLabel hp (shortcutFork_halvings 2 z)
  have hRawPrice : a ≤ W (2 ^ d * u) := ((extendedTriplingWeight_ge a).trans (hW.1 a)).trans hprice.le
  have hxSmall := triplingSeparatedPhaseTwo_secondCoordinate hp hW hmod hx9 hRawPrice hbelow
  have hright := hUpper.trans (hDonor'.symm.trans (hFirst.symm.trans
    ((hbelow a ha ha9 hprice).symm.trans (hLower.trans ((separatedPhaseTwo_joinSecond hp hmod).trans hxSmall)))))
  exact hLeft.trans hright.symm

def TriplingSeparatedPhaseTwoRecursiveCovered (b : ℕ) : Prop :=
  ∃ d g u v x : ℕ, 6 ≤ d ∧ 2 ≤ g ∧ b = 2 ^ d * u ∧ 3 ^ (d + 2) * u = 1 + 2 ^ g * v ∧
    2187 * x = 128 * (2 ^ (d - 1) * u) + 233 ∧ x % 9 = 1 ∧
    (32 * x - 4) % 4782969 ≠ 1 ∧ (32 * x - 4) % 4782969 ≠ 4782952

theorem triplingAgreement_of_separatedPhaseTwoRecursiveCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingSeparatedPhaseTwoRecursiveCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, g, u, v, x, hd, hg, rfl, hshape, hx, hx9, h1, h17⟩ := h
  let C := 2 ^ (d - 1) * u
  have hscale : 2 ^ d * u = 2 * C := by
    calc
      2 ^ d * u = 2 ^ (d - 1 + 1) * u := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
      _ = 2 * C := by rw [pow_succ]; dsimp only [C]; ring
  have ha32 : (32 * x - 4) % 32 = 28 := by omega
  have hWeight := separatedPhaseTwoWeight hW (Or.inr (Or.inr (Or.inr ha32))) h1 h17
  have hRank := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 (2 ^ d * u))
  have hprice : W (32 * x - 4) < W (2 ^ d * u) := by
    rw [hWeight]
    apply lt_of_lt_of_le _ hRank
    rw [hscale]
    change 2187 * x = 128 * C + 233 at hx
    omega
  exact triplingAgreement_of_separatedPhaseTwoRecursiveAtPrice hp hW hd hg hshape hx hx9 hprice hbelow

theorem triplingSeparatedPhaseTwoCoordinate_of_residue {C : ℕ} (hC : C % 19683 = 1553) :
    ∃ x : ℕ, 2187 * x = 128 * C + 233 ∧ x % 9 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, C = 1553 + 19683 * k :=
    ⟨C / 19683, by simpa [hC] using (Nat.mod_add_div C 19683).symm⟩
  refine ⟨91 + 1152 * k, ?_, by omega⟩
  rw [hk]
  omega

#print axioms triplingSeparatedPhaseTwo_secondCoordinate
#print axioms triplingAgreement_of_separatedPhaseTwoRecursiveAtPrice
#print axioms triplingAgreement_of_separatedPhaseTwoRecursiveCovered
#print axioms triplingSeparatedPhaseTwoCoordinate_of_residue

end CollatzConjecture
