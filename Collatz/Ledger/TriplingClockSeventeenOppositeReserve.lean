import Collatz.Ledger.TriplingClockSeventeenInterval

namespace CollatzConjecture

open Function

private theorem clockSeventeenReserveLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i a x : ℕ} (h : shortcutStep^[i] a = x) : P a ↔ P x := by
  subst x
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clockSeventeenReserve_unit {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {a : ℕ} (h32 : a % 32 = 8 ∨ a % 32 = 10) (h81 : a % 81 = 10) : W a = a := by
  have avoid {m n r : ℕ} (hm : n ∣ m) (hr : a % n ≠ r % n) : a % m ≠ r := by
    intro he
    apply hr
    rw [← he, Nat.mod_mod_of_dvd a hm]
  have h2 : a % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd a (by decide : 2 ∣ 32)]
    omega
  have hbase : extendedTriplingWeight a = a := by
    simp only [extendedTriplingWeight, avoid (m := 8192) (n := 2) (r := 2031) (by decide) (by omega),
      avoid (m := 16) (n := 2) (r := 1) (by decide) (by omega),
      avoid (m := 4782969) (n := 81) (r := 1) (by decide) (by omega),
      avoid (m := 4782969) (n := 81) (r := 4782952) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627759) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627768) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627775) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 0) (by decide) (by omega), ite_false, one_mul]
  refine le_antisymm (hW.2.2 a hbase (Or.inl ?_) ?_) ((extendedTriplingWeight_ge a).trans (hW.1 a))
  · exact avoid (n := 2) (by decide) (by omega)
  · exact avoid (n := 2) (by decide) (by omega)

private theorem clockSeventeenReserve_oneContacts (j : ℕ) :
    shortcutStep^[5] (10 + 63700992 * j) = 1 + 5971968 * j ∧
    shortcutStep^[18] (9 * (10 + 63700992 * j) - 1) = 9 * (1 + 4782969 * j) - 1 := by
  constructor
  · rw [show 10 + 63700992 * j = 10 + 2 ^ 5 * (1990656 * j) by norm_num; ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 10 = 1 by decide,
      show shortcutSlope 5 10 = 3 by decide]
    ring
  · rw [show 9 * (10 + 63700992 * j) - 1 = 89 + 2 ^ 18 * (2187 * j) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[18] 89 = 8 by decide,
      show shortcutSlope 18 89 = 19683 by decide]
    omega

private theorem clockSeventeenReserve_minusSeventeenContacts (j : ℕ) :
    shortcutStep^[3] (42467176 + 42467328 * j) = 5308397 + 5308416 * j ∧
    shortcutStep^[19] (9 * (42467176 + 42467328 * j) - 1) = 9 * (4782952 + 4782969 * j) - 1 := by
  constructor
  · rw [show 42467176 + 42467328 * j = 2 ^ 3 * (5308397 + 5308416 * j) by norm_num; ring]
    exact shortcutFork_halvings 3 (5308397 + 5308416 * j)
  · rw [show 9 * (42467176 + 42467328 * j) - 1 = 382204583 + 2 ^ 19 * (729 * j) by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[19] 382204583 = 43046567 by decide,
      show shortcutSlope 19 382204583 = 59049 by decide]
    omega

/-- The upper arm of the first ternary reserve fits inside an outer allowance of `48c`. -/
theorem triplingClockSeventeen_reserveOneUpperLabel {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (hc : c % 4782969 = 1) (hbudget : 48 * c ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * c - 1) ↔ P 1 := by
  let j := c / 4782969
  have hform : c = 1 + 4782969 * j := by simpa [j, hc] using (Nat.mod_add_div c 4782969).symm
  let a := 10 + 63700992 * j
  let z := 1 + 5971968 * j
  have haPos : 0 < a := by dsimp [a]; omega
  have ha32 : a % 32 = 10 := by dsimp [a]; omega
  have ha81 : a % 81 = 10 := by dsimp [a]; omega
  have ha9 : a % 9 = 1 := by rw [← Nat.mod_mod_of_dvd a (by decide : 9 ∣ 81), ha81]
  have haLight := clockSeventeenReserve_unit hW (Or.inr ha32) ha81
  have haPrice : W a < W b := by
    rw [haLight]
    exact (show a < 48 * c by rw [hform]; dsimp [a]; omega).trans_le hbudget
  have hzPrice : 38 * z < W b :=
    (show 38 * z < 48 * c by rw [hform]; dsimp [z]; omega).trans_le hbudget
  have haLabel := hbelow a haPos ha9 haPrice
  have hsmall := TriplingInitialInterval38.initial_interval hp hW hbelow (show 0 < z by dsimp [z]; omega) hzPrice
  have hcontacts := clockSeventeenReserve_oneContacts j
  have hright : P (9 * a - 1) ↔ P (9 * c - 1) := by
    rw [hform]
    exact clockSeventeenReserveLabel hp hcontacts.2
  exact hright.symm.trans (haLabel.symm.trans ((clockSeventeenReserveLabel hp hcontacts.1).trans hsmall))

/-- The upper arm of the second ternary reserve fits inside an outer allowance of `43c`. -/
theorem triplingClockSeventeen_reserveMinusSeventeenUpperLabel {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (hc : c % 4782969 = 4782952) (hbudget : 43 * c ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * c - 1) ↔ P 1 := by
  let j := c / 4782969
  have hform : c = 4782952 + 4782969 * j := by simpa [j, hc] using (Nat.mod_add_div c 4782969).symm
  let a := 42467176 + 42467328 * j
  let z := 5308397 + 5308416 * j
  have haPos : 0 < a := by dsimp [a]; omega
  have ha32 : a % 32 = 8 := by dsimp [a]; omega
  have ha81 : a % 81 = 10 := by dsimp [a]; omega
  have ha9 : a % 9 = 1 := by rw [← Nat.mod_mod_of_dvd a (by decide : 9 ∣ 81), ha81]
  have haLight := clockSeventeenReserve_unit hW (Or.inl ha32) ha81
  have haPrice : W a < W b := by
    rw [haLight]
    exact (show a < 43 * c by rw [hform]; dsimp [a]; omega).trans_le hbudget
  have hzPrice : 38 * z < W b :=
    (show 38 * z < 43 * c by rw [hform]; dsimp [z]; omega).trans_le hbudget
  have haLabel := hbelow a haPos ha9 haPrice
  have hsmall := TriplingInitialInterval38.initial_interval hp hW hbelow (show 0 < z by dsimp [z]; omega) hzPrice
  have hcontacts := clockSeventeenReserve_minusSeventeenContacts j
  have hright : P (9 * a - 1) ↔ P (9 * c - 1) := by
    rw [hform]
    exact clockSeventeenReserveLabel hp hcontacts.2
  exact hright.symm.trans (haLabel.symm.trans ((clockSeventeenReserveLabel hp hcontacts.1).trans hsmall))

private theorem clockSeventeenOppositeTransfer {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d u v : ℕ} (hd : 6 ≤ d) (hu : 0 < u) (hv : Odd v)
    (hshape : 3 ^ (d + 3) * u = 1 + 2 ^ 17 * v)
    (hupper : P (9 * (2 ^ (d - 6) * u) - 1) ↔ P 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let c := 2 ^ (d - 6) * u
  have hc : 0 < c := Nat.mul_pos (by positivity) hu
  have hRank := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 (2 ^ d * u))
  have hshape' : 3 ^ (d - 4 + 7) * u = 1 + 2 ^ 17 * v := by
    rw [show d - 4 + 7 = d + 3 by omega]
    exact hshape
  have hdonor := triplingClockSeventeen_donorLabel hp hu hv hshape'
  have hdonorScale : 2 ^ (d - 4) * u = 4 * c := by
    rw [show d - 4 = d - 6 + 2 by omega, pow_add]
    norm_num [c]
    ring
  have hdonorForm := congrArg (fun x : ℕ => x - 1) hdonorScale
  rw [hdonorForm] at hdonor
  have hshort : P (4 * c - 1) ↔ P (9 * c - 1) :=
    clockSeventeenReserveLabel hp (adaptive_odd_shift 2 c hc)
  have huBudget : 38 * u < W (2 ^ d * u) :=
    (Nat.mul_lt_mul_of_pos_right ((show 38 < (2 : ℕ) ^ 6 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) hd)) hu).trans_le hRank
  have hleft := (clockSeventeenReserveLabel hp (shortcutFork_halvings d u)).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hu huBudget)
  have hright := (triplingUpperHalving_upperLabel hp hu (by decide) (Or.inr rfl) hshape).trans
    (hdonor.symm.trans (hshort.trans hupper))
  exact hleft.trans hright.symm

private theorem clockSeventeenSameCofactorScale {d u : ℕ} (hd : 6 ≤ d) :
    2 ^ d * u = 64 * (2 ^ (d - 6) * u) := by
  calc
    2 ^ d * u = 2 ^ (d - 6 + 6) * u := by rw [Nat.sub_add_cancel hd]
    _ = 64 * (2 ^ (d - 6) * u) := by rw [pow_add]; norm_num; ring

/-- The whole opposite-phase ternary reserve at clock 17 has a substitution
for the charged intermediate `b/64`. -/
theorem triplingAgreement_of_clockSeventeenOppositeReserve {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d u v : ℕ} (hd : 6 ≤ d) (hu : 0 < u) (hv : Odd v)
    (hshape : 3 ^ (d + 3) * u = 1 + 2 ^ 17 * v)
    (hreserve : (2 ^ (d - 6) * u) % 4782969 = 1 ∨ (2 ^ (d - 6) * u) % 4782969 = 4782952)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let c := 2 ^ (d - 6) * u
  have hScale : 2 ^ d * u = 64 * c := clockSeventeenSameCofactorScale hd
  have hRank := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 (2 ^ d * u))
  have hCbudget : 64 * c ≤ W (2 ^ d * u) := by rw [← hScale]; exact hRank
  apply clockSeventeenOppositeTransfer hp hW hd hu hv hshape ?_ hbelow
  rcases hreserve with h | h
  · exact triplingClockSeventeen_reserveOneUpperLabel hp hW h
      ((Nat.mul_le_mul_right c (by decide : 48 ≤ 64)).trans hCbudget) hbelow
  · exact triplingClockSeventeen_reserveMinusSeventeenUpperLabel hp hW h
      ((Nat.mul_le_mul_right c (by decide : 43 ≤ 64)).trans hCbudget) hbelow

private theorem clockSeventeenDescendant_mod32 {d u v : ℕ} (hd : 6 ≤ d)
    (hshape : 3 ^ (d + 3) * u = 1 + 2 ^ 17 * v) :
    (2 ^ (d - 6) * u) % 32 = 0 ∨ (2 ^ (d - 6) * u) % 32 = 11 ∨
      (2 ^ (d - 6) * u) % 32 = 18 ∨ (2 ^ (d - 6) * u) % 32 = 12 ∨
      (2 ^ (d - 6) * u) % 32 = 8 ∨ (2 ^ (d - 6) * u) % 32 = 16 := by
  by_cases hearly : d ≤ 10
  · let seed := 3 ^ ((7 * (d + 3)) % 8)
    have hu32 : Nat.ModEq 32 (3 ^ (d + 3) * u) 1 := by
      rw [hshape]
      change (1 + 131072 * v) % 32 = 1
      omega
    have hseed : Nat.ModEq 32 (3 ^ (d + 3) * seed) 1 := by
      dsimp only [seed]
      interval_cases d <;> decide
    have hcop := (by decide : Nat.Coprime 32 3).pow_right (d + 3)
    have hcv := (Nat.ModEq.cancel_left_of_coprime hcop (hu32.trans hseed.symm)).mul_left (2 ^ (d - 6))
    change (2 ^ (d - 6) * u) % 32 = (2 ^ (d - 6) * seed) % 32 at hcv
    simp only [hcv, seed]
    interval_cases d <;> decide
  · left
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 5 ≤ d - 6 by omega)) u

private theorem clockSeventeenDescendant_unit {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d u v c : ℕ} (hd : 6 ≤ d) (hd' : d < 40) (hu : Odd u)
    (hshape : 3 ^ (d + 3) * u = 1 + 2 ^ 17 * v) (hc : c = 2 ^ (d - 6) * u)
    (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) : W c = c := by
  have h32 := clockSeventeenDescendant_mod32 hd hshape
  rw [← hc] at h32
  have avoid {m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) : c % m ≠ r := by
    intro he
    apply hr
    rw [← he, Nat.mod_mod_of_dvd c hm]
  let h := d - 6
  have hmod : c % 2 ^ (h + 1) = 2 ^ h := by
    obtain ⟨j, hj⟩ := hu
    have hform : c = 2 ^ h + 2 ^ (h + 1) * j := by
      change c = 2 ^ (d - 6) + 2 ^ (d - 6 + 1) * j
      rw [hc, hj, pow_succ]
      ring
    have hp : (2 : ℕ) ^ h < 2 ^ (h + 1) := by
      rw [pow_succ]
      have : 0 < (2 : ℕ) ^ h := by positivity
      omega
    rw [hform, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _), add_zero,
      Nat.mod_mod, Nat.mod_eq_of_lt hp]
  have hzero : c % 1099511627776 ≠ 0 := by
    have hdvd : 2 ^ (h + 1) ∣ (1099511627776 : ℕ) :=
      pow_dvd_pow 2 (show h + 1 ≤ 40 by dsimp [h]; omega)
    exact avoid hdvd (by rw [hmod, Nat.zero_mod]; positivity)
  have h16 : c % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 16 ∣ 32)]
    omega
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 32)]
    omega
  have hbase : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h16, h1, h17, hzero,
      avoid (m := 8192) (n := 32) (r := 2031) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627759) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627768) (by decide) (by omega),
      avoid (m := 1099511627776) (n := 32) (r := 1099511627775) (by decide) (by omega), ite_false, one_mul]
  exact le_antisymm (hW.2.2 c hbase (Or.inl h4) (avoid (n := 32) (by decide) (by omega)))
    ((extendedTriplingWeight_ge c).trans (hW.1 c))

/-- At clock 17, the entire phase `D=d+3` is covered once the depth-six drop
is available. The two exceptional intermediate prices have alternate interval donors. -/
theorem triplingAgreement_of_clockSeventeenOppositePhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d u v : ℕ} (hd : 6 ≤ d) (hd' : d < 40) (hu : Odd u) (hv : Odd v)
    (hb9 : (2 ^ d * u) % 9 = 1) (hshape : 3 ^ (d + 3) * u = 1 + 2 ^ 17 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have huPos : 0 < u := by have h := Nat.odd_iff.mp hu; omega
  let c := 2 ^ (d - 6) * u
  have hc : 0 < c := Nat.mul_pos (by positivity) huPos
  by_cases hreserve : c % 4782969 = 1 ∨ c % 4782969 = 4782952
  · exact triplingAgreement_of_clockSeventeenOppositeReserve hp hW hd huPos hv hshape hreserve hbelow
  have hcUnit := clockSeventeenDescendant_unit hW hd hd' hu hshape (c := c) rfl
    (fun h => hreserve (Or.inl h)) (fun h => hreserve (Or.inr h))
  have hScale : 2 ^ d * u = 64 * c := clockSeventeenSameCofactorScale hd
  have hc9 : c % 9 = 1 := by rw [hScale] at hb9; omega
  have hRank := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 (2 ^ d * u))
  have hBudget : 64 * c ≤ W (2 ^ d * u) := by rw [← hScale]; exact hRank
  have hPay : P c ↔ P (9 * c - 1) := hbelow c hc hc9 (by
    rw [hcUnit]
    exact (show c < 64 * c by omega).trans_le hBudget)
  have hInterval : P c ↔ P 1 := TriplingInitialInterval38.initial_interval hp hW hbelow hc
    ((show 38 * c < 64 * c by omega).trans_le hBudget)
  exact clockSeventeenOppositeTransfer hp hW hd huPos hv hshape (hPay.symm.trans hInterval) hbelow

def TriplingClockSeventeenOppositeReserveCovered (b : ℕ) : Prop :=
  ∃ d u v : ℕ, 6 ≤ d ∧ b = 2 ^ d * u ∧ 0 < u ∧ Odd v ∧
    3 ^ (d + 3) * u = 1 + 2 ^ 17 * v ∧
    ((2 ^ (d - 6) * u) % 4782969 = 1 ∨ (2 ^ (d - 6) * u) % 4782969 = 4782952)

theorem triplingAgreement_of_clockSeventeenOppositeReserveCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockSeventeenOppositeReserveCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, v, hd, rfl, hu, hv, hshape, hreserve⟩ := h
  exact triplingAgreement_of_clockSeventeenOppositeReserve hp hW hd hu hv hshape hreserve hbelow

/-- Both phases are covered at depths at least 20. The opposite phase is also
covered below that threshold whenever the depth-six drop is available. -/
def TriplingClockSeventeenUniformCovered (b : ℕ) : Prop :=
  ∃ d D u v : ℕ, 6 ≤ d ∧ d < 40 ∧ b = 2 ^ d * u ∧ Odd u ∧ Odd v ∧
    3 ^ D * u = 1 + 2 ^ 17 * v ∧ ((20 ≤ d ∧ D = d + 2) ∨ D = d + 3)

theorem triplingAgreement_of_clockSeventeenUniformCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb9 : b % 9 = 1) (h : TriplingClockSeventeenUniformCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, v, hd, hd', rfl, hu, hv, hshape, hphase⟩ := h
  rcases hphase with ⟨h20, rfl⟩ | rfl
  · have huPos : 0 < u := by have hOdd := Nat.odd_iff.mp hu; omega
    exact triplingAgreement_of_clockSeventeenDeepInterval hp hW h20 rfl hb9 huPos hv hshape hbelow
  · exact triplingAgreement_of_clockSeventeenOppositePhase hp hW hd hd' hu hv hb9 hshape hbelow

#print axioms triplingClockSeventeen_reserveOneUpperLabel
#print axioms triplingClockSeventeen_reserveMinusSeventeenUpperLabel
#print axioms triplingAgreement_of_clockSeventeenOppositeReserve
#print axioms triplingAgreement_of_clockSeventeenOppositePhase
#print axioms triplingAgreement_of_clockSeventeenOppositeReserveCovered
#print axioms triplingAgreement_of_clockSeventeenUniformCovered

end CollatzConjecture
