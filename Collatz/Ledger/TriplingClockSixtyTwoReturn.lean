import Collatz.Ledger.TriplingClockSixtyFourReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

private theorem clock62Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def clock62AdjacentPath : List EarlySignedStep :=
  [⟨26325, 7, 0, 4, false, 1, 7, true⟩, ⟨52569, 8, 0, 4, false, 2, 3, true⟩]

private theorem clock62AdjacentChecked :
    earlySignedCheck ⟨2 ^ 27 * 137, 2 ^ 27 * 486⟩ ⟨137, 486⟩
      0 (8, 1) ⟨46, 162⟩ clock62AdjacentPath = true := by decide

private def clock63AdjacentPath : List EarlySignedStep :=
  [⟨81, 2, 0, 4, false, 0, 0, true⟩]

private theorem clock63AdjacentChecked :
    earlySignedCheck ⟨2 ^ 27, 2 ^ 27 * 54⟩ ⟨1, 54⟩
      0 (2, 1) ⟨1, 36⟩ clock63AdjacentPath = true := by decide

/-- The two guarded rational predecessors join the scaled lower cofactor to
the clock-62 upper one for the entire forced ternary progression. -/
theorem triplingClock62_adjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 486 = 137) (hraw : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 1) / 3) ↔ P v := by
  let k := v / 486
  have hv : v = 137 + 486 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hl : (v + 1) / 3 = 46 + 162 * k := by rw [hv]; omega
  have hcost : (⟨2 ^ 27 * 137, 2 ^ 27 * 486⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 27 * 137 + (2 ^ 27 * 486) * k ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcore := earlySignedCheck_sound hp hW clock62AdjacentChecked k hcost hbelow
  change P (46 + 162 * k) ↔ P (137 + 486 * k) at hcore
  rwa [← hl, ← hv] at hcore

/-- A single paid comparison at the scaled clock-62 landing handles the
clock-63 cofactor, after doubling it in the clock-62 replay. -/
theorem triplingClock63_adjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 54 = 1) (hraw : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((2 * v + 1) / 3) ↔ P v := by
  let k := v / 54
  have hv : v = 1 + 54 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hl : (2 * v + 1) / 3 = 1 + 36 * k := by rw [hv]; omega
  have hcost : (⟨2 ^ 27, 2 ^ 27 * 54⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 27 + (2 ^ 27 * 54) * k ≤ b
    rw [show (2 : ℕ) ^ 27 + (2 ^ 27 * 54) * k = 2 ^ 27 * v by rw [hv]; ring]
    exact hraw
  have hcore := earlySignedCheck_sound hp hW clock63AdjacentChecked k hcost hbelow
  change P (1 + 36 * k) ↔ P (1 + 54 * k) at hcore
  rwa [← hl, ← hv] at hcore

private theorem clock62Residue {g D u v m r : ℕ} (hD : m ≤ D)
    (hseed : (1 + 2 ^ g * r) % 3 ^ m = 0) (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    Nat.ModEq (3 ^ m) v r := by
  have hd : (3 : ℕ) ^ m ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hm : Nat.ModEq (3 ^ m) (1 + 2 ^ g * v) (1 + 2 ^ g * r) := by
    change (1 + 2 ^ g * v) % 3 ^ m = (1 + 2 ^ g * r) % 3 ^ m
    rw [← hshape, Nat.mod_eq_zero_of_dvd hd, hseed]
  exact (Nat.ModEq.add_left_cancel' 1 hm).cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left m).pow_right g)

private theorem clock62Price {d D u v g : ℕ} (hg : 62 ≤ g) (hmax : D ≤ 42)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    2 ^ 27 * v ≤ 2 ^ d * u := by
  have hpow : (3 : ℕ) ^ D ≤ 2 ^ (D + 25) := by
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (42 - D)) _ (by positivity)
    calc
      _ ≤ 3 ^ D * 3 ^ (42 - D) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ 42 := by rw [← pow_add, Nat.add_sub_of_le hmax]
      _ ≤ 2 ^ 67 := by decide
      _ = _ := by rw [← pow_add, show D + 25 + (42 - D) = 67 by omega]
  have hcoef : (3 : ℕ) ^ D * 2 ^ 27 ≤ 2 ^ (d + g) := calc
    _ ≤ 2 ^ (D + 25) * 2 ^ 27 := Nat.mul_le_mul_right _ hpow
    _ = 2 ^ (D + 25 + 27) := by rw [pow_add (2 : ℕ) (D + 25) 27]
    _ ≤ 2 ^ (d + g) := Nat.pow_le_pow_right (by decide) (by omega)
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + g) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right _ hcoef).trans (Nat.le_add_left _ _)

private theorem clock62Positive {D u v g : ℕ} (hshape : 3 ^ D * u = 1 + 2 ^ g * v) : 0 < u := by
  apply Nat.pos_of_ne_zero
  intro hu
  rw [hu, mul_zero] at hshape
  exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ g * v by positivity)) hshape

private theorem clock62ScaledLanding {M x v m : ℕ} {a : ℤ} (hm : 1 ≤ m)
    (hM : M = 3 ^ m) (hx : (M : ℤ) * (x : ℤ) = a + 2 ^ (62 + 0 : ℕ) * (v : ℤ))
    (hland : (shortcutRationalNumeratorStep M)^[62] a = (3 : ℤ) ^ (m - 1))
    (hodds : shortcutRationalOddCount M 62 a = m - 1) :
    shortcutStep^[62] x = (v + 1) / 3 := by
  have hM' : (3 : ℤ) ^ m = (M : ℤ) := by exact_mod_cast hM.symm
  have hmod : (M : ℤ) % 2 = 1 := by
    rw [← hM']
    exact Int.odd_iff.mp ((by decide : Odd (3 : ℤ)).pow)
  have hlift := shortcutRational_lift_numerator hmod hx hland hodds
  have hscale : (3 : ℤ) ^ (m - 1) * (3 * (shortcutStep^[62] x : ℤ)) =
      (3 : ℤ) ^ (m - 1) * ((v : ℤ) + 1) := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm, hM', hlift, pow_zero, one_mul]
    ring
  have heq : 3 * shortcutStep^[62] x = v + 1 := by
    exact_mod_cast (mul_left_cancel₀ (by positivity : (3 : ℤ) ^ (m - 1) ≠ 0) hscale)
  rw [← heq, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

private theorem clock62DropLanding {m e D u v : ℕ} (hm : m = 24 ∨ m = 25)
    (hD : D = e + 2 + m) (hshape : 3 ^ D * u = 1 + 2 ^ 62 * v) :
    shortcutStep^[62] (3 ^ (e + 2) * u - 1) = (v + 1) / 3 := by
  let M := (3 : ℕ) ^ m
  let x := (3 : ℕ) ^ (e + 2) * u - 1
  have hpos : 1 ≤ (3 : ℕ) ^ (e + 2) * u := Nat.succ_le_of_lt (by have := clock62Positive hshape; positivity)
  have hcast : (x : ℤ) = (3 : ℤ) ^ (e + 2) * (u : ℤ) - 1 := by
    dsimp only [x]
    simp only [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hs : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (62 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  have hx : (M : ℤ) * (x : ℤ) = 1 - (M : ℤ) + 2 ^ (62 + 0 : ℕ) * (v : ℤ) := by
    rw [hcast, mul_sub, mul_one, ← mul_assoc, show (M : ℤ) * (3 : ℤ) ^ (e + 2) = 3 ^ D by
      dsimp [M]; rw [← pow_add, Nat.add_comm m (e + 2), ← hD]]
    rw [hs]
    ring
  apply clock62ScaledLanding (show 1 ≤ m by omega) (rfl : M = 3 ^ m) hx
  · rcases hm with rfl | rfl <;> decide
  · rcases hm with rfl | rfl <;> decide

private theorem clock62LowerLabel {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 62 * v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P ((v + 1) / 3) := by
  have hleft := clock62Label hp (shortcutFork_halvings d u)
  rcases hguard with hd | ⟨rfl, rfl⟩
  · let e := d - 24
    let c := 2 ^ e * u
    have he : e + 24 = d := by dsimp [e]; omega
    have hbudget : W c < W (2 ^ d * u) := triplingCofactor_budget_of_largeDrop
      (show 2 ^ d * u = 2 ^ (e + 24) * u by rw [he]) rfl (clock62Positive hshape) (by decide)
      (hW.2.1 c) ((extendedTriplingWeight_ge _).trans (hW.1 _))
    have hm := (show Nat.ModEq 9 (2 ^ 24) 1 by decide).mul_right c
    have hn : 2 ^ 24 * c = 2 ^ d * u := by
      dsimp only [c]
      rw [← mul_assoc, ← pow_add, Nat.add_comm 24 e, he]
    rw [hn, one_mul] at hm
    change (2 ^ d * u) % 9 = c % 9 at hm
    have hu := clock62Positive hshape
    have hpaid := hbelow c (by dsimp [c]; positivity) (hm.symm.trans hadm) hbudget
    have hnorm := (triplingCofactor_normalized hp (d := e) rfl hu).mp hpaid
    have hland : shortcutStep^[62] (3 ^ (e + 2) * u - 1) = (v + 1) / 3 := by
      rcases hphase with h | h
      · exact clock62DropLanding (m := 24) (Or.inl rfl) (by omega) hshape
      · exact clock62DropLanding (m := 25) (Or.inr rfl) (by omega) hshape
    exact hleft.trans (hnorm.trans (clock62Label hp hland))
  · have hx : ((3 : ℕ) ^ 26 : ℤ) * (u : ℤ) = 1 + 2 ^ (62 + 0 : ℕ) * (v : ℤ) := by
      exact_mod_cast hshape
    have hland := clock62ScaledLanding (m := 26) (by decide) rfl hx
      (by decide : (shortcutRationalNumeratorStep ((3 : ℕ) ^ 26 : ℤ))^[62] 1 = 3 ^ (26 - 1 : ℕ))
      (by decide : shortcutRationalOddCount ((3 : ℕ) ^ 26 : ℤ) 62 1 = 26 - 1)
    exact hleft.trans (clock62Label hp hland)

theorem triplingAgreement_of_clockSixtyTwoReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 62 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hr := clock62Residue (m := 5) (r := 137) (by omega) (by decide) hshape
  have hOdd : Nat.ModEq 2 v 137 := Nat.odd_iff.mp hv
  have hres : v % 486 = 137 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 (3 ^ 5))).mp ⟨hOdd, hr⟩
  have hl := clock62LowerLabel hp hW hguard hphase hshape hadm hbelow
  have hmid := triplingClock62_adjacent hp hW hres (clock62Price (by decide) hmax hphase hshape) hbelow
  have ht := triplingUpperHalving_upperLabel hp (clock62Positive hshape) (by decide) hphase hshape
  exact hl.trans (hmid.trans ht.symm)

theorem triplingAgreement_of_clockSixtyThreeReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 63 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hr := clock62Residue (m := 3) (r := 1) (by omega) (by decide) hshape
  have hOdd : Nat.ModEq 2 v 1 := Nat.odd_iff.mp hv
  have hres : v % 54 = 1 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 (3 ^ 3))).mp ⟨hOdd, hr⟩
  have hs : 3 ^ D * u = 1 + 2 ^ 62 * (2 * v) := by
    rw [hshape, show (2 : ℕ) ^ 63 = 2 ^ 62 * 2 by decide, mul_assoc]
  have hl := clock62LowerLabel hp hW hguard hphase hs hadm hbelow
  have hmid := triplingClock63_adjacent hp hW hres (clock62Price (by decide) hmax hphase hshape) hbelow
  have ht := triplingUpperHalving_upperLabel hp (clock62Positive hshape) (by decide) hphase hshape
  exact hl.trans (hmid.trans ht.symm)

#print axioms triplingClock62_adjacent
#print axioms triplingClock63_adjacent
#print axioms triplingAgreement_of_clockSixtyTwoReturn
#print axioms triplingAgreement_of_clockSixtyThreeReturn

end CollatzConjecture
