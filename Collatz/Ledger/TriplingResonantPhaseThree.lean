import Collatz.Ledger.TriplingUpperHalvingReturn
import Collatz.Ledger.TriplingSignedThreeBasin

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 600

private theorem resonantPhaseThreeLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x z n : ℕ} (h : shortcutStep^[n] x = z) : P x ↔ P z := by
  subst z
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The two arms of a phase-three resonant start become those of one
strictly smaller admissible helper. -/
theorem triplingResonantPhaseThree_labels {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {d : ℕ} (hd : d = 0 ∨ d = 1) (t : ℕ) :
    let b := 2 ^ d * (3 + 32 * t)
    let c := 1 + 9 * t
    (P b ↔ P c) ∧ (P (9 * b - 1) ↔ P (9 * c - 1)) := by
  have hV : 3 ^ 3 * (3 + 32 * t) = 1 + 2 ^ 4 * (5 + 54 * t) := by ring
  have hphase : 3 = d + 2 ∨ 3 = d + 3 := by omega
  have hu : 0 < 3 + 32 * t := by positivity
  have huLabel := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 4) hphase hV
  have hlow : shortcutStep^[5] (3 + 32 * t) = 1 + 9 * t := by
    change shortcutStep^[5] (3 + 2 ^ 5 * t) = 1 + 9 * t
    rw [shortcutIterate_add_pow, show shortcutStep^[5] 3 = 1 by decide, show shortcutSlope 5 3 = 9 by decide]
  have hv : shortcutStep (5 + 54 * t) = 9 * (1 + 9 * t) - 1 := by
    have h : shortcutStep^[1] (5 + 2 ^ 1 * (27 * t)) = 8 + 3 * (27 * t) := by
      rw [shortcutIterate_add_pow, show shortcutStep^[1] 5 = 8 by decide, show shortcutSlope 1 5 = 3 by decide]
    rw [iterate_one, show 5 + 2 ^ 1 * (27 * t) = 5 + 54 * t by ring] at h
    omega
  exact ⟨(resonantPhaseThreeLabel hp (shortcutFork_halvings d (3 + 32 * t))).trans
      (resonantPhaseThreeLabel hp hlow),
    huLabel.trans ((hp _).trans (by rw [hv]))⟩

/-- The phase-three comparison uses a single helper whenever its rank fits. -/
theorem triplingAgreement_of_resonantPhaseThreeWithPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {d t : ℕ} (hd : d = 0 ∨ d = 1)
    (hprice : W (1 + 9 * t) < W (2 ^ d * (3 + 32 * t)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * (3 + 32 * t))) :
    P (2 ^ d * (3 + 32 * t)) ↔ P (9 * (2 ^ d * (3 + 32 * t)) - 1) := by
  obtain ⟨hl, hr⟩ := triplingResonantPhaseThree_labels hp hd t
  exact hl.trans ((hbelow _ (by positivity) (by omega) hprice).trans hr.symm)

private theorem phaseThreePositivePair (n q : ℕ) :
    shortcutStep^[2] (1 + 2 ^ (n + 2) * q) = 1 + 2 ^ n * (3 * q) := by
  rw [show (1 + 2 ^ (n + 2) * q : ℕ) = 1 + 2 ^ 2 * (2 ^ n * q) by rw [pow_add]; ring,
    shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
  ring

private theorem phaseThreeHalving {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (h x : ℕ) : P (2 ^ h * x) ↔ P x :=
  resonantPhaseThreeLabel hp (shortcutFork_halvings h x)

private theorem phaseThreeShortenOne {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    (P (1 + 2 ^ (n + 2) * q) ↔ P (1 + 2 ^ n * (3 * q))) ∧
    (P (9 * (1 + 2 ^ (n + 2) * q) - 1) ↔ P (9 * (1 + 2 ^ n * (3 * q)) - 1)) := by
  refine ⟨resonantPhaseThreeLabel hp (phaseThreePositivePair n q), ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn'
  · have h₁ : 9 * (1 + 2 ^ (2 + 2) * q) - 1 = 2 ^ 3 * (1 + 18 * q) := by omega
    have h₂ : 9 * (1 + 2 ^ 2 * (3 * q)) - 1 = 2 ^ 2 * (2 + 27 * q) := by omega
    have hT : shortcutStep (1 + 18 * q) = 2 + 27 * q := by
      have h : shortcutStep^[1] (1 + 2 ^ 1 * (9 * q)) = 2 + 3 * (9 * q) := by
        rw [shortcutIterate_add_pow, show shortcutStep^[1] 1 = 2 by decide, show shortcutSlope 1 1 = 3 by decide]
      rw [iterate_one, show (1 + 2 ^ 1 * (9 * q) : ℕ) = 1 + 18 * q by ring,
        show (2 + 3 * (9 * q) : ℕ) = 2 + 27 * q by ring] at h
      exact h
    rw [h₁, h₂]
    exact (phaseThreeHalving hp 3 _).trans (((hp _).trans (by rw [hT])).trans
      (phaseThreeHalving hp 2 _).symm)
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    let m := (2 : ℕ) ^ r * q
    have h₁ : 9 * (1 + 2 ^ (n + 2) * q) - 1 = 2 ^ 3 * (1 + 36 * m) := by
      rw [hr, show 3 + r + 2 = r + 5 by omega, pow_add]
      change 9 * (1 + (2 ^ r * 32) * q) - 1 = 8 * (1 + 36 * m)
      rw [mul_right_comm _ 32 q]
      change 9 * (1 + m * 32) - 1 = _
      omega
    have h₂ : 9 * (1 + 2 ^ n * (3 * q)) - 1 = 2 ^ 3 * (1 + 27 * m) := by
      rw [hr, pow_add]
      change 9 * (1 + (8 * 2 ^ r) * (3 * q)) - 1 = 8 * (1 + 27 * m)
      rw [show (8 * 2 ^ r) * (3 * q) = 24 * m by dsimp [m]; ring]
      omega
    have hT : shortcutStep^[2] (1 + 36 * m) = 1 + 27 * m := by
      have h := phaseThreePositivePair 0 (9 * m)
      rw [show (1 + 2 ^ (0 + 2) * (9 * m) : ℕ) = 1 + 36 * m by ring,
        show (1 + 2 ^ 0 * (3 * (9 * m)) : ℕ) = 1 + 27 * m by ring] at h
      exact h
    rw [h₁, h₂]
    exact (phaseThreeHalving hp 3 _).trans ((resonantPhaseThreeLabel hp hT).trans
      (phaseThreeHalving hp 3 _).symm)

/-- Both arms can be shortened by the same number of positive pairs,
including the final one-odd upper replay at residual precision two. -/
theorem triplingResonantPhaseThree_shorten {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {r : ℕ} (hr : 2 ≤ r) (L q : ℕ) :
    let c := 1 + 2 ^ (2 * L + r) * q
    let a := 1 + 2 ^ r * (3 ^ L * q)
    (P c ↔ P a) ∧ (P (9 * c - 1) ↔ P (9 * a - 1)) := by
  induction L generalizing q with
  | zero => simp
  | succ L ih =>
    have hR : 2 * (L + 1) + r = (2 * L + r) + 2 := by omega
    have hs := phaseThreeShortenOne hp (n := 2 * L + r) (by omega) q
    obtain ⟨hL, hU⟩ := ih (3 * q)
    dsimp only
    rw [hR, pow_succ (3 : ℕ) L, mul_assoc (3 ^ L) 3 q]
    exact ⟨hs.1.trans hL, hs.2.trans hU⟩

/-- If the first helper carries a full charge, sufficiently many available
positive pairs produce another comparison below the absolute weight cap. -/
theorem triplingAgreement_of_resonantPhaseThreeLong {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d t : ℕ} (hd : d = 0 ∨ d = 1) (ht : 0 < t) (hLong : 2 ^ 92 ∣ t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * (3 + 32 * t))) :
    P (2 ^ d * (3 + 32 * t)) ↔ P (9 * (2 ^ d * (3 + 32 * t)) - 1) := by
  obtain ⟨j, hj⟩ := hLong
  have hjpos : 0 < j := by
    by_contra h
    have hz : j = 0 := by omega
    rw [hz, mul_zero] at hj
    exact (Nat.ne_of_gt ht) hj
  let q := 9 * j
  let a := 1 + 4 * (3 ^ 45 * q)
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : 1 + 9 * t = 1 + 2 ^ (2 * 45 + 2) * q := by rw [hj]; dsimp [q]; ring
  have hfit : (1048576 : ℕ) * (1 + 4 * 3 ^ 45) < 3 * 2 ^ 92 := by decide
  have hscale : 1048576 * a ≤ (1048576 * (1 + 4 * 3 ^ 45)) * q := by
    have h := Nat.succ_le_of_lt hq
    dsimp only [a]
    rw [mul_add, mul_assoc (1048576 : ℕ), ← mul_assoc 4, ← mul_assoc 1048576, add_mul]
    omega
  have hlt : 1048576 * a < 3 * (1 + 9 * t) := by
    calc
      _ ≤ (1048576 * (1 + 4 * 3 ^ 45)) * q := hscale
      _ < (3 * 2 ^ 92) * q := Nat.mul_lt_mul_of_pos_right hfit hq
      _ ≤ _ := by rw [hc]; have he : (3 * 2 ^ 92) * q = 3 * (2 ^ (2 * 45 + 2) * q) := by ring
                  rw [he]
                  omega
  have hcost : 1048576 * a < 2 ^ d * (3 + 32 * t) := by
    have hB : 3 * (1 + 9 * t) < 3 + 32 * t := by omega
    exact hlt.trans (hB.trans_le (Nat.le_mul_of_pos_left _ (by positivity)))
  have hmod : a % 9 = 1 := by
    change (1 + 4 * (3 ^ 45 * (9 * j))) % 9 = 1
    rw [show 1 + 4 * ((3 : ℕ) ^ 45 * (9 * j)) = 1 + 9 * (4 * (3 ^ 45 * j)) by ring]
    omega
  have haPos : 0 < a := by dsimp [a]; positivity
  have hWcost : W a < W (2 ^ d * (3 + 32 * t)) :=
    (hW.2.1 a).trans_lt (hcost.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _)))
  obtain ⟨hLeft, hRight⟩ := triplingResonantPhaseThree_labels hp hd t
  obtain ⟨hl, hr'⟩ := triplingResonantPhaseThree_shorten hp (r := 2) le_rfl 45 q
  change P (1 + 2 ^ (2 * 45 + 2) * q) ↔ P a at hl
  change P (9 * (1 + 2 ^ (2 * 45 + 2) * q) - 1) ↔ P (9 * a - 1) at hr'
  rw [← hc] at hl hr'
  exact hLeft.trans (hl.trans ((hbelow _ haPos hmod hWcost).trans (hRight.trans hr').symm))

private theorem phaseThreeAvoid {x m n a : ℕ} (hdiv : n ∣ m) (h : x % n ≠ a % n) :
    x % m ≠ a := by
  intro he
  apply h
  rw [← Nat.mod_mod_of_dvd x hdiv, he]

private theorem phaseThreeLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {x : ℕ}
    (h32 : x % 32 = 11 ∨ x % 32 = 12) (h1 : x % 4782969 ≠ 1) (h17 : x % 4782969 ≠ 4782952) :
    W x = x := by
  have hDyad (m a : ℕ) (hdiv : 32 ∣ m) (h11 : a % 32 ≠ 11) (h12 : a % 32 ≠ 12) : x % m ≠ a :=
    phaseThreeAvoid hdiv (h32.elim (fun h => by rw [h]; exact h11.symm)
      (fun h => by rw [h]; exact h12.symm))
  have h4 : x % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd x (by decide : 4 ∣ 32)]
    rcases h32 with h | h <;> rw [h] <;> decide
  have h16 : x % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd x (by decide : 16 ∣ 32)]
    rcases h32 with h | h <;> rw [h] <;> decide
  have he : extendedTriplingWeight x = x := by
    simp only [extendedTriplingWeight, h16, h1, h17, ite_false, one_mul,
      hDyad 8192 2031 (by decide) (by decide) (by decide),
      hDyad 1099511627776 1099511627759 (by decide) (by decide) (by decide),
      hDyad 1099511627776 1099511627768 (by decide) (by decide) (by decide),
      hDyad 1099511627776 1099511627775 (by decide) (by decide) (by decide),
      hDyad 1099511627776 0 (by decide) (by decide) (by decide)]
  exact le_antisymm (hW.2.2 x he (Or.inl h4)
    (hDyad 262144 194543 (by decide) (by decide) (by decide)))
    ((extendedTriplingWeight_ge x).trans (hW.1 x))

private theorem phaseThreeAnchorMod (a z n : ℕ) (hz : n ∣ z) : (a + z) % n = a % n := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hz, add_zero, Nat.mod_mod]

/-- The protected 172 reference gives an exact cheap phase match whenever the
positive replay has at least seventeen plus twice the chosen ternary precision. -/
theorem triplingAgreement_of_resonantPhaseThreePositiveAnchor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d L j : ℕ} (hd : d = 0 ∨ d = 1) (hL : 4 ≤ L)
    (hprice : 172 + 2 ^ 25 * 3 ^ L * j < 2 ^ d * (3 + 32 * (2 ^ (17 + 2 * L) * j)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * (3 + 32 * (2 ^ (17 + 2 * L) * j)))) :
    P (2 ^ d * (3 + 32 * (2 ^ (17 + 2 * L) * j))) ↔
      P (9 * (2 ^ d * (3 + 32 * (2 ^ (17 + 2 * L) * j))) - 1) := by
  let t := (2 : ℕ) ^ (17 + 2 * L) * j
  let a := 172 + (2 : ℕ) ^ 25 * 3 ^ L * j
  let c := 1 + 9 * t
  let cShort := 1 + 8 * (3 ^ (L + 9) * j)
  have hLo : shortcutStep^[22] a = cShort := by
    change shortcutStep^[22] (172 + 2 ^ 25 * 3 ^ L * j) = 1 + 8 * (3 ^ (L + 9) * j)
    rw [show (2 : ℕ) ^ 25 * 3 ^ L * j = 2 ^ 22 * (8 * 3 ^ L * j) by ring,
      shortcutIterate_add_pow, show shortcutStep^[22] 172 = 1 by decide,
      show shortcutSlope 22 172 = 3 ^ 9 by decide, pow_add (3 : ℕ) L 9]
    ring
  have hQa : 9 * a - 1 = 1547 + 2 ^ 25 * (3 ^ (L + 2) * j) := by
    dsimp only [a]
    rw [mul_add, pow_add, show 9 * (2 ^ 25 * 3 ^ L * j) = 2 ^ 25 * (3 ^ L * 3 ^ 2 * j) by ring]
    omega
  have hUp : shortcutStep^[25] (9 * a - 1) = 1 + 3 ^ (L + 11) * j := by
    rw [hQa, shortcutIterate_add_pow, show shortcutStep^[25] 1547 = 1 by decide,
      show shortcutSlope 25 1547 = 3 ^ 9 by decide, pow_add (3 : ℕ) L 2, pow_add (3 : ℕ) L 11]
    ring
  have hc : c = 1 + 2 ^ (2 * (L + 7) + 3) * (9 * j) := by
    dsimp only [c, t]
    rw [show 2 * (L + 7) + 3 = 17 + 2 * L by omega]
    ring
  have hs : 1 + 2 ^ 3 * (3 ^ (L + 7) * (9 * j)) = cShort := by
    dsimp only [cShort]
    rw [show L + 9 = (L + 7) + 2 by omega, pow_add]
    ring
  have hQShort : 9 * cShort - 1 = 2 ^ 3 * (1 + 3 ^ (L + 11) * j) := by
    dsimp only [cShort]
    rw [show L + 11 = (L + 9) + 2 by omega, pow_add (3 : ℕ) (L + 9) 2]
    rw [show (3 ^ (L + 9) * 3 ^ 2) * j = 9 * (3 ^ (L + 9) * j) by ring]
    omega
  obtain ⟨hl, hr⟩ := triplingResonantPhaseThree_shorten hp (r := 3) (by decide) (L + 7) (9 * j)
  rw [← hc, hs] at hl hr
  have hqaLabel : P (9 * cShort - 1) ↔ P (9 * a - 1) := by
    rw [hQShort]
    exact (phaseThreeHalving hp 3 _).trans (resonantPhaseThreeLabel hp hUp).symm
  have h32 : a % 32 = 12 := by
    apply (phaseThreeAnchorMod _ _ _ ?_).trans (by decide)
    exact ((show (32 : ℕ) ∣ 2 ^ 25 by decide).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have h81 : a % 81 = 10 := by
    apply (phaseThreeAnchorMod _ _ _ ?_).trans (by decide)
    exact (dvd_mul_of_dvd_right (show (81 : ℕ) ∣ 3 ^ L from Nat.pow_dvd_pow 3 hL) _).trans
      (dvd_mul_right _ _)
  have hmod : a % 9 = 1 := by rw [← Nat.mod_mod_of_dvd a (by decide : 9 ∣ 81), h81]
  have hlight := phaseThreeLight hW (Or.inr h32)
    (phaseThreeAvoid (by decide : 81 ∣ 4782969) (by rw [h81]; decide))
    (phaseThreeAvoid (by decide : 81 ∣ 4782969) (by rw [h81]; decide))
  have hCheap : W a < W (2 ^ d * (3 + 32 * t)) := by
    rw [hlight]
    exact hprice.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))
  have hpaid := hbelow a (by dsimp [a]; positivity) hmod hCheap
  obtain ⟨hLeft, hRight⟩ := triplingResonantPhaseThree_labels hp hd t
  exact hLeft.trans (hl.trans ((resonantPhaseThreeLabel hp hLo).symm.trans
    (hpaid.trans ((hRight.trans (hr.trans hqaLabel)).symm))))

private theorem phaseThreePositiveAnchorAt {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d t : ℕ} (hcase : (d = 0 ∧ 2 ^ 33 ∣ t) ∨ (d = 1 ∧ 2 ^ 27 ∣ t))
    (ht : 0 < t) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * (3 + 32 * t))) :
    P (2 ^ d * (3 + 32 * t)) ↔ P (9 * (2 ^ d * (3 + 32 * t)) - 1) := by
  rcases hcase with ⟨rfl, j, rfl⟩ | ⟨rfl, j, rfl⟩
  · apply triplingAgreement_of_resonantPhaseThreePositiveAnchor hp hW (L := 8) (by simp) (by decide) _ hbelow
    have hj : 0 < j := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at ht; exact (Nat.lt_irrefl 0) ht)
    omega
  · apply triplingAgreement_of_resonantPhaseThreePositiveAnchor hp hW (L := 5) (by simp) (by decide) _ hbelow
    have hj : 0 < j := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at ht; exact (Nat.lt_irrefl 0) ht)
    omega

/-- The charged depth-one helper near minus seventeen has a protected inverse
near minus twenty-one, with both ordinary merger clocks fixed. -/
theorem triplingAgreement_of_resonantPhaseThreeMinusSeventeen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {x : ℕ} (hx : 0 < x) (hx9 : x % 9 = 5)
    (h1 : (2 ^ 45 * x - 21) % 4782969 ≠ 1) (h17 : (2 ^ 45 * x - 21) % 4782969 ≠ 4782952)
    (hbelow : TriplingAgreementBelowWith W P (2 * (3 + 32 * (3 * 2 ^ 40 * x - 2)))) :
    let b := 2 * (3 + 32 * (3 * 2 ^ 40 * x - 2))
    P b ↔ P (9 * b - 1) := by
  let t := 3 * (2 : ℕ) ^ 40 * x - 2
  let a := (2 : ℕ) ^ 45 * x - 21
  let c := 1 + 9 * t
  let A : TriplingSignedLift := ⟨21, 45, 0⟩
  let C : TriplingSignedLift := ⟨17, 40, 3⟩
  let Z : TriplingSignedLift := ⟨1, 28, 8⟩
  have haPos : 0 < a := by dsimp only [a]; omega
  have ha : A.value x = a := by simp [A, a, TriplingSignedLift.value, TriplingSignedLift.stride]
  have hc : C.value x = c := by
    change 2 ^ 40 * 3 ^ 3 * x - 17 = 1 + 9 * (3 * 2 ^ 40 * x - 2)
    omega
  have hLProf : TriplingSignedLanding A C 5 3 := by
    change TriplingSignedLanding ⟨21, 45, 0⟩ ⟨17, 40, 3⟩ 5 3
    decide
  have hUpAProf : TriplingSignedLanding (TriplingSignedLift.mk 21 45 0).upper ⟨1, 28, 8⟩ 17 6 := by
    decide
  have hUpCProf : TriplingSignedLanding (TriplingSignedLift.mk 17 40 3).upper ⟨1, 28, 8⟩ 12 3 := by
    decide
  have hl := triplingSignedLanding_replay hLProf hx
  have hUa := triplingSignedLanding_replay (show TriplingSignedLanding A.upper Z 17 6 from hUpAProf) hx
  have hUc := triplingSignedLanding_replay (show TriplingSignedLanding C.upper Z 12 3 from hUpCProf) hx
  rw [ha, hc] at hl
  rw [A.upper_value, ha] at hUa
  rw [C.upper_value, hc] at hUc
  obtain ⟨hLeft, hRight⟩ := triplingResonantPhaseThree_labels hp (d := 1) (Or.inr rfl) t
  have h32 : a % 32 = 11 := by dsimp only [a]; omega
  have hmod : a % 9 = 1 := by dsimp only [a]; omega
  have hlight := phaseThreeLight hW (Or.inl h32) h1 h17
  have hprice : W a < W (2 * (3 + 32 * t)) := by
    rw [hlight]
    apply lt_of_lt_of_le _ ((extendedTriplingWeight_ge _).trans (hW.1 _))
    dsimp only [a, t]
    omega
  have hPair := hbelow a haPos hmod hprice
  have hMerge := (resonantPhaseThreeLabel hp hUc).trans (resonantPhaseThreeLabel hp hUa).symm
  exact hLeft.trans ((resonantPhaseThreeLabel hp hl).symm.trans (hPair.trans (hRight.trans hMerge).symm))

/-- Use any affordable shortening, including short residual precision with
a protected helper. -/
theorem triplingAgreement_of_resonantPhaseThreeShortenedWithPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {d t r L j : ℕ} (hd : d = 0 ∨ d = 1)
    (hr : 2 ≤ r) (ht : t = 2 ^ (2 * L + r) * j)
    (hprice : W (1 + 2 ^ r * (3 ^ L * (9 * j))) < W (2 ^ d * (3 + 32 * t)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * (3 + 32 * t))) :
    P (2 ^ d * (3 + 32 * t)) ↔ P (9 * (2 ^ d * (3 + 32 * t)) - 1) := by
  let a := 1 + (2 : ℕ) ^ r * (3 ^ L * (9 * j))
  have hshape : 1 + 9 * t = 1 + 2 ^ (2 * L + r) * (9 * j) := by rw [ht]; ring
  have hmod : a % 9 = 1 := by
    change (1 + 2 ^ r * (3 ^ L * (9 * j))) % 9 = 1
    rw [show 1 + 2 ^ r * (3 ^ L * (9 * j)) = 1 + 9 * (2 ^ r * (3 ^ L * j)) by ring]
    omega
  have hpaid := hbelow a (by dsimp [a]; positivity) hmod hprice
  obtain ⟨hLeft, hRight⟩ := triplingResonantPhaseThree_labels hp hd t
  obtain ⟨hl, hu⟩ := triplingResonantPhaseThree_shorten hp hr L (9 * j)
  rw [← hshape] at hl hu
  exact hLeft.trans (hl.trans (hpaid.trans (hRight.trans hu).symm))

/-- The phase-three resonant reduction accepts either a cheap first inverse
or one of the protected detours at the two signed references. -/
def TriplingResonantPhaseThreeCoveredWith (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ d t : ℕ, (d = 0 ∨ d = 1) ∧ 0 < t ∧ b = 2 ^ d * (3 + 32 * t) ∧
    (W (1 + 9 * t) < W b ∨
      ((d = 0 ∧ 2 ^ 33 ∣ t) ∨ (d = 1 ∧ 2 ^ 27 ∣ t)) ∨
      (d = 1 ∧ ∃ x : ℕ, 0 < x ∧ t = 3 * 2 ^ 40 * x - 2 ∧ x % 9 = 5 ∧
        (2 ^ 45 * x - 21) % 4782969 ≠ 1 ∧ (2 ^ 45 * x - 21) % 4782969 ≠ 4782952) ∨
      (∃ r L j : ℕ, 2 ≤ r ∧ t = 2 ^ (2 * L + r) * j ∧ W (1 + 2 ^ r * (3 ^ L * (9 * j))) < W b))

theorem triplingAgreement_of_resonantPhaseThreeCoveredWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hcovered : TriplingResonantPhaseThreeCoveredWith W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, t, hd, ht, rfl, h⟩ := hcovered
  rcases h with h | h | ⟨rfl, x, hx, rfl, hx9, h1, h17⟩ | ⟨r, L, j, hr, he, hprice⟩
  · exact triplingAgreement_of_resonantPhaseThreeWithPrice hp hd h hbelow
  · exact phaseThreePositiveAnchorAt hp hW h ht hbelow
  · exact triplingAgreement_of_resonantPhaseThreeMinusSeventeen hp hW hx hx9 h1 h17 hbelow
  · exact triplingAgreement_of_resonantPhaseThreeShortenedWithPrice hp hd hr he hprice hbelow

#print axioms triplingResonantPhaseThree_labels
#print axioms triplingResonantPhaseThree_shorten
#print axioms triplingAgreement_of_resonantPhaseThreePositiveAnchor
#print axioms triplingAgreement_of_resonantPhaseThreeMinusSeventeen
#print axioms triplingAgreement_of_resonantPhaseThreeShortenedWithPrice
#print axioms triplingAgreement_of_resonantPhaseThreeCoveredWith

end CollatzConjecture
