import Collatz.Ledger.TriplingResonantPhaseThree
import Collatz.Ledger.TriplingG2G4OddRun

namespace CollatzConjecture

open Function

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

private theorem phaseMinusEightLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {a x n : ℕ} (h : shortcutStep^[n] a = x) : P a ↔ P x := by
  subst x
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem phaseMinusEightOne {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {H p t : ℕ} (ht : 0 < t) :
    P ((TriplingSignedLift.mk 1 H p).value t) ↔ P (3 ^ (H + p) * t - 1) := by
  exact phaseMinusEightLabel hp (by
    simpa only [TriplingSignedLift.value, TriplingSignedLift.stride, pow_add, mul_assoc] using
      adaptive_odd_shift H (3 ^ p * t) (by positivity))

private theorem phaseMinusEightStride {H p A : ℕ} (hH : 10 ≤ H) (hA : A < 2 ^ 10) :
    A < (TriplingSignedLift.mk A H p).stride := by
  change A < 2 ^ H * 3 ^ p
  have hh : (2 : ℕ) ^ 10 ≤ 2 ^ H :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hH
  exact hA.trans_le (hh.trans (Nat.le_mul_of_pos_right _ (by positivity)))

private theorem phaseMinusEightMove {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b t H₁ p₁ H₂ p₂ n₁ r₁ n₂ r₂ : ℕ} {A : TriplingSignedLift} (ht : 0 < t)
    (hl : TriplingSignedLanding A ⟨1, H₁, p₁⟩ n₁ r₁)
    (hu : TriplingSignedLanding A.upper ⟨1, H₂, p₂⟩ n₂ r₂)
    (hmod : A.value t % 9 = 1) (hprice : W (A.value t) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ (H₁ + p₁) * t - 1) ↔ P (3 ^ (H₂ + p₂) * t - 1) := by
  have hpos : 0 < A.value t := Nat.sub_pos_of_lt
    (hl.1.trans_le (Nat.le_mul_of_pos_right _ ht))
  have hl' := (phaseMinusEightLabel hp (triplingSignedLanding_replay hl ht)).trans
    (phaseMinusEightOne hp ht)
  have hu' := (phaseMinusEightLabel hp (triplingSignedLanding_replay hu ht)).trans
    (phaseMinusEightOne hp ht)
  rw [A.upper_value] at hu'
  exact hl'.symm.trans ((hbelow _ hpos hmod hprice).trans hu')

private theorem phaseMinusEightMoveThirtyTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b H k t : ℕ} (hH : 40 ≤ H) (ht : 0 < t)
    (hmod : (TriplingSignedLift.mk 32 (H + k) 1).value t % 9 = 1)
    (hprice : W ((TriplingSignedLift.mk 32 (H + k) 1).value t) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ (H + k - 4) * t - 1) ↔ P (3 ^ (H + k - 11) * t - 1) := by
  let A : TriplingSignedLift := ⟨32, H + k, 1⟩
  have hl : TriplingSignedLanding A ⟨1, H + k - 5, 1⟩ 5 0 := by
    refine ⟨phaseMinusEightStride (by omega) (by change 32 < 2 ^ 10; decide), ?_, rfl, ?_⟩
    · change H + k = 5 + (H + k - 5)
      omega
    · change TriplingSignedClock 32 1 5 0
      decide
  have hr : TriplingSignedLanding A.upper ⟨1, H + k - 24, 13⟩ 24 10 := by
    refine ⟨phaseMinusEightStride (by change 10 ≤ H + k; omega)
      (by change 289 < 2 ^ 10; decide), ?_, rfl, ?_⟩
    · change H + k = 24 + (H + k - 24)
      omega
    · change TriplingSignedClock 289 1 24 10
      decide
  have he := phaseMinusEightMove hp ht hl hr hmod hprice hbelow
  rw [show H + k - 5 + 1 = H + k - 4 by omega,
    show H + k - 24 + 13 = H + k - 11 by omega] at he
  exact he

private theorem phaseMinusEightMoveEightySix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b H t : ℕ} (hH : 40 ≤ H) (ht : 0 < t)
    (hmod : (TriplingSignedLift.mk 86 (H + 4) 1).value t % 9 = 1)
    (hprice : W ((TriplingSignedLift.mk 86 (H + 4) 1).value t) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ (H - 2) * t - 1) ↔ P (3 ^ (H - 9) * t - 1) := by
  let A : TriplingSignedLift := ⟨86, H + 4, 1⟩
  have hl : TriplingSignedLanding A ⟨1, H - 4, 2⟩ 8 1 := by
    refine ⟨phaseMinusEightStride (by omega) (by change 86 < 2 ^ 10; decide), ?_, rfl, ?_⟩
    · change H + 4 = 8 + (H - 4)
      omega
    · change TriplingSignedClock 86 1 8 1
      decide
  have hr : TriplingSignedLanding A.upper ⟨1, H - 23, 14⟩ 27 11 := by
    refine ⟨phaseMinusEightStride (by change 10 ≤ H + 4; omega)
      (by change 775 < 2 ^ 10; decide), ?_, rfl, ?_⟩
    · change H + 4 = 27 + (H - 23)
      omega
    · change TriplingSignedClock 775 1 27 11
      decide
  have he := phaseMinusEightMove hp ht hl hr hmod hprice hbelow
  rw [show H - 4 + 2 = H - 2 by omega, show H - 23 + 14 = H - 9 by omega] at he
  exact he

private theorem phaseMinusEightLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {a : ℕ}
    (h64 : a % 64 = 11 ∨ a % 64 = 32 ∨ a % 64 = 42)
    (h1 : a % 4782969 ≠ 1) (h17 : a % 4782969 ≠ 4782952) : W a = a := by
  have hav (m r : ℕ) (hm : 64 ∣ m) (h11 : r % 64 ≠ 11) (h32 : r % 64 ≠ 32)
      (h42 : r % 64 ≠ 42) : a % m ≠ r := by
    intro he
    rw [← Nat.mod_mod_of_dvd a hm, he] at h64
    exact h64.elim h11 (fun h => h.elim h32 h42)
  have h4 : a % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd a (by decide : 4 ∣ 64)]
    rcases h64 with h | h | h <;> rw [h] <;> decide
  have h16 : a % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd a (by decide : 16 ∣ 64)]
    rcases h64 with h | h | h <;> rw [h] <;> decide
  have hlight : extendedTriplingWeight a = a := by
    simp only [extendedTriplingWeight, h16, h1, h17, ite_false, one_mul,
      hav 8192 2031 (by decide) (by decide) (by decide) (by decide),
      hav 1099511627776 1099511627775 (by decide) (by decide) (by decide) (by decide),
      hav 1099511627776 1099511627768 (by decide) (by decide) (by decide) (by decide),
      hav 1099511627776 1099511627759 (by decide) (by decide) (by decide) (by decide),
      hav 1099511627776 0 (by decide) (by decide) (by decide) (by decide)]
  exact le_antisymm (hW.2.2 a hlight (Or.inl h4)
    (hav 262144 194543 (by decide) (by decide) (by decide) (by decide)))
    ((extendedTriplingWeight_ge a).trans (hW.1 a))

private theorem phaseMinusEightPay {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {a b : ℕ}
    (h64 : a % 64 = 11 ∨ a % 64 = 32 ∨ a % 64 = 42)
    (h81 : a % 81 ≠ 1 ∧ a % 81 ≠ 64 ∧ a % 81 % 9 = 1) (hs : a < b) :
    a % 9 = 1 ∧ W a < W b := by
  have hav (r : ℕ) (hr : a % 81 ≠ r % 81) : a % 4782969 ≠ r := by
    intro he
    rw [← Nat.mod_mod_of_dvd a (by decide : 81 ∣ 4782969), he] at hr
    exact hr rfl
  have he := phaseMinusEightLight hW h64 (hav 1 h81.1) (hav 4782952 h81.2.1)
  exact ⟨(Nat.mod_mod_of_dvd a (by decide : 9 ∣ 81)).symm.trans h81.2.2,
    he.symm ▸ hs.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))⟩

private theorem phaseMinusEightPrices {E : ℕ} (hE : 2 ^ 40 ≤ E) (h64 : E % 64 = 0)
    (h9 : E % 9 = 5) :
    let b := 64 * E - 58
    ((48 * E - 32) % 64 = 32 ∧ (48 * E - 32) % 81 ≠ 1 ∧ (48 * E - 32) % 81 ≠ 64 ∧
        (48 * E - 32) % 81 % 9 = 1 ∧ 48 * E - 32 < b) ∧
    (E % 27 ≠ 23 → (12 * E - 32) % 64 = 32 ∧ (12 * E - 32) % 81 ≠ 1 ∧
        (12 * E - 32) % 81 ≠ 64 ∧ (12 * E - 32) % 81 % 9 = 1 ∧ 12 * E - 32 < b) ∧
    (E % 27 = 23 → (48 * E - 86) % 64 = 42 ∧ (48 * E - 86) % 81 = 46 ∧ 48 * E - 86 < b) := by
  have hm := Nat.mod_mod_of_dvd E (by decide : 9 ∣ 27)
  have hR := Nat.mod_lt E (by decide : 0 < (27 : ℕ))
  have h27 : E % 27 = 5 ∨ E % 27 = 14 ∨ E % 27 = 23 := by omega
  dsimp only
  refine ⟨⟨by omega, ?_, ?_, ?_, by omega⟩, ?_, ?_⟩
  · rcases h27 with h | h | h <;> omega
  · rcases h27 with h | h | h <;> omega
  · rcases h27 with h | h | h <;> omega
  · intro he
    refine ⟨by omega, ?_, ?_, ?_, by omega⟩
    · rcases h27 with h | h | h <;> omega
    · rcases h27 with h | h | h <;> omega
    · rcases h27 with h | h | h <;> omega
  · intro he
    exact ⟨by omega, by omega, by omega⟩

private theorem phaseMinusEightUpperMergers {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {H t : ℕ} (hH : 40 ≤ H) (ht : 0 < t) :
    let C : TriplingSignedLift := ⟨8, H, 2⟩
    let A : TriplingSignedLift := ⟨53, H - 2, 5⟩
    (P (C.value t) ↔ P (3 ^ (H - 1) * t - 1)) ∧
      (P (A.value t) ↔ P (3 ^ (H - 5) * t - 1)) ∧ (P (9 * C.value t - 1) ↔ P (9 * A.value t - 1)) := by
  let C : TriplingSignedLift := ⟨8, H, 2⟩
  let A : TriplingSignedLift := ⟨53, H - 2, 5⟩
  let Z : TriplingSignedLift := ⟨17, H - 21, 16⟩
  have hL : TriplingSignedLanding C ⟨1, H - 3, 2⟩ 3 0 := by
    refine ⟨phaseMinusEightStride (by omega) (by change 8 < 2 ^ 10; decide), ?_, rfl, ?_⟩
    · change H = 3 + (H - 3)
      omega
    · change TriplingSignedClock 8 1 3 0
      decide
  have hA : TriplingSignedLanding A ⟨1, H - 14, 9⟩ 12 4 := by
    refine ⟨phaseMinusEightStride (by omega) (by change 53 < 2 ^ 10; decide), ?_, rfl, ?_⟩
    · change H - 2 = 12 + (H - 14)
      omega
    · change TriplingSignedClock 53 1 12 4
      decide
  have hCA : TriplingSignedLanding C.upper Z 21 12 := by
    refine ⟨phaseMinusEightStride (by change 10 ≤ H; omega)
      (by change 73 < 2 ^ 10; decide), ?_, rfl, ?_⟩
    · change H = 21 + (H - 21)
      omega
    · change TriplingSignedClock 73 17 21 12
      decide
  have hAA : TriplingSignedLanding A.upper Z 19 9 := by
    refine ⟨phaseMinusEightStride (by change 10 ≤ H - 2; omega)
      (by change 478 < 2 ^ 10; decide), ?_, rfl, ?_⟩
    · change H - 2 = 19 + (H - 21)
      omega
    · change TriplingSignedClock 478 17 19 9
      decide
  have h₀ := (phaseMinusEightLabel hp (triplingSignedLanding_replay hL ht)).trans (phaseMinusEightOne hp ht)
  have h₁ := (phaseMinusEightLabel hp (triplingSignedLanding_replay hA ht)).trans (phaseMinusEightOne hp ht)
  rw [show H - 3 + 2 = H - 1 by omega] at h₀
  rw [show H - 14 + 9 = H - 5 by omega] at h₁
  have h₂ := (phaseMinusEightLabel hp (triplingSignedLanding_replay hCA ht)).trans
    (phaseMinusEightLabel hp (triplingSignedLanding_replay hAA ht)).symm
  rw [C.upper_value, A.upper_value] at h₂
  exact ⟨h₀, h₁, h₂⟩

private theorem phaseMinusEightBounds {H t : ℕ} (hH : 40 ≤ H) (ht : 0 < t) :
    let E := (2 : ℕ) ^ H * t
    let F := (2 : ℕ) ^ (H - 2) * t
    E = 4 * F ∧ 2 ^ 40 ≤ E ∧ E % 64 = 0 ∧ F % 64 = 0 ∧ 1458 * 2 ^ (H - 6) * t < 64 * E - 58 := by
  let E := (2 : ℕ) ^ H * t
  let F := (2 : ℕ) ^ (H - 2) * t
  have hsplit (k : ℕ) (hk : k ≤ H) : E = 2 ^ k * (2 ^ (H - k) * t) := by
    dsimp only [E]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
  have hE40 : (2 : ℕ) ^ 40 ≤ E :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hH).trans (Nat.le_mul_of_pos_right _ ht)
  have h64 : E % 64 = 0 := Nat.mod_eq_zero_of_dvd
    ((show (64 : ℕ) ∣ 2 ^ H from Nat.pow_dvd_pow 2 (by omega : 6 ≤ H)).trans (dvd_mul_right _ _))
  have hF : F % 64 = 0 := Nat.mod_eq_zero_of_dvd
    ((show (64 : ℕ) ∣ 2 ^ (H - 2) from Nat.pow_dvd_pow 2 (by omega : 6 ≤ H - 2)).trans (dvd_mul_right _ _))
  refine ⟨hsplit 2 (by omega), hE40, h64, hF, ?_⟩
  have hE := hsplit 6 (by omega)
  have hp : 0 < (2 : ℕ) ^ (H - 6) * t := by positivity
  change 1458 * 2 ^ (H - 6) * t < 64 * E - 58
  rw [hE, mul_assoc 1458]
  omega

/-- The whole depth-one phase-three branch whose first inverse is charged at
minus eight. Its lower phase uses the free neighbor and one protected detour. -/
theorem triplingAgreement_of_resonantPhaseThreeMinusEightOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {H t : ℕ} (hH : 40 ≤ H) (ht : Odd t) (hE9 : (2 ^ H * t) % 9 = 5)
    (hbelow : TriplingAgreementBelowWith W P (64 * (2 ^ H * t) - 58)) :
    P (64 * (2 ^ H * t) - 58) ↔ P (9 * (64 * (2 ^ H * t) - 58) - 1) := by
  let E := (2 : ℕ) ^ H * t
  let F := (2 : ℕ) ^ (H - 2) * t
  let b := 64 * E - 58
  let c := 9 * E - 8
  let a := 243 * F - 53
  let v := E - 1
  obtain ⟨he, hE, h64, hF, hwin⟩ := phaseMinusEightBounds hH ht.pos
  change E = 4 * F at he
  change 2 ^ 40 ≤ E at hE
  change E % 64 = 0 at h64
  change F % 64 = 0 at hF
  have hFPos : 0 < F := Nat.mul_pos (by positivity) ht.pos
  have hb : 2 ^ 1 * (3 + 32 * v) = b := by dsimp only [b, v]; omega
  have hc : 1 + 9 * v = c := by dsimp only [c, v]; omega
  have hC : (TriplingSignedLift.mk 8 H 2).value t = c := by
    change 2 ^ H * 3 ^ 2 * t - 8 = 9 * E - 8
    rw [show (2 : ℕ) ^ H * 3 ^ 2 * t = 9 * E by dsimp [E]; ring]
  have hA : (TriplingSignedLift.mk 53 (H - 2) 5).value t = a := by
    change 2 ^ (H - 2) * 3 ^ 5 * t - 53 = 243 * F - 53
    rw [show (2 : ℕ) ^ (H - 2) * 3 ^ 5 * t = 243 * F by dsimp [F]; ring]
  obtain ⟨hLower, hAnchor, hUpper⟩ := phaseMinusEightUpperMergers hp hH ht.pos
  rw [hC] at hLower hUpper
  rw [hA] at hAnchor hUpper
  obtain ⟨hL, hU⟩ := triplingResonantPhaseThree_labels hp (d := 1) (Or.inr rfl) v
  rw [hb, hc] at hL hU
  have ha64 : a % 64 = 11 := by dsimp only [a]; omega
  have ha81 : a % 81 = 28 := by dsimp only [a]; omega
  have has : a < b := by dsimp only [a, b]; omega
  obtain ⟨hamod, haprice⟩ := phaseMinusEightPay hW (Or.inl ha64)
    (by rw [ha81]; decide) has
  have haPos : 0 < a := by dsimp only [a]; omega
  have hpaid := hbelow a haPos hamod haprice
  have hwindow (i : ℕ) (hi : 10 ≤ i) (hij : i ≤ H - 5) :
      P (3 ^ i * t - 1) ↔ P (3 ^ (H - 5) * t - 1) := by
    apply triplingNegativePhase_lightWindow hp hW hij ht.pos _ hbelow
    exact Or.inr ⟨hi, by rwa [show H - 5 - 1 = H - 6 by omega]⟩
  obtain ⟨hBig, hSmall, hAlt⟩ := phaseMinusEightPrices hE h64 hE9
  have hBigPaid := phaseMinusEightPay hW (Or.inr (Or.inl hBig.1))
    ⟨hBig.2.1, hBig.2.2.1, hBig.2.2.2.1⟩ hBig.2.2.2.2
  have hBigForm : (TriplingSignedLift.mk 32 (H + 4) 1).value t = 48 * E - 32 := by
    dsimp only [TriplingSignedLift.value, TriplingSignedLift.stride]
    rw [pow_add]
    dsimp [E]
    ring_nf
  have hBigMove := phaseMinusEightMoveThirtyTwo hp (k := 4) hH ht.pos
    (hBigForm.symm ▸ hBigPaid.1) (hBigForm.symm ▸ hBigPaid.2) hbelow
  rw [show H + 4 - 4 = H by omega, show H + 4 - 11 = H - 7 by omega] at hBigMove
  have hmod4 : (3 ^ (H - 1) * t) % 4 = 1 ∨ (3 ^ (H - 1) * t) % 4 = 3 := by
    have ho : Odd ((3 : ℕ) ^ (H - 1)) := (by decide : Odd (3 : ℕ)).pow
    have h := Nat.odd_iff.mp (ho.mul ht)
    omega
  have hJoin : P (3 ^ (H - 1) * t - 1) ↔ P (3 ^ (H - 5) * t - 1) := by
    rcases hmod4 with h | h
    · have hco : 3 * (3 ^ (H - 2) * t) = 3 ^ (H - 1) * t := by
        rw [show H - 1 = H - 2 + 1 by omega, pow_succ]
        ring
      have hprev : (3 ^ (H - 2) * t) % 4 = 3 := by rw [← hco] at h; omega
      have hfree := adaptive_free_phase hp hprev
      rw [hco] at hfree
      have hLowMove : P (3 ^ (H - 2) * t - 1) ↔ P (3 ^ (H - 9) * t - 1) := by
        by_cases hEx : E % 27 = 23
        · obtain ⟨hM64, hM81, hMs⟩ := hAlt hEx
          have hMPaid := phaseMinusEightPay hW (Or.inr (Or.inr hM64))
            (by rw [hM81]; decide) hMs
          have hMForm : (TriplingSignedLift.mk 86 (H + 4) 1).value t = 48 * E - 86 := by
            dsimp only [TriplingSignedLift.value, TriplingSignedLift.stride]
            rw [pow_add]
            dsimp [E]
            ring_nf
          exact phaseMinusEightMoveEightySix hp hH ht.pos
            (hMForm.symm ▸ hMPaid.1) (hMForm.symm ▸ hMPaid.2) hbelow
        · obtain ⟨hM64, hM81, hM81', hM9, hMs⟩ := hSmall hEx
          have hMPaid := phaseMinusEightPay hW (Or.inr (Or.inl hM64)) ⟨hM81, hM81', hM9⟩ hMs
          have hMForm : (TriplingSignedLift.mk 32 (H + 2) 1).value t = 12 * E - 32 := by
            dsimp only [TriplingSignedLift.value, TriplingSignedLift.stride]
            rw [pow_add]
            dsimp [E]
            ring_nf
          have hM := phaseMinusEightMoveThirtyTwo hp (k := 2) hH ht.pos
            (hMForm.symm ▸ hMPaid.1) (hMForm.symm ▸ hMPaid.2) hbelow
          rwa [show H + 2 - 4 = H - 2 by omega, show H + 2 - 11 = H - 9 by omega] at hM
      exact hfree.symm.trans (hLowMove.trans (hwindow _ (by omega) (by omega)))
    · have hco : 3 * (3 ^ (H - 1) * t) = 3 ^ H * t := by
        rw [← mul_assoc, ← pow_succ' (3 : ℕ) (H - 1), show H - 1 + 1 = H by omega]
      have hfree := adaptive_free_phase hp h
      rw [hco] at hfree
      exact hfree.trans (hBigMove.trans (hwindow _ (by omega) (by omega)))
  exact hL.trans (hLower.trans (hJoin.trans
    (hAnchor.symm.trans (hpaid.trans (hU.trans hUpper).symm))))

/-- This is the entire depth-one phase-three class whose original inverse
belongs to the old deep minus-eight charge. -/
def TriplingResonantPhaseThreeMinusEightOneCovered (b : ℕ) : Prop :=
  ∃ E : ℕ, E % 9 = 5 ∧ 2 ^ 40 ∣ E ∧ b = 64 * E - 58

theorem triplingAgreement_of_resonantPhaseThreeMinusEightOneCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hcovered : TriplingResonantPhaseThreeMinusEightOneCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨E, he, hdiv, rfl⟩ := hcovered
  have hePos : 0 < E := Nat.pos_of_ne_zero (by
    intro h
    subst E
    contradiction)
  obtain ⟨H, t, rfl, ht⟩ := adaptive_exists_odd_part E hePos
  have hH : 40 ≤ H := by
    by_contra! h
    exact (adaptive_not_dvd_of_short h ht) hdiv
  exact triplingAgreement_of_resonantPhaseThreeMinusEightOne hp hW hH ht he hbelow

#print axioms triplingAgreement_of_resonantPhaseThreeMinusEightOne
#print axioms triplingAgreement_of_resonantPhaseThreeMinusEightOneCovered

end CollatzConjecture
