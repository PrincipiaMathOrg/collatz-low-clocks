import Collatz.Ledger.TriplingG2G4NegativeReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 700000

private theorem scaledNegative_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem scaledNegative_phase {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) {t : ℕ} (ht : 0 < t) :
    P (9 * (2 ^ h * t) - 1) ↔ P (3 ^ (h + 2) * t - 1) := by
  have hstep := adaptive_odd_shift h (9 * t) (by positivity)
  rw [show 2 ^ h * (9 * t) = 9 * (2 ^ h * t) by ring,
    show 3 ^ h * (9 * t) = 3 ^ (h + 2) * t by rw [pow_add]; ring] at hstep
  exact scaledNegative_label hp hstep

private theorem scaledNegative_oneLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h q : ℕ) {t : ℕ} (ht : 0 < t) :
    P ((TriplingSignedLift.mk 1 h q).value t) ↔ P (3 ^ (h + q) * t - 1) := by
  have hstep := adaptive_odd_shift h (3 ^ q * t) (by positivity)
  exact scaledNegative_label hp (by
    simpa only [TriplingSignedLift.value, TriplingSignedLift.stride, pow_add, mul_assoc] using hstep)

private theorem scaledNegative_phaseSeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (ht : 0 < t) (ht9 : t % 9 = 8) (hcap : 1048576 * (36864 * t) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 7 * t - 1) ↔ P (3 ^ 8 * t - 1) := by
  let c₁ : TriplingSignedLift := ⟨26, 12, 2⟩
  let c₂ : TriplingSignedLift := ⟨13, 14, 0⟩
  have hc₁ : c₁.value t = 36864 * t - 26 := rfl
  have hc₂ : c₂.value t = 16384 * t - 13 := rfl
  have h₁pos : 0 < c₁.value t := by rw [hc₁]; omega
  have h₂pos : 0 < c₂.value t := by rw [hc₂]; omega
  have h₁mod : c₁.value t % 9 = 1 := by
    rw [hc₁, show 36864 * t - 26 = 36838 + 9 * (4096 * (t - 1)) by omega,
      Nat.add_mul_mod_self_left]
  have h₂mod : c₂.value t % 9 = 1 := by
    rw [hc₂, show 16384 * t - 13 = 131059 + 9 * (16384 * (t / 9)) by omega,
      Nat.add_mul_mod_self_left]
  have hpay (c : ℕ) (hc : c ≤ 36864 * t) : W c < W b :=
    (hW.2.1 c).trans_lt ((Nat.mul_le_mul_left _ hc).trans_lt hcap)
  have h₁ := hbelow (c₁.value t) h₁pos h₁mod (hpay _ (by rw [hc₁]; omega))
  have h₂ := hbelow (c₂.value t) h₂pos h₂mod (hpay _ (by rw [hc₂]; omega))
  rw [← c₁.upper_value] at h₁
  rw [← c₂.upper_value] at h₂
  let m : TriplingSignedLift := ⟨5, 5, 5⟩
  have h₁l := scaledNegative_label hp (triplingSignedLanding_replay
    (by decide : TriplingSignedLanding c₁ m 7 3) ht)
  have h₂l := scaledNegative_label hp (triplingSignedLanding_replay
    (by decide : TriplingSignedLanding c₂ m 9 5) ht)
  have h₁r := (scaledNegative_label hp (triplingSignedLanding_replay
    (by decide : TriplingSignedLanding c₁.upper ⟨1, 1, 6⟩ 11 2) ht)).trans
      (scaledNegative_oneLabel hp 1 6 ht)
  have h₂r := (scaledNegative_label hp (triplingSignedLanding_replay
    (by decide : TriplingSignedLanding c₂.upper ⟨1, 4, 4⟩ 10 2) ht)).trans
      (scaledNegative_oneLabel hp 4 4 ht)
  exact h₁r.symm.trans (h₁.symm.trans (h₁l.trans (h₂l.symm.trans (h₂.trans h₂r))))

/-- For residue four modulo nine, sixteen times the base is admissible.
The signed mixer handles the first edge with five binary factors. -/
theorem triplingAgreement_of_scaledNegativeFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hw : 0 < w) (hdeep : 32 ∣ w) (hres : w % 9 = 4)
    (hcap : 2 ^ 35 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P w ↔ P (9 * w - 1) := by
  obtain ⟨t, ht⟩ := hdeep
  have htpos : 0 < t := by omega
  have ht9 : t % 9 = 8 := by
    have hm : Nat.ModEq 9 (32 * t) (32 * 8) := by change (32 * t) % 9 = 4; rwa [← ht]
    exact hm.cancel_left_of_coprime (by decide : Nat.Coprime 9 32)
  let c := 2 ^ 9 * t
  have hc9 : c % 9 = 1 := by
    change (512 * t) % 9 = 1
    rw [Nat.mul_mod, ht9]
  have hbudget : 2 ^ 40 * t ≤ W b := by
    have hle : 2 ^ 40 * t ≤ b := by rw [ht, ← mul_assoc] at hcap; exact hcap
    exact hle.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have h₇p : 1048576 * (36864 * t) < W b :=
    (show 1048576 * (36864 * t) < 2 ^ 40 * t by omega).trans_le hbudget
  have h₈p : 1048576 * (648 * 2 ^ (11 - 1) * t) < W b :=
    (show 1048576 * (648 * 2 ^ (11 - 1) * t) < 2 ^ 40 * t by omega).trans_le hbudget
  have hcost : W c < W b := (hW.2.1 c).trans_lt
    ((show 1048576 * c < 2 ^ 40 * t by dsimp [c]; omega).trans_le hbudget)
  have h₇ := scaledNegative_phaseSeven hp hW htpos ht9 h₇p hbelow
  have h₈ := triplingNegativePhase_capWindow hp hW (i := 8) (j := 11) htpos
    (by decide) (Or.inr ⟨by decide, h₈p⟩) hbelow
  have hlabelc : P c ↔ P t := scaledNegative_label hp (shortcutFork_halvings 9 t)
  have hlabelw : P w ↔ P t := by rw [ht]; exact scaledNegative_label hp (shortcutFork_halvings 5 t)
  have hQw : P (9 * w - 1) ↔ P (3 ^ 7 * t - 1) := by
    rw [ht]
    exact scaledNegative_phase hp 5 htpos
  have hQc : P (9 * c - 1) ↔ P (3 ^ 11 * t - 1) := scaledNegative_phase hp 9 htpos
  have hcp : 0 < c := by dsimp [c]; positivity
  exact hlabelw.trans (hlabelc.symm.trans ((hbelow c hcp hc9 hcost).trans
    (hQc.trans (h₈.symm.trans (h₇.symm.trans hQw.symm)))))

#print axioms triplingAgreement_of_scaledNegativeFour

end CollatzConjecture
