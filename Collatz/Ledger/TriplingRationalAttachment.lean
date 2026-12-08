import Collatz.Ledger.TriplingAdaptiveMinusTwentySixReturns

namespace CollatzConjecture

open Function

private theorem rationalAttachment_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {i x y : ℕ} (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- One rational attachment pays for a free adjacent phase at any binary depth. -/
theorem triplingAgreement_of_rationalAttachment {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b c h u : ℕ} (hb : b = 2 ^ h * u)
    (hu : 0 < u) (hphase : (3 ^ h * u) % 4 = 1)
    (hl : shortcutStep^[16] c = 8 * b) (hr : shortcutStep^[18] (9 * c - 1) = 2 * b - 1)
    (hc : P c ↔ P (9 * c - 1)) : P b ↔ P (9 * b - 1) := by
  have hhalve : shortcutStep^[3] (8 * b) = b := by simpa using shortcutFork_halvings 3 b
  have hlo := adaptive_odd_shift (h + 1) u hu
  rw [show (2 : ℕ) ^ (h + 1) * u = 2 * b by rw [hb, pow_succ]; ring,
    show (3 : ℕ) ^ (h + 1) * u = 3 * (3 ^ h * u) by rw [pow_succ]; ring] at hlo
  have hhi := adaptive_odd_shift h (9 * u) (by positivity)
  rw [show (2 : ℕ) ^ h * (9 * u) = 9 * b by rw [hb]; ring,
    show (3 : ℕ) ^ h * (9 * u) = 3 * (3 * (3 ^ h * u)) by ring] at hhi
  have hx : (3 * (3 ^ h * u)) % 4 = 3 := by omega
  calc
    P b ↔ P (8 * b) := (rationalAttachment_label hp hhalve).symm
    _ ↔ P c := (rationalAttachment_label hp hl).symm
    _ ↔ P (9 * c - 1) := hc
    _ ↔ P (2 * b - 1) := rationalAttachment_label hp hr
    _ ↔ P (3 * (3 ^ h * u) - 1) := rationalAttachment_label hp hlo
    _ ↔ P (3 * (3 * (3 ^ h * u)) - 1) := adaptive_free_phase hp hx
    _ ↔ P (9 * b - 1) := (rationalAttachment_label hp hhi).symm

private theorem rationalAttachment_light {c : ℕ} {W : ℕ → ℕ}
    (hcompat : TriplingRaisedWeightCompatible W) (hc : c % 32 = 7 ∨ c % 32 = 27)
    (hOne : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) : W c ≤ c := by
  have hmod (m r : ℕ) (hm : 32 ∣ m) (h7 : r % 32 ≠ 7) (h27 : r % 32 ≠ 27) : c % m ≠ r := by
    intro he
    have hh := congrArg (· % 32) he
    rw [Nat.mod_mod_of_dvd _ hm] at hh
    rcases hc with h | h
    · exact h7 (hh.symm.trans h)
    · exact h27 (hh.symm.trans h)
  have hfree : c % 4 ≠ 1 := by rcases hc with h | h <;> omega
  have hExit : c % 262144 ≠ 194543 := hmod _ _ (by decide) (by decide) (by decide)
  have h16 : c % 16 ≠ 1 := by rcases hc with h | h <;> omega
  have h8192 : c % 8192 ≠ 2031 := hmod _ _ (by decide) (by decide) (by decide)
  have hold0 := hmod 1099511627776 0 (by decide) (by decide) (by decide)
  have hold1 := hmod 1099511627776 1099511627775 (by decide) (by decide) (by decide)
  have hold8 := hmod 1099511627776 1099511627768 (by decide) (by decide) (by decide)
  have hold17 := hmod 1099511627776 1099511627759 (by decide) (by decide) (by decide)
  have hweight : extendedTriplingWeight c = c := by
    simp [extendedTriplingWeight_eq_joint h16 h8192, jointTriplingWeight,
      hOne, h17, hold0, hold1, hold8, hold17]
  exact hcompat.2.2 c hweight (Or.inl hfree) hExit

private theorem rationalAttachment_affine (B C k : ℕ)
    (hl : shortcutStep^[16] C = 8 * B) (hls : shortcutSlope 16 C = 531441)
    (hr : shortcutStep^[18] (9 * C - 1) = 2 * B - 1)
    (hrs : shortcutSlope 18 (9 * C - 1) = 59049) (hC : 0 < C) (hB : 0 < B) :
    shortcutStep^[16] (C + 4718592 * k) = 8 * (B + 4782969 * k) ∧
      shortcutStep^[18] (9 * (C + 4718592 * k) - 1) = 2 * (B + 4782969 * k) - 1 := by
  constructor
  · rw [show C + 4718592 * k = C + 2 ^ 16 * (72 * k) by ring,
      shortcutIterate_add_pow, hl, hls]
    ring
  · rw [show 9 * (C + 4718592 * k) - 1 = (9 * C - 1) + 2 ^ 18 * (162 * k) by omega,
      shortcutIterate_add_pow, hr, hrs]
    omega

/-- The two ternary classes with a cheap rational attachment to the free phase. -/
def TriplingRationalAttachmentCovered (b : ℕ) : Prop :=
  (∃ h u : ℕ, b = 2 ^ h * u ∧ 0 < u ∧ (3 ^ h * u) % 4 = 1) ∧
  ((∃ k : ℕ, b = 3490984 + 4782969 * k ∧ (3443995 + 4718592 * k) % 4782969 ≠ 1 ∧
    (3443995 + 4718592 * k) % 4782969 ≠ 4782952) ∨
  (∃ k : ℕ, b = 1325854 + 4782969 * k ∧ (1308007 + 4718592 * k) % 4782969 ≠ 1 ∧
    (1308007 + 4718592 * k) % 4782969 ≠ 4782952))

/-- Both attachments descend under any compatible increase of the weight. -/
theorem triplingAgreement_of_rationalAttachmentCoveredWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hcompat : TriplingRaisedWeightCompatible W)
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (h : TriplingRationalAttachmentCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨⟨j, u, hbu, hu, hphase⟩, hchart⟩ := h
  have hbase := (extendedTriplingWeight_ge b).trans (hcompat.1 b)
  rcases hchart with ⟨k, hB, hOne, h17⟩ | ⟨k, hB, hOne, h17⟩
  · obtain ⟨hl, hr⟩ := rationalAttachment_affine 3490984 3443995 k
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← hB] at hl hr
    have hw := rationalAttachment_light hcompat (Or.inr (by omega)) hOne h17
    have hlt := hw.trans_lt ((show 3443995 + 4718592 * k < b by omega).trans_le hbase)
    exact triplingAgreement_of_rationalAttachment hp hbu hu hphase hl hr
      (hbelow _ (by omega) (by omega) hlt)
  · obtain ⟨hl, hr⟩ := rationalAttachment_affine 1325854 1308007 k
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← hB] at hl hr
    have hw := rationalAttachment_light hcompat (Or.inl (by omega)) hOne h17
    have hlt := hw.trans_lt ((show 1308007 + 4718592 * k < b by omega).trans_le hbase)
    exact triplingAgreement_of_rationalAttachment hp hbu hu hphase hl hr
      (hbelow _ (by omega) (by omega) hlt)

theorem triplingAgreement_of_rationalAttachmentCovered {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (h : TriplingRationalAttachmentCovered b)
    (hbelow : TriplingAgreementBelowWith adaptiveTriplingWeight P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_rationalAttachmentCoveredWith adaptiveTriplingWeight_compatible hp h hbelow

/-- The remaining adaptive step also excludes the rational attachments. -/
theorem collatz_of_adaptiveTriplingRationalComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ ExtendedTriplingCovered b →
      ¬ TriplingFreePhaseBase b → b % 2359296 ≠ 718831 →
      ¬ TriplingAdditionalMinusTwentySixCovered b → ¬ TriplingRationalAttachmentCovered b →
      TriplingAgreementBelowWith adaptiveTriplingWeight ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_adaptiveTriplingReturnComplement ?_ n hn
  intro b hb hb9 hcovered hfree hexit h26 hbelow
  by_cases hr : TriplingRationalAttachmentCovered b
  · exact triplingAgreement_of_rationalAttachmentCovered hp hr hbelow
  · exact hs b hb hb9 hcovered hfree hexit h26 hr hbelow

#print axioms triplingAgreement_of_rationalAttachment
#print axioms triplingAgreement_of_rationalAttachmentCoveredWith
#print axioms triplingAgreement_of_rationalAttachmentCovered
#print axioms collatz_of_adaptiveTriplingRationalComplement

end CollatzConjecture
