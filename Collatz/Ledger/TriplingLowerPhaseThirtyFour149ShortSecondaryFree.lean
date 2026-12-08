import Collatz.Ledger.TriplingLowerPhaseThirtyFour149ShortSecondary

namespace CollatzConjecture

open Function

/-- Both reference labels meet at the same clock with the same coefficient
of the omitted binary tail. -/
def TriplingShortSecondaryFreeReference (E r k : ℕ) : Prop :=
  shortcutStep^[k] r = shortcutStep^[k] (3 ^ E * r + 2) ∧
    shortcutSlope k r = shortcutSlope k (3 ^ E * r + 2) * 3 ^ E

/-- A meeting of affine reference arms lifts whenever their coefficients
of the omitted tail agree. -/
theorem triplingShortcut_iterate_of_affineReference {a r s k q : ℕ}
    (he : shortcutStep^[k] r = shortcutStep^[k] s)
    (hs : shortcutSlope k r = shortcutSlope k s * a) :
    shortcutStep^[k] (r + 2 ^ k * q) = shortcutStep^[k] (s + 2 ^ k * (a * q)) := by
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow, he, hs, mul_assoc]

/-- A matching reference pair merges the entire binary progression. -/
theorem triplingShortSecondary_iterate_of_freeReference {E x r k : ℕ}
    (hr : x % 2 ^ k = r) (hc : TriplingShortSecondaryFreeReference E r k) :
    shortcutStep^[k] x = shortcutStep^[k] (3 ^ E * x + 2) := by
  let q := x / 2 ^ k
  have hx : x = r + 2 ^ k * q := by
    rw [← hr]
    exact (Nat.mod_add_div _ _).symm
  have hy : 3 ^ E * x + 2 = (3 ^ E * r + 2) + 2 ^ k * (3 ^ E * q) := by
    rw [hx]
    ring
  rw [hy]
  conv_lhs => rw [hx]
  exact triplingShortcut_iterate_of_affineReference hc.1 hc.2

theorem triplingShortSecondaryFreeReference_two :
    TriplingShortSecondaryFreeReference 2 59 7 := by
  unfold TriplingShortSecondaryFreeReference
  decide

theorem triplingShortSecondaryFreeReference_three :
    TriplingShortSecondaryFreeReference 3 105 11 := by
  unfold TriplingShortSecondaryFreeReference
  decide

private theorem shortSecondaryFree_iterateLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def TriplingLowerPhaseThirtyFour149ShortSecondaryFreeCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w E x k : ℕ,
    δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 2 ≤ h ∧
    triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧ Odd w ∧
    (E = 2 ∨ E = 3) ∧ 3 ^ (h - 1) * w = 4 ^ (E - 1) * x + 1 ∧
    TriplingShortSecondaryFreeReference E (x % 2 ^ k) k

/-- The width-149 checkpoint pays only for its existing support. The
short secondary terminal comparison is an ordinary merger. -/
theorem triplingAgreement_of_lowerPhaseThirtyFour149ShortSecondaryFreeCovered
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149ShortSecondaryFreeCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, E, x, k, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, he, hshape, href⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  obtain ⟨hl, hr⟩ := triplingLowerPhaseThirtyFour149_shortSecondaryLabels hp hW
    hδ ht.pos hh hw hR he hshape hbudget hbelow
  have hm := triplingShortSecondary_iterate_of_freeReference rfl href
  have hf := shortSecondaryFree_iterateLabel hp k x
  have hs := shortSecondaryFree_iterateLabel hp k (3 ^ E * x + 2)
  rw [hm] at hf
  exact hl.trans ((hs.trans hf.symm).trans hr.symm)

def TriplingShortSecondaryFourFreeReference (r k : ℕ) : Prop :=
  0 < r ∧ shortcutStep^[k] r = shortcutStep^[k] (9 * r - 1) ∧
    shortcutSlope k r = shortcutSlope k (9 * r - 1) * 9

theorem triplingShortSecondaryFourFreeReference_example :
    TriplingShortSecondaryFourFreeReference 25 6 := by
  unfold TriplingShortSecondaryFourFreeReference
  decide

theorem triplingShortSecondaryFour_iterate_of_freeReference {x r k : ℕ}
    (hr : x % 2 ^ k = r) (hc : TriplingShortSecondaryFourFreeReference r k) :
    shortcutStep^[k] x = shortcutStep^[k] (9 * x - 1) := by
  let q := x / 2 ^ k
  have hx : x = r + 2 ^ k * q := by
    rw [← hr]
    exact (Nat.mod_add_div _ _).symm
  have hy : 9 * x - 1 = (9 * r - 1) + 2 ^ k * (9 * q) := by
    rw [hx, Nat.mul_add, mul_left_comm 9]
    have := hc.1
    omega
  rw [hy]
  conv_lhs => rw [hx]
  exact triplingShortcut_iterate_of_affineReference hc.2.1 hc.2.2

def TriplingLowerPhaseThirtyFour149ShortSecondaryFourFreeCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w y z k : ℕ,
    δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 2 ≤ h ∧
    triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧ Odd w ∧
    3 ^ (h - 1) * w = 4 * y + 1 ∧ 3 * y + 2 = 8 * z ∧
    TriplingShortSecondaryFourFreeReference (z % 2 ^ k) k

theorem triplingAgreement_of_lowerPhaseThirtyFour149ShortSecondaryFourFreeCovered
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149ShortSecondaryFourFreeCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, y, z, k, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hy, hz, href⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  have hshape : 3 ^ (h - 1) * w = 4 ^ (2 - 1) * y + 1 := by simpa only [Nat.reduceSub, pow_one] using hy
  obtain ⟨hl, hr⟩ := triplingLowerPhaseThirtyFour149_shortSecondaryLabels hp hW
    hδ ht.pos hh hw hR (Or.inl rfl) hshape hbudget hbelow
  have hey : Even y := by rw [Nat.even_iff]; omega
  have hoy : ¬ Even (y / 2) := by rw [Nat.even_iff]; omega
  have hly : shortcutStep^[2] y = 2 * z := by
    rw [iterate_succ_apply', iterate_one, show shortcutStep y = y / 2 by simp [shortcutStep, hey],
      show shortcutStep (y / 2) = (3 * (y / 2) + 1) / 2 by simp [shortcutStep, hoy]]
    omega
  have hleft : P y ↔ P z := by
    have h := shortSecondaryFree_iterateLabel hp 2 y
    rw [hly] at h
    exact h.trans (by simpa [shortcutStep] using hp (2 * z))
  have hright : P (3 ^ 2 * y + 2) ↔ P (9 * z - 1) := by
    have hzpos : 0 < z := by omega
    have hq : ¬ Even (6 * z - 1) := by rw [Nat.even_iff]; omega
    have hqstep : shortcutStep (6 * z - 1) = 9 * z - 1 := by
      rw [shortcutStep, if_neg hq]
      omega
    have hh : shortcutStep^[2] (3 ^ 2 * y + 2) = 6 * z - 1 := by
      have heq : 3 ^ 2 * y + 2 = 2 ^ 2 * (6 * z - 1) := by norm_num; omega
      rw [heq]
      exact shortcutFork_halvings _ _
    have h := shortSecondaryFree_iterateLabel hp 2 (3 ^ 2 * y + 2)
    rw [hh] at h
    exact h.trans (by simpa only [hqstep] using hp (6 * z - 1))
  have hm := triplingShortSecondaryFour_iterate_of_freeReference rfl href
  have hf := shortSecondaryFree_iterateLabel hp k z
  have hs := shortSecondaryFree_iterateLabel hp k (9 * z - 1)
  rw [hm] at hf
  exact hl.trans (hright.trans (hs.trans (hf.symm.trans (hleft.symm.trans hr.symm))))

#print axioms triplingShortcut_iterate_of_affineReference
#print axioms triplingShortSecondary_iterate_of_freeReference
#print axioms triplingShortSecondaryFreeReference_two
#print axioms triplingShortSecondaryFreeReference_three
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149ShortSecondaryFreeCovered
#print axioms triplingShortSecondaryFourFreeReference_example
#print axioms triplingShortSecondaryFour_iterate_of_freeReference
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149ShortSecondaryFourFreeCovered

end CollatzConjecture

