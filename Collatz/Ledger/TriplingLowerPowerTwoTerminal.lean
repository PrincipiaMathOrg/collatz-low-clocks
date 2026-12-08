import Collatz.Ledger.TriplingLowerMixedTerminal

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 700

private theorem lowerPowerTwoTerminal_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- One admissible comparison for the terminal offsets four and eight. -/
theorem triplingPowerTwoTerminal_of_cost {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b k y : ℕ} (hk : k = 2 ∨ k = 3) (hy : Odd y) (hy3 : 3 ∣ y)
    (hprice : 1048576 * (1 + 2 ^ (3 - k) * (3 * y)) < b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 ^ k + 27 * y) ↔ P (if k = 2 then 2 + 9 * y else y) := by
  let c := 1 + 2 ^ (3 - k) * (3 * y)
  have hc3 : 9 ∣ 2 ^ (3 - k) * (3 * y) := by
    obtain ⟨z, hz⟩ := hy3
    exact ⟨2 ^ (3 - k) * z, by rw [hz]; ring⟩
  have hc9 : c % 9 = 1 := by
    dsimp only [c]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hc3]
  have hpaid := hbelow c (by dsimp [c]; positivity) hc9
    ((hW.2.1 c).trans_lt (hprice.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  have he : 9 * c - 1 = 2 ^ (3 - k) * (2 ^ k + 27 * y) := by
    rcases hk with rfl | rfl <;> dsimp only [c] <;> omega
  have hupper : P (9 * c - 1) ↔ P (2 ^ k + 27 * y) := by
    rw [he]
    exact lowerPowerTwoTerminal_label hp (shortcutFork_halvings (3 - k) _)
  refine (hpaid.trans hupper).symm.trans ?_
  rcases hk with rfl | rfl
  · change P (1 + 2 ^ 1 * (3 * y)) ↔ P (2 + 9 * y)
    have h := shortcutIterate_add_pow 1 1 (3 * y)
    rw [show shortcutStep^[1] 1 = 2 by decide, show shortcutSlope 1 1 = 3 by decide] at h
    rw [show 3 * (3 * y) = 9 * y by ring] at h
    exact lowerPowerTwoTerminal_label hp h
  · simp only [c, Nat.sub_self, pow_zero, one_mul, show (3 : ℕ) ≠ 2 by decide, ite_false]
    have heven : Even (1 + 3 * y) := by rw [Nat.even_iff]; have := Nat.odd_iff.mp hy; omega
    have hmerge : shortcutStep (1 + 3 * y) = shortcutStep y := by
      rw [shortcutStep, ite_eq_left heven, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hy)]
      omega
    rw [hp (1 + 3 * y), hp y, hmerge]

private def powerTwoTerminalDepth (M : ℕ) : ℕ := if M = 32 then 7 else 3

private def powerTwoTerminalSeed (M : ℕ) : ℕ := (3 ^ M - 1) / 2 ^ powerTwoTerminalDepth M

private def powerTwoTerminalStart (B δ : ℕ) : TriplingLowerAffineForm :=
  ⟨173132, 2 ^ (B - 130) * 3 ^ (93 - δ)⟩

private def powerTwoTerminalFinish (B δ : ℕ) : TriplingLowerAffineForm :=
  ⟨2 ^ (149 - B), 3 ^ (94 - δ)⟩

private def powerTwoTerminalPath (B δ : ℕ) : List TriplingLowerAffineStep :=
  [⟨⟨192151, 2 ^ (B - 114) * 3 ^ (83 - δ)⟩, true, 0, 16, false⟩]

private theorem powerTwoTerminal_reference {M : ℕ} (hM : M = 26 ∨ M = 30 ∨ M = 32) :
    2 ≤ powerTwoTerminalDepth M ∧ powerTwoTerminalDepth M ≤ 7 ∧
    3 ^ M = 1 + 2 ^ powerTwoTerminalDepth M * powerTwoTerminalSeed M ∧
    shortcutStep^[130 - powerTwoTerminalDepth M] (powerTwoTerminalSeed M) = 173132 ∧
    shortcutSlope (130 - powerTwoTerminalDepth M) (powerTwoTerminalSeed M) = 3 ^ (93 - M) := by
  rcases hM with rfl | rfl | rfl <;> decide

private theorem powerTwoTerminal_valid {B M δ : ℕ} (hB : B = 146 ∨ B = 147)
    (hM : M = 26 ∨ M = 30 ∨ M = 32) (hδ : δ ≤ 1) :
    triplingLowerAffineCheck (2 ^ (B + (M - (3 + δ)))) (powerTwoTerminalFinish B δ) (B - 114) 0
      (powerTwoTerminalStart B δ) (powerTwoTerminalPath B δ) = true ∧
    1048576 * (1 + 2 ^ (B - 146) * 3 ^ (92 - δ)) < 2 ^ (B + (M - (3 + δ))) ∧
    triplingPositiveMixedProxy (91 - δ) 1 < 2 ^ (B + (M - (3 + δ))) := by
  rcases hB with rfl | rfl <;> rcases hM with rfl | rfl | rfl <;>
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide

/-- A power-of-two terminal return covers both widths 146 and 147 in phases 26, 30 and 32. -/
theorem triplingAgreement_of_lowerPowerTwoTerminal {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {B d D δ u t : ℕ} (hB : B = 146 ∨ B = 147) (hd : D = d + 2 ∨ D = d + 3) (hδ : δ ≤ 1)
    (hM : D + δ = 26 ∨ D + δ = 30 ∨ D + δ = 32)
    (hu : u = 3 ^ δ + 2 ^ B * t) (ht : Odd t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let M := D + δ
  let a := powerTwoTerminalDepth M
  let c := 130 - a
  let r := powerTwoTerminalSeed M
  let v := r + 2 ^ (B - a) * (3 ^ D * t)
  have hM' : M = 26 ∨ M = 30 ∨ M = 32 := hM
  obtain ⟨ha, ha7, hfactor, hstate, hsl⟩ := powerTwoTerminal_reference hM'
  have hshape : 3 ^ D * u = 1 + 2 ^ a * v := by
    rw [hu, mul_add, ← pow_add, hfactor]
    dsimp only [v]
    rw [show (2 : ℕ) ^ B = 2 ^ a * 2 ^ (B - a) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    ring
  have hn := triplingUpperHalving_upperLabel hp (by rw [hu]; positivity) ha hd hshape
  have hstate' : shortcutStep^[c] r = 173132 := hstate
  have hsl' : shortcutSlope c r = 3 ^ (93 - M) := hsl
  have hlift : shortcutStep^[c] v = (powerTwoTerminalStart B δ).value t := by
    dsimp only [v, powerTwoTerminalStart, TriplingLowerAffineForm.value]
    rw [show B - a = c + (B - 130) by dsimp [c]; omega, pow_add, mul_assoc,
      shortcutIterate_add_pow, hstate', hsl', show 93 - δ = (93 - M) + D by dsimp [M]; omega, pow_add]
    ring
  have hbudget : 2 ^ (B + (M - (3 + δ))) * t ≤ 2 ^ d * u :=
    triplingLowerCofactor_precisionBudget (M := M) (by dsimp [M]; omega) hu
  obtain ⟨hvalid, hcap1, hproxy1⟩ := powerTwoTerminal_valid hB hM' hδ
  let k := 149 - B
  let y := 3 ^ (91 - δ) * t
  have hk : k = 2 ∨ k = 3 := by dsimp [k]; omega
  have hy : Odd y := ((by decide : Odd 3).pow).mul ht
  have hy3 : 3 ∣ y := by
    dsimp only [y]
    exact (show 3 ∣ (3 : ℕ) ^ (91 - δ) by
      simpa using Nat.pow_dvd_pow 3 (show 1 ≤ 91 - δ by omega)).trans (dvd_mul_right _ t)
  have hy1 : 3 * y = 3 ^ (92 - δ) * t := by
    dsimp only [y]
    rw [show 92 - δ = (91 - δ) + 1 by omega, pow_succ]
    ring
  have hy3pow : 27 * y = 3 ^ (94 - δ) * t := by
    dsimp only [y]
    rw [show 94 - δ = (91 - δ) + 3 by omega, pow_add 3 (91 - δ) 3,
      show (3 : ℕ) ^ 3 = 27 by decide]
    ring
  have hcost : 1048576 * (1 + 2 ^ (3 - k) * (3 * y)) < 2 ^ d * u := by
    let A := (2 : ℕ) ^ (B - 146) * 3 ^ (92 - δ)
    rw [show 3 - k = B - 146 by dsimp [k]; omega, hy1, ← mul_assoc]
    change 1048576 * (1 + A * t) < _
    have hscaled : 1 + A * t ≤ (1 + A) * t := by
      rw [add_mul, one_mul]
      exact Nat.add_le_add_right ht.pos _
    calc
      _ ≤ 1048576 * ((1 + A) * t) := Nat.mul_le_mul_left _ hscaled
      _ = (1048576 * (1 + A)) * t := (mul_assoc _ _ _).symm
      _ < 2 ^ (B + (M - (3 + δ))) * t := Nat.mul_lt_mul_of_pos_right hcap1 ht.pos
      _ ≤ _ := hbudget
  have hfinish : (powerTwoTerminalFinish B δ).value t = 2 ^ k + 27 * y := by
    rw [hy3pow]
    rfl
  have hlabel : (if k = 2 then 2 + 9 * y else y) = triplingMixedPhaseLabel t (91 - δ) (3 - k) := by
    rcases hk with h2 | h3
    · rw [h2]
      simp only [triplingMixedPhaseLabel]
      change 2 + 9 * y = 2 + 3 ^ ((91 - δ) + 2) * t
      dsimp only [y]
      rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide]
      ring
    · rw [h3]
      rfl
  have htail := (lowerPowerTwoTerminal_label hp hlift).trans
    (triplingLowerAffinePath_labels hp hW hvalid ht.pos hbudget hbelow)
  rw [hfinish] at htail
  have hterminal := triplingPowerTwoTerminal_of_cost hp hW hk hy hy3 hcost hbelow
  rw [hlabel] at hterminal
  have hproxy : triplingPositiveMixedProxy (91 - δ) t < 2 ^ d * u := by
    have hscaled : triplingPositiveMixedProxy (91 - δ) t ≤ triplingPositiveMixedProxy (91 - δ) 1 * t := by
      simp only [triplingPositiveMixedProxy, mul_one, add_mul, mul_assoc]
      exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left 172 ht.pos) _
    exact hscaled.trans_lt ((Nat.mul_lt_mul_of_pos_right hproxy1 ht.pos).trans_le hbudget)
  have hmax : max ((B - 5 * δ) / 2 + 2 * δ - 1) (91 - δ) = 91 - δ := by omega
  exact triplingAgreement_of_lowerMixedCheckpoint hp hW hδ (by omega) hu ht (by omega) (by omega)
    (by omega) (by rwa [hmax]) (hn.trans (htail.trans hterminal)) hbelow

/-- The power-of-two terminal return covers the same three lower phases at widths 146 and 147. -/
def TriplingLowerPowerTwoTerminalCovered (b : ℕ) : Prop :=
  ∃ B d D δ u t : ℕ, (B = 146 ∨ B = 147) ∧ δ ≤ 1 ∧ (D = d + 2 ∨ D = d + 3) ∧
    (D + δ = 26 ∨ D + δ = 30 ∨ D + δ = 32) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ B * t ∧ Odd t

theorem triplingAgreement_of_lowerPowerTwoTerminalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPowerTwoTerminalCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨B, d, D, δ, u, t, hB, hδ, hd, hM, rfl, hu, ht⟩ := hc
  exact triplingAgreement_of_lowerPowerTwoTerminal hp hW hB hd hδ hM hu ht hbelow

#print axioms triplingPowerTwoTerminal_of_cost
#print axioms triplingAgreement_of_lowerPowerTwoTerminal
#print axioms triplingAgreement_of_lowerPowerTwoTerminalCovered

end CollatzConjecture
