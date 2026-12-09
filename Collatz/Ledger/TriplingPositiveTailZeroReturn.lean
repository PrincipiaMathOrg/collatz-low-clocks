import Collatz.Ledger.TriplingPositiveTailLowGap
import Collatz.Ledger.TriplingCofactorPartition

namespace CollatzConjecture

open Function

private theorem zeroReturn_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {i x y : ℕ} (he : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem zeroReturn_phase {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {S h t : ℕ} (hS : S = 2 ^ h * t) (ht : 0 < t) (d e : ℕ) :
    P (2 ^ d * (3 ^ e * S) - 1) ↔ P (3 ^ (h + d + e) * t - 1) := by
  have hstart : 2 ^ d * (3 ^ e * S) = 2 ^ (h + d) * (3 ^ e * t) := by rw [hS, pow_add]; ring
  have hend : 3 ^ (h + d + e) * t = 3 ^ (h + d) * (3 ^ e * t) := by rw [pow_add, mul_assoc]
  rw [hstart, hend]
  exact zeroReturn_label hp (adaptive_odd_shift (h + d) (3 ^ e * t) (by positivity))

/-- One comparison has a lower arm in the zero basin. The other connects
its upper phase to the free neighbor of the target phase. -/
theorem triplingGapTwo_of_zeroReturn {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {w S h t c₁ c₂ : ℕ} (hw : 3 * w + 1 = 2 * S) (hS : S = 2 ^ h * t) (ht : 0 < t)
    (hc₁ : 3 * c₁ + 1 = 32 * S) (hc₂ : 3 * c₂ + 5 = 64 * S)
    (hphase : (3 ^ (h + 2) * t) % 4 = 3)
    (hpay₁ : P c₁ ↔ P (9 * c₁ - 1)) (hpay₂ : P c₂ ↔ P (9 * c₂ - 1)) :
    P w ↔ P (9 * w + 2) := by
  have hpos : 0 < S := by rw [hS]; positivity
  have hwL : shortcutStep w = S := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have hwR : shortcutStep (9 * w + 2) = 9 * S - 1 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have htS : P S ↔ P t := by rw [hS]; exact zeroReturn_label hp (shortcutFork_halvings h t)
  have hT₁ : shortcutStep c₁ = 2 ^ 4 * S := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have hT₂first : shortcutStep c₂ = 32 * S - 2 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have hT₂second : shortcutStep (32 * S - 2) = 16 * S - 1 := by
    rw [shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  have hQ₁ : P (9 * c₁ - 1) ↔ P (24 * S - 1) := by
    rw [show 9 * c₁ - 1 = 2 ^ 2 * (24 * S - 1) by omega]
    exact zeroReturn_label hp (shortcutFork_halvings 2 (24 * S - 1))
  have hQ₂ : P (9 * c₂ - 1) ↔ P (12 * S - 1) := by
    rw [show 9 * c₂ - 1 = 2 ^ 4 * (12 * S - 1) by omega]
    exact zeroReturn_label hp (shortcutFork_halvings 4 (12 * S - 1))
  have hL₁ := hp c₁
  rw [hT₁] at hL₁
  have hc₁T := hL₁.trans ((zeroReturn_label hp (shortcutFork_halvings 4 S)).trans htS)
  have hL₂first := hp c₂
  have hL₂second := hp (32 * S - 2)
  rw [hT₂first] at hL₂first
  rw [hT₂second] at hL₂second
  have hrun₁ : P (24 * S - 1) ↔ P (3 ^ (h + 4) * t - 1) := by
    simpa only [show (2 : ℕ) ^ 3 * (3 ^ 1 * S) = 24 * S by ring] using zeroReturn_phase hp hS ht 3 1
  have hrun₂L : P (16 * S - 1) ↔ P (3 ^ (h + 4) * t - 1) := by
    simpa only [pow_zero, one_mul, add_zero, show (2 : ℕ) ^ 4 = 16 by decide] using
      zeroReturn_phase hp hS ht 4 0
  have hrun₂R : P (12 * S - 1) ↔ P (3 ^ (h + 3) * t - 1) := by
    simpa only [show (2 : ℕ) ^ 2 * (3 ^ 1 * S) = 12 * S by ring] using zeroReturn_phase hp hS ht 2 1
  have hfree : P (3 ^ (h + 2) * t - 1) ↔ P (3 ^ (h + 3) * t - 1) := by
    simpa only [show 3 * (3 ^ (h + 2) * t) = 3 ^ (h + 3) * t by rw [pow_succ]; ring] using
      adaptive_free_phase hp hphase
  have hleft := hp w
  have hright := hp (9 * w + 2)
  rw [hwL] at hleft
  rw [hwR] at hright
  have hmid : P t ↔ P (3 ^ (h + 2) * t - 1) := calc
    _ ↔ P c₁ := hc₁T.symm
    _ ↔ P (9 * c₁ - 1) := hpay₁
    _ ↔ P (3 ^ (h + 4) * t - 1) := hQ₁.trans hrun₁
    _ ↔ P c₂ := (hL₂first.trans (hL₂second.trans hrun₂L)).symm
    _ ↔ P (9 * c₂ - 1) := hpay₂
    _ ↔ P (3 ^ (h + 3) * t - 1) := hQ₂.trans hrun₂R
    _ ↔ P (3 ^ (h + 2) * t - 1) := hfree.symm
  exact hleft.trans (((triplingCofactor_normalized hp hS ht).mpr hmid).trans hright.symm)

/-- The zero return treats one entire secondary phase at initial odd run one. -/
def TriplingG10ZeroReturnCovered (b : ℕ) : Prop :=
  b % 18432 = 5221 ∧ ∃ v w h t, Odd v ∧
    9 * b + 115 = 2048 * v ∧ 27 * v = 4 * w + 1 ∧
    3 * w + 1 = 2 ^ (h + 1) * t ∧ Odd t ∧ (3 ^ (h + 2) * t) % 4 = 3

private theorem zeroReturn_price {b v : ℕ} (hb : 5221 ≤ b) (hS : 9 * b + 115 = 2048 * v) :
    216 * v + 1 < b := by omega

theorem triplingAgreement_of_G10ZeroReturnCovered {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (htarget : W b = 1048576 * b) (h : TriplingG10ZeroReturnCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨hb, v, w, h, t, hv, hbv, hwv, hshape, ht, hphase⟩ := h
  let S := 2 ^ h * t
  let c₁ := 108 * v + 1
  let c₂ := 216 * v + 1
  have hw : 3 * w + 1 = 2 * S := by rw [hshape, pow_succ]; dsimp only [S]; ring
  have hVS : 8 * S = 81 * v + 1 := calc
    _ = 4 * (2 * S) := by ring
    _ = 3 * (4 * w + 1) + 1 := by rw [← hw]; ring
    _ = _ := by rw [← hwv]; ring
  have hc₁ : 3 * c₁ + 1 = 32 * S := calc
    _ = 4 * (81 * v + 1) := by dsimp only [c₁]; ring
    _ = _ := by rw [← hVS]; ring
  have hc₂ : 3 * c₂ + 5 = 64 * S := calc
    _ = 8 * (81 * v + 1) := by dsimp only [c₂]; ring
    _ = _ := by rw [← hVS]; ring
  have hmin : 5221 ≤ b := by rw [← hb]; exact Nat.mod_le b 18432
  have hc₂b : c₂ < b := zeroReturn_price hmin hbv
  have hc₁b : c₁ < b := by
    apply lt_of_le_of_lt _ hc₂b
    exact Nat.add_le_add_right (Nat.mul_le_mul_right v (by decide : 108 ≤ 216)) 1
  have hc₁mod : c₁ % 9 = 1 := by
    dsimp only [c₁]
    rw [Nat.add_mod, Nat.mul_mod, show (108 : ℕ) % 9 = 0 by decide, zero_mul, Nat.zero_mod,
      zero_add, Nat.mod_mod, show (1 : ℕ) % 9 = 1 by decide]
  have hc₂mod : c₂ % 9 = 1 := by
    dsimp only [c₂]
    rw [Nat.add_mod, Nat.mul_mod, show (216 : ℕ) % 9 = 0 by decide, zero_mul, Nat.zero_mod,
      zero_add, Nat.mod_mod, show (1 : ℕ) % 9 = 1 by decide]
  have hcheap {c : ℕ} (hc : c < b) : W c < W b := by
    rw [htarget]
    exact (hW.2.1 _).trans_lt (Nat.mul_lt_mul_of_pos_left hc (by decide))
  have hpay₁ := hbelow c₁ (by dsimp only [c₁]; positivity) hc₁mod (hcheap hc₁b)
  have hpay₂ := hbelow c₂ (by dsimp only [c₂]; positivity) hc₂mod (hcheap hc₂b)
  have hS₁ : 9 * b + 115 = 1024 * (2 ^ (1 : ℕ) * v) := by rw [hbv]; ring
  have hz₁ : 3 ^ (1 + 2 : ℕ) * v = 4 * w + 1 := hwv
  exact (triplingG10_gapTwo_iff hp hb hv hS₁ hz₁).mpr
    (triplingGapTwo_of_zeroReturn hp hw rfl ht.pos hc₁ hc₂ hphase hpay₁ hpay₂)

theorem triplingG10ZeroReturnCovered_mod31850496 {b : ℕ} (hb : b % 31850496 = 16667749) :
    TriplingG10ZeroReturnCovered b := by
  let k := b / 31850496
  have hb' : b = 16667749 + 31850496 * k := by
    simpa only [k, hb] using (Nat.mod_add_div b 31850496).symm
  let v := 73247 + 139968 * k
  let w := 494417 + 944784 * k
  let t := 370813 + 708588 * k
  refine ⟨by omega, v, w, 1, t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.odd_iff]
    dsimp only [v]
    omega
  · rw [hb']
    dsimp only [v]
    omega
  · dsimp only [v, w]
    omega
  · dsimp only [w, t]
    omega
  · rw [Nat.odd_iff]
    dsimp only [t]
    omega
  · dsimp only [t]
    omega

#print axioms triplingGapTwo_of_zeroReturn
#print axioms triplingAgreement_of_G10ZeroReturnCovered
#print axioms triplingG10ZeroReturnCovered_mod31850496

end CollatzConjecture
