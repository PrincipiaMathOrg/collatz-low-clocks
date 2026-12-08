import Collatz.Ledger.TriplingPositiveClockOffset

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

private theorem positiveEntry_translate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t n E : ℕ} (ht : Odd t) (hn : 3 ≤ n / 2 + E) :
    P (1 + 2 ^ n * (3 ^ E * t)) ↔ P (1 + 2 ^ (n + 2 * E) * t) := by
  let i := n / 2 + E - 1
  have hl := triplingRationalBridgePhase hp (n := n) (E := E) (i := i) ht (by dsimp [i]; omega)
  have hr := triplingRationalBridgePhase hp (n := n + 2 * E) (E := 0) (i := i) ht
    (by dsimp [i]; omega)
  rw [pow_zero, one_mul, show (n + 2 * E) % 2 = n % 2 by omega] at hr
  exact hl.trans hr.symm

/-- The admissible base `1 + z` takes the label at `8 + 9 * z` into the
positive window. The two lifts may have different ternary scales. -/
theorem triplingPositive_paidEightLift {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b t n m E F : ℕ} (ht : Odd t) (h9 : 9 ∣ 2 ^ n * (3 ^ E * t))
    (hmin : 3 ≤ n / 2 + E) (horder : n + 2 * E < m + 2 * F)
    (hentry : W (1 + 2 ^ n * (3 ^ E * t)) < W b)
    (hprice : 1048576 * triplingPositiveSmallPhaseBase t (m + 2 * F - 3) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (8 + 9 * (2 ^ n * (3 ^ E * t))) ↔ P (1 + 2 ^ m * (3 ^ F * t)) := by
  let z := 2 ^ n * (3 ^ E * t)
  have hc9 : (1 + z) % 9 = 1 := by
    obtain ⟨a, ha⟩ := h9
    dsimp [z]
    rw [ha, Nat.add_mul_mod_self_left]
  have hpaid := hbelow (1 + z) (by omega) hc9 hentry
  rw [show 9 * (1 + z) - 1 = 8 + 9 * z by omega] at hpaid
  let N := n + 2 * E
  let M := m + 2 * F
  let δ := M - N
  have hδ : N + δ = M := Nat.add_sub_of_le horder.le
  have hbudget : 1048576 * triplingPositiveSmallPhaseBase t (N + δ + 2 * 0 - 3) < W b := by
    rw [hδ, Nat.mul_zero, Nat.add_zero]
    exact hprice
  have hbetween := triplingPositive_clockOffsetWithCap hp hcap (n := N) (E := 0) (offset := δ) ht
    (by dsimp [N]; omega) (by dsimp [δ, N, M]; omega) hbudget hbelow
  rw [pow_zero, one_mul, hδ] at hbetween
  have hl := positiveEntry_translate hp (n := n) (E := E) ht hmin
  have hr := positiveEntry_translate hp (n := m) (E := F) ht (by omega)
  exact hpaid.symm.trans (hl.trans (hbetween.trans hr.symm))

private theorem eightEntryLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- At clock 84, replay from 11 gives the paid 8 reference, and replay from
8 on the other arm gives a window of two small edges. -/
theorem triplingLateClockEightEntry_afterStep {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (h128 : 128 ∣ w) (hprice : 1048576 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * w + 11) ↔ P (9 * w + 8) := by
  obtain ⟨w₀, hw₀⟩ := h128
  obtain ⟨e, t, hpart, ht⟩ := adaptive_exists_odd_part w₀ (by omega)
  let k := e / 2
  let q := 3 ^ k * t
  let x := 4 ^ k * t
  have hx : 0 < x := by have := ht.pos; dsimp [x]; positivity
  have hqsize : q ≤ x := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by decide) _)
  have hsize (m : ℕ) (hm : m + 2 * k ≤ e) : 128 * (2 ^ m * x) ≤ w := by
    have hpow : 2 ^ m * 4 ^ k ≤ (2 : ℕ) ^ e := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) hm
    rw [hw₀, hpart]
    apply Nat.mul_le_mul_left
    dsimp [x]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hpow
  have hl : shortcutStep^[7] (3 * w + 11) = 8 + 9 * (2 ^ e * (3 ^ 3 * t)) := by
    rw [show 3 * w + 11 = 11 + 2 ^ 7 * (3 * (2 ^ e * t)) by rw [hw₀, hpart]; ring,
      shortcutIterate_add_pow]
    change 8 + 3 ^ 4 * (3 * (2 ^ e * t)) = _
    ring
  have hr : shortcutStep^[3] (9 * w + 8) = 1 + 2 ^ (e + 4) * (3 ^ 2 * t) := by
    rw [show 9 * w + 8 = 8 + 2 ^ 3 * (2 ^ (e + 4) * (3 ^ 2 * t)) by
      rw [hw₀, hpart, pow_add]; ring, shortcutIterate_add_pow]
    change 1 + 1 * (2 ^ (e + 4) * (3 ^ 2 * t)) = _
    rw [one_mul]
  have hentry : W (1 + 2 ^ e * (3 ^ 3 * t)) < W b := by
    have hbase : 1 + 2 ^ e * (3 ^ 3 * t) < w := by
      rw [show 2 ^ e * (3 ^ 3 * t) = 27 * (2 ^ e * t) by ring, hw₀, hpart]
      have hpos : 0 < (2 : ℕ) ^ e * t := by have := ht.pos; positivity
      omega
    exact (hcap _).trans_lt ((Nat.mul_lt_mul_of_pos_left hbase (by decide)).trans_le hprice)
  have hwindow : 1048576 * triplingPositiveSmallPhaseBase t (e + 5) < W b := by
    have hbase : triplingPositiveSmallPhaseBase t (e + 5) < w := by
      rw [triplingPositiveSmallPhaseBase]
      by_cases he : e % 2 = 0
      · rw [ite_eq_right (by omega : (e + 5) % 2 ≠ 0),
          show (e + 5) / 2 - 1 = k + 1 by dsimp [k]; omega,
          show 3 ^ (k + 1) * t = 3 * q by dsimp [q]; rw [pow_succ]; ring]
        have hs := hsize 0 (by dsimp [k]; omega)
        omega
      · rw [ite_eq_left (by omega : (e + 5) % 2 = 0),
          show (e + 5) / 2 - 1 = k + 2 by dsimp [k]; omega,
          show 3 ^ (k + 2) * t = 9 * q by dsimp [q]; rw [pow_add]; ring]
        have hs := hsize 1 (by dsimp [k]; omega)
        omega
    exact (Nat.mul_lt_mul_of_pos_left hbase (by decide)).trans_le hprice
  have hc := triplingPositive_paidEightLift hp hcap (n := e) (m := e + 4) (E := 3) (F := 2) ht
    ⟨2 ^ e * (3 * t), by ring⟩ (by omega) (by omega) hentry
    (by simpa only [show e + 4 + 2 * 2 - 3 = e + 5 by omega] using hwindow) hbelow
  exact (eightEntryLabel hp hl).trans (hc.trans (eightEntryLabel hp hr).symm)

/-- The clock-84 normalized comparison for every positive multiple of 128. -/
theorem triplingLateClockEightEntry_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (h128 : 128 ∣ w) (hprice : 1048576 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 7) ↔ P (6 * w + 5) := by
  have hl : shortcutStep (2 * w + 7) = 3 * w + 11 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]
    omega
  have hr : shortcutStep (6 * w + 5) = 9 * w + 8 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]
    omega
  exact (eightEntryLabel hp (l := 1) hl).trans
    ((triplingLateClockEightEntry_afterStep hp hcap hw h128 hprice hbelow).trans
      (eightEntryLabel hp (l := 1) hr).symm)

#print axioms triplingPositive_paidEightLift
#print axioms triplingLateClockEightEntry_cofactor

end CollatzConjecture
