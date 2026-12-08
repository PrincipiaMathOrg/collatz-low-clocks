import Collatz.Ledger.TriplingTwoOddRationalBridge

namespace CollatzConjecture

open Function

private theorem resonantPhase_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem resonantPhase_halve {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k x : ℕ) : P (2 ^ k * x) ↔ P x :=
  resonantPhase_label hp (shortcutFork_halvings k x)

private theorem resonantPhase_odd {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {a z : ℕ} (ho : Odd a) (h : 3 * a + 1 = 2 * z) : P a ↔ P z := by
  have h' := hp a
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho), h] at h'
  simpa using h'

private theorem resonantPhase_sibling {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {a : ℕ} (ha : Odd a) : P (3 * a + 1) ↔ P a := by
  have ho := Nat.odd_iff.mp ha
  have he : Even (3 * a + 1) := Nat.even_iff.mpr (by omega)
  have ht : shortcutStep a = shortcutStep (3 * a + 1) := by
    simp [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ha), ite_eq_left he]
  rw [hp (3 * a + 1), ← ht]
  exact (hp a).symm

/-- A comparison at (1+12q) supplies the first adjacent mixed positive edge. -/
theorem triplingPositive_firstSmallEdge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b q : ℕ}
    (ho : Odd q) (h3 : 3 ∣ q) (hprice : W (1 + 12 * q) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 * q) ↔ P (27 * q + 2) := by
  have hq := Nat.odd_iff.mp ho
  have hq3 := Nat.mod_eq_zero_of_dvd h3
  have hlow : P (1 + 12 * q) ↔ P (3 * q) := by
    apply (resonantPhase_odd hp (z := 2 ^ 1 * (3 * (3 * q) + 1)) (Nat.odd_iff.mpr (by omega)) (by ring)).trans
    exact (resonantPhase_halve hp 1 _).trans
      (resonantPhase_sibling hp ((by decide : Odd 3).mul ho))
  have hr : 9 * (1 + 12 * q) - 1 = 2 ^ 2 * (27 * q + 2) := by omega
  have hc := hbelow (1 + 12 * q) (by omega) (by omega) hprice
  rw [hr] at hc
  exact hlow.symm.trans (hc.trans (resonantPhase_halve hp 2 _))

/-- A comparison at (1+24q) supplies the other adjacent mixed positive edge. -/
theorem triplingPositive_secondSmallEdge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b q : ℕ}
    (ho : Odd q) (h3 : 3 ∣ q) (hprice : W (1 + 24 * q) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (27 * q + 2) ↔ P (9 * q) := by
  have hq := Nat.odd_iff.mp ho
  have hq3 := Nat.mod_eq_zero_of_dvd h3
  have hlow : P (1 + 24 * q) ↔ P (27 * q + 2) := by
    apply (resonantPhase_odd hp (z := 2 ^ 1 * (1 + 18 * q)) (Nat.odd_iff.mpr (by omega)) (by ring)).trans
    exact (resonantPhase_halve hp 1 _).trans
      (resonantPhase_odd hp (Nat.odd_iff.mpr (by omega)) (by ring))
  have hr : 9 * (1 + 24 * q) - 1 = 2 ^ 3 * (3 * (9 * q) + 1) := by omega
  have hc := hbelow (1 + 24 * q) (by omega) (by omega) hprice
  rw [hr] at hc
  exact hlow.symm.trans ((hc.trans (resonantPhase_halve hp 3 _)).trans
    (resonantPhase_sibling hp ((by decide : Odd 9).mul ho)))

/-- In phase two at depth zero, (g=a) and a nonconstant lower cofactor
are exactly this cylinder after admissibility. -/
def TriplingResonantDepthZeroCovered (b : ℕ) : Prop := b % 16 = 1 ∧ 1 < b

/-- One of the two small mixed edges settles every depth-zero phase-two resonant base. -/
theorem triplingAgreement_of_resonantDepthZeroCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb9 : b % 9 = 1) (hc : TriplingResonantDepthZeroCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  rcases hc with ⟨hb16, hb⟩
  obtain ⟨s, t, hbt, ht⟩ := adaptive_exists_odd_part (b - 1) (by omega)
  have hs : 4 ≤ s := by
    by_contra! hh
    apply adaptive_not_dvd_of_short hh ht
    exact ⟨b / 16, by have := Nat.mod_add_div b 16; omega⟩
  have hbase : b = 1 + 2 ^ s * t := by omega
  have h3bt : 3 ∣ 2 ^ s * t := ⟨3 * (b / 9), by have := Nat.mod_add_div b 9; omega⟩
  have h3t : 3 ∣ t :=
    (Nat.prime_three.dvd_mul.mp h3bt).resolve_left
      fun h => (by decide : ¬3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow h)
  let k := (s - 4) / 2
  let q := 3 ^ k * t
  have hq : Odd q := ((by decide : Odd 3).pow).mul ht
  have hq3 : 3 ∣ q := h3t.mul_left _
  have hPow : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
  have hPow' : (2 : ℕ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; rfl
  have hfull : W b = 1048576 * b := by
    apply le_antisymm (hW.2.1 b)
    have hh := hW.1 b
    simpa only [extendedTriplingWeight, hb16, ite_true, ite_self] using hh
  have hval : 9 * b - 1 = 2 ^ 3 * (1 + 2 ^ (s - 3) * (3 ^ 2 * t)) := by
    have hh : 9 * b = 1 + 2 ^ 3 * (1 + 2 ^ (s - 3) * (3 ^ 2 * t)) := by
      rw [hbase, show (2 : ℕ) ^ s = 2 ^ 3 * 2 ^ (s - 3) by rw [← pow_add, Nat.add_sub_of_le (by omega : 3 ≤ s)]]
      ring
    omega
  have hL := triplingRationalBridgePhase hp (n := s) (E := 0) (i := k + 1) ht (by dsimp [k]; omega)
  simp only [pow_zero, one_mul, ← hbase] at hL
  have hR := triplingRationalBridgePhase hp (n := s - 3) (E := 2) (i := (s - 3) / 2 + 1) ht rfl
  have hupper : P (9 * b - 1) ↔ P (1 + 2 ^ (s - 3) * (3 ^ 2 * t)) := by
    rw [hval]
    exact resonantPhase_halve hp 3 _
  have hcomp : 3 ^ k * t ≤ 4 ^ k * t := Nat.mul_le_mul_right _ hPow
  have htpos := ht.pos
  have hpos : 0 < (4 : ℕ) ^ k * t := by positivity
  rcases (show s = 2 * k + 4 ∨ s = 2 * k + 5 by dsimp [k]; omega) with he | he
  · have hl : P b ↔ P (3 * q) := by
      simpa [triplingMixedPhaseLabel, show s % 2 = 0 by omega, q, pow_succ, mul_left_comm, mul_assoc] using hL
    have hr : P (9 * b - 1) ↔ P (27 * q + 2) := by
      have hh := hupper.trans hR
      rw [show (s - 3) % 2 = 1 by omega] at hh
      change P (9 * b - 1) ↔ P (2 + 3 ^ ((s - 3) / 2 + 1 + 2) * t) at hh
      rw [show (s - 3) / 2 + 1 + 2 = k + 3 by omega] at hh
      rw [show 27 * q + 2 = 2 + 3 ^ (k + 3) * t by dsimp [q]; rw [pow_add]; ring]
      exact hh
    have hsize : 1 + 12 * q < b := by
      have htarget : b = 1 + 16 * (4 ^ k * t) := by
        rw [hbase, he, pow_add, hPow']
        ring
      rw [htarget]
      dsimp [q]
      omega
    have hprice : W (1 + 12 * q) < W b := by
      rw [hfull]
      exact (hW.2.1 _).trans_lt (Nat.mul_lt_mul_of_pos_left hsize (by decide))
    exact hl.trans ((triplingPositive_firstSmallEdge hp hq hq3 hprice hbelow).trans hr.symm)
  · have hl : P b ↔ P (27 * q + 2) := by
      rw [show s % 2 = 1 by omega] at hL
      change P b ↔ P (2 + 3 ^ (k + 1 + 2) * t) at hL
      rw [show 27 * q + 2 = 2 + 3 ^ (k + 1 + 2) * t by dsimp [q]; rw [show k + 1 + 2 = k + 3 by omega, pow_add]; ring]
      exact hL
    have hr : P (9 * b - 1) ↔ P (9 * q) := by
      have hh := hupper.trans hR
      rw [show (s - 3) % 2 = 0 by omega, show (s - 3) / 2 + 1 = k + 2 by omega] at hh
      simpa [triplingMixedPhaseLabel, q, pow_add, mul_left_comm, mul_assoc] using hh
    have hsize : 1 + 24 * q < b := by
      have htarget : b = 1 + 32 * (4 ^ k * t) := by
        rw [hbase, he, pow_add, hPow']
        ring
      rw [htarget]
      dsimp [q]
      omega
    have hprice : W (1 + 24 * q) < W b := by
      rw [hfull]
      exact (hW.2.1 _).trans_lt (Nat.mul_lt_mul_of_pos_left hsize (by decide))
    exact hl.trans ((triplingPositive_secondSmallEdge hp hq hq3 hprice hbelow).trans hr.symm)

#print axioms triplingPositive_firstSmallEdge
#print axioms triplingPositive_secondSmallEdge
#print axioms triplingAgreement_of_resonantDepthZeroCovered

end CollatzConjecture
