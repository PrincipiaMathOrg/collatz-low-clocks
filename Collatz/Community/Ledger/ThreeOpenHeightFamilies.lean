import Collatz.Community.Ledger.ThreeRowsOriginalStatus

/-!
# Which whole heights still require callbacks at the original Three rank?

The three finite sets below record the own heights for which the ledger has
no full-height callback at `TriplingNineStackedThree.rank`. A member can
already have a callback on its particular cofactor. The underlying coverage
proofs and their credits are in `ThreeRowsOriginalStatus`.

The wall computations catalogued there concern finite cofactor splits with
Bottom helpers. They report walls on row 224 at 3–18, on row 303 at 4–36,
38 and 40, and on row 314 at 1–37. At 314/39 that source reports a dyadic
wall and leaves mixed splits open. It leaves 224/19, 224/21 and 314/41
undecided for that method. These computations play no part in the proof.
-/

namespace CollatzConjecture.ThreeOpenHeightFamilies

open Function TriplingNineStackedThree

def open224 : Finset ℕ := Finset.Icc 3 19 ∪ {21}
def open303 : Finset ℕ := Finset.Icc 4 36 ∪ {38, 40}
def open314 : Finset ℕ := Finset.Icc 1 37 ∪ {39, 41}

/-- The parent lies on a bottom row and its own height appears in that row's table. -/
def OpenFamily (b : ℕ) : Prop :=
  (b % 288 = 244 ∧ padicValNat 2 (56 + 72 * (b / 288)) ∈ open224) ∨
  (b % 144 = 91 ∧ padicValNat 2 (272 + 432 * (b / 144)) ∈ open303) ∨
  (b % 288 = 82 ∧ padicValNat 2 (46 + 162 * (b / 288)) ∈ open314)

instance (b : ℕ) : Decidable (OpenFamily b) := by
  unfold OpenFamily
  infer_instance

theorem table_sizes : (open224.card, open303.card, open314.card) = (18, 35, 39) := by decide

theorem row224 (k : ℕ) : OpenFamily (244 + 288 * k) ↔
    padicValNat 2 (56 + 72 * k) ∈ open224 := by
  unfold OpenFamily
  rw [show (244 + 288 * k) / 288 = k by omega]
  simp [
    show (244 + 288 * k) % 288 = 244 by omega,
    show (244 + 288 * k) % 144 ≠ 91 by omega]

theorem row303 (k : ℕ) : OpenFamily (91 + 144 * k) ↔
    padicValNat 2 (272 + 432 * k) ∈ open303 := by
  unfold OpenFamily
  rw [show (91 + 144 * k) / 144 = k by omega]
  simp [
    show (91 + 144 * k) % 288 ≠ 244 by omega,
    show (91 + 144 * k) % 144 = 91 by omega,
    show (91 + 144 * k) % 288 ≠ 82 by omega]

theorem row314 (k : ℕ) : OpenFamily (82 + 288 * k) ↔
    padicValNat 2 (46 + 162 * k) ∈ open314 := by
  unfold OpenFamily
  rw [show (82 + 288 * k) / 288 = k by omega]
  simp [
    show (82 + 288 * k) % 144 ≠ 91 by omega,
    show (82 + 288 * k) % 288 = 82 by omega]

/-- An odd stride allows every 2-adic valuation on the affine progression. -/
private theorem hitValuation (c m s d : ℕ) (hm : 0 < m) (hodd : m.Coprime 2) :
    ∃ k : ℕ, padicValNat 2 (2^s * (c + m*k)) = s+d := by
  obtain ⟨x, hx, hy⟩ := Nat.chineseRemainder (hodd.pow_right (d + 1)) c (2^d)
  let y := x + m * (2^(d+1) * (c+2^d))
  have hbound : c + 2^d ≤ y := calc
    c + 2^d ≤ 2^(d+1) * (c+2^d) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    _ ≤ m * (2^(d+1) * (c+2^d)) := Nat.le_mul_of_pos_left _ hm
    _ ≤ y := Nat.le_add_left _ _
  have hx' : y ≡ c [MOD m] := Nat.add_modulus_mul_modEq_iff.mpr hx
  have hy' : y ≡ 2^d [MOD 2^(d+1)] := by
    simpa [y, Nat.mul_left_comm m] using hy
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' ((Nat.le_add_right c _).trans hbound)).mp hx'.symm
  obtain ⟨l, hl⟩ := (Nat.modEq_iff_dvd' ((Nat.le_add_left (2^d) _).trans hbound)).mp hy'.symm
  have hfactor : c + m*k = 2^d * (1 + 2*l) := calc
    c + m*k = y := by rw [← hk, Nat.add_comm, Nat.sub_add_cancel ((Nat.le_add_right c _).trans hbound)]
    _ = 2^d + 2^(d+1)*l := by
      rw [← hl, Nat.add_comm, Nat.sub_add_cancel ((Nat.le_add_left (2^d) _).trans hbound)]
    _ = _ := by rw [pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  exact ⟨k, show padicValNat 2 (2^s * (c + m*k)) = s+d from by
    rw [Nat.padicValNat_def, hfactor, ← Nat.mul_assoc, ← pow_add,
      Nat.multiplicity_mul (Nat.two_pow_pos _).ne' (by omega),
      Nat.multiplicity_prime_pow,
      multiplicity_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 1+2*l), Nat.add_zero]⟩

theorem exists_height224 {a : ℕ} (ha : 3 ≤ a) :
    ∃ k : ℕ, padicValNat 2 (56 + 72*k) = a := by
  simpa only [Nat.mul_add, ← Nat.mul_assoc, Nat.reducePow, Nat.reduceMul, Nat.add_sub_of_le ha]
    using hitValuation 7 9 3 (a-3) (by decide) (by decide)

theorem exists_height303 {a : ℕ} (ha : 4 ≤ a) :
    ∃ i : ℕ, padicValNat 2 (272 + 432*i) = a := by
  simpa only [Nat.mul_add, ← Nat.mul_assoc, Nat.reducePow, Nat.reduceMul, Nat.add_sub_of_le ha]
    using hitValuation 17 27 4 (a-4) (by decide) (by decide)

theorem exists_height314 {a : ℕ} (ha : 1 ≤ a) :
    ∃ k : ℕ, padicValNat 2 (46 + 162*k) = a := by
  simpa only [Nat.mul_add, ← Nat.mul_assoc, Nat.reducePow, Nat.reduceMul, Nat.add_sub_of_le ha]
    using hitValuation 23 81 1 (a-1) (by decide) (by decide)

private theorem ownHeight {x d : ℕ} (hx : x ≠ 0) (hd : 2 ^ d ∣ x) :
    ∃ m, m % 2 = 1 ∧ x = 2 ^ padicValNat 2 x * m ∧ d ≤ padicValNat 2 x := by
  have odd := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hx
  refine ⟨x.divMaxPow 2, by omega, ?_, ?_⟩
  · simpa only [Nat.mul_comm] using (Nat.divMaxPow_mul_pow_padicValNat 2 x).symm
  · simpa only [Nat.padicValNat_def] using (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hx).mp hd

/-- Callbacks on the listed whole-height families suffice at the original Three rank. -/
theorem collatz_of_openFamily
    (cb : ∀ b, OpenFamily b → TriplingAgreementBelowWith rank ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1))) :
    ∀ n > 0, ∃ m : ℕ, collatzStep^[m] n = 1 := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
    (reachesOne_iff_shortcut x).trans
      ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut (shortcutStep x)).symm)
  intro n pos
  refine TriplingNineStackedThree.collatz_of ?_ n pos
  intro b _ _ _ bot below
  by_cases ho : OpenFamily b
  · exact cb b ho below
  rcases bot with hb | hb | hb
  · obtain ⟨k, rfl⟩ : ∃ k, b = 244 + 288 * k := ⟨b / 288, by omega⟩
    obtain ⟨m, hm, fac, lower⟩ := ownHeight (x := 56 + 72 * k) (d := 3)
      (by omega) (by norm_num; omega)
    have closed := mt (row224 k).mpr ho
    simp only [open224, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at closed
    exact ThreeRowsOriginalStatus.q224_funded hp k _ m hm fac (by omega) below
  · obtain ⟨k, rfl⟩ : ∃ k, b = 91 + 144 * k := ⟨b / 144, by omega⟩
    obtain ⟨m, hm, fac, lower⟩ := ownHeight (x := 272 + 432 * k) (d := 4)
      (by omega) (by norm_num; omega)
    have closed := mt (row303 k).mpr ho
    simp only [open303, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at closed
    exact ThreeRowsOriginalStatus.q303_funded hp k _ m hm fac (by omega) below
  · obtain ⟨k, rfl⟩ : ∃ k, b = 82 + 288 * k := ⟨b / 288, by omega⟩
    obtain ⟨m, hm, fac, lower⟩ := ownHeight (x := 46 + 162 * k) (d := 1)
      (by omega) (by norm_num; omega)
    have closed := mt (row314 k).mpr ho
    simp only [open314, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at closed
    exact ThreeRowsOriginalStatus.q314_funded hp k _ m hm fac (by omega) below

#print axioms collatz_of_openFamily

end CollatzConjecture.ThreeOpenHeightFamilies
