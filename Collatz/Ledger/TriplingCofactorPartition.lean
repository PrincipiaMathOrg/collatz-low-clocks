import Collatz.Ledger.WeightedTriplingDescent
import Erdos1135.Tao.Syracuse.OffsetInjectivity

namespace CollatzConjecture

open Function

/-- The odd residue modulo eighteen paired with each binary exponent modulo six. -/
def triplingCofactorResidue (r : Fin 6) : ℕ :=
  ([1, 5, 7, 17, 13, 11] : List ℕ).get r

private theorem triplingCofactor_table :
    ∀ (r : Fin 6) (t : Fin 18), t.val % 2 = 1 → (2 ^ r.val * t.val) % 9 = 1 →
      t.val = triplingCofactorResidue r := by decide

private theorem triplingCofactor_table_good :
    ∀ r : Fin 6, triplingCofactorResidue r % 2 = 1 ∧
      (2 ^ r.val * triplingCofactorResidue r) % 9 = 1 := by decide

private theorem triplingCofactor_pow (q r : ℕ) : Nat.ModEq 9 (2 ^ (6 * q + r)) (2 ^ r) := by
  have h64 : Nat.ModEq 9 (2 ^ 6) 1 := by decide
  have hhead : Nat.ModEq 9 (2 ^ (6 * q)) 1 := by
    simpa only [pow_mul, one_pow] using h64.pow q
  simpa only [pow_add, one_mul] using hhead.mul_right (2 ^ r)

private theorem triplingCofactor_odd (r : Fin 6) (j : ℕ) :
    Odd (triplingCofactorResidue r + 18 * j) := by
  have hr := (triplingCofactor_table_good r).1
  apply Nat.odd_iff.mpr
  omega

/-- Every row in the cofactor partition gives a positive admissible base. -/
theorem triplingCofactor_row_admissible (q j : ℕ) (r : Fin 6) :
    let b := 2 ^ (6 * q + r.val) * (triplingCofactorResidue r + 18 * j)
    0 < b ∧ b % 9 = 1 := by
  have hu := (triplingCofactor_odd r j).pos
  have hm : Nat.ModEq 9 (triplingCofactorResidue r + 18 * j) (triplingCofactorResidue r) := by
    change (triplingCofactorResidue r + 18 * j) % 9 = triplingCofactorResidue r % 9
    omega
  have he := (triplingCofactor_pow q r.val).mul hm
  change (2 ^ (6 * q + r.val) * (triplingCofactorResidue r + 18 * j)) % 9 =
    (2 ^ r.val * triplingCofactorResidue r) % 9 at he
  exact ⟨by positivity, he.trans (triplingCofactor_table_good r).2⟩

/-- Every positive admissible base has a cofactor in one of the six rows. -/
theorem triplingCofactor_partition {b : ℕ} (hb : 0 < b) (hb9 : b % 9 = 1) :
    ∃ (q : ℕ) (r : Fin 6) (j : ℕ),
      b = 2 ^ (6 * q + r.val) * (triplingCofactorResidue r + 18 * j) := by
  obtain ⟨d, u, hdu, hu⟩ := adaptive_exists_odd_part b hb
  let q := d / 6
  let r : Fin 6 := ⟨d % 6, Nat.mod_lt _ (by decide)⟩
  let t : Fin 18 := ⟨u % 18, Nat.mod_lt _ (by decide)⟩
  let j := u / 18
  have hd : d = 6 * q + r.val := by
    exact (Nat.mod_add_div d 6).symm.trans (Nat.add_comm _ _)
  have hodd : t.val % 2 = 1 := by
    change (u % 18) % 2 = 1
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 18 by decide)]
    exact Nat.odd_iff.mp hu
  have hm : Nat.ModEq 9 u t.val := by
    change u % 9 = (u % 18) % 9
    exact (Nat.mod_mod_of_dvd _ (show 9 ∣ 18 by decide)).symm
  have hd9 : Nat.ModEq 9 (2 ^ d) (2 ^ r.val) := hd.symm ▸ triplingCofactor_pow q r.val
  have he := hd9.mul hm
  change (2 ^ d * u) % 9 = (2 ^ r.val * t.val) % 9 at he
  have ht9 : (2 ^ r.val * t.val) % 9 = 1 :=
    he.symm.trans ((congrArg (· % 9) hdu).symm.trans hb9)
  have ht := triplingCofactor_table r t hodd ht9
  have hU : u = triplingCofactorResidue r + 18 * j := by
    have hsum : t.val + 18 * j = u := Nat.mod_add_div u 18
    rw [ht] at hsum
    exact hsum.symm
  exact ⟨q, r, j, by rw [hdu, hd, hU]⟩

/-- The quotient, exponent residue and cofactor quotient are unique. -/
theorem triplingCofactor_partition_unique {q j q' j' : ℕ} {r r' : Fin 6}
    (h : 2 ^ (6 * q + r.val) * (triplingCofactorResidue r + 18 * j) =
      2 ^ (6 * q' + r'.val) * (triplingCofactorResidue r' + 18 * j')) :
    q = q' ∧ r = r' ∧ j = j' := by
  obtain ⟨hd, hu⟩ := Erdos1135.Tao.two_pow_mul_odd_cancel
    (triplingCofactor_odd r j) (triplingCofactor_odd r' j') h
  have hr := r.isLt
  have hr' := r'.isLt
  have hq : q = q' := by omega
  have he : r = r' := Fin.ext (by omega)
  subst r'
  exact ⟨hq, rfl, by omega⟩

private theorem triplingCofactor_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a x : ℕ} (h : shortcutStep^[n] a = x) : P a ↔ P x := by
  subst x
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Removing the binary factor on the lower arm fixes the exact upper phase index. -/
theorem triplingCofactor_normalized {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b d u : ℕ} (h : b = 2 ^ d * u) (hu : 0 < u) :
    (P b ↔ P (9 * b - 1)) ↔ (P u ↔ P (3 ^ (d + 2) * u - 1)) := by
  subst b
  have hq : 9 * (2 ^ d * u) = 2 ^ d * (9 * u) := Nat.mul_left_comm _ _ _
  have he : (3 : ℕ) ^ d * (9 * u) = 3 ^ (d + 2) * u := by
    rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide, Nat.mul_assoc]
  have hupper : shortcutStep^[d] (9 * (2 ^ d * u) - 1) = 3 ^ (d + 2) * u - 1 := by
    rw [hq, ← he]
    exact adaptive_odd_shift d (9 * u) (Nat.mul_pos (by decide) hu)
  exact iff_congr (triplingCofactor_label hp (shortcutFork_halvings d u)) (triplingCofactor_label hp hupper)

/-- Division by sixty-four preserves the admissible odd cofactor and removes six phase indices. -/
theorem triplingCofactor_dropSix {b d u : ℕ} (hb : 0 < b) (hb9 : b % 9 = 1)
    (hd : 6 ≤ d) (h : b = 2 ^ d * u) :
    b / 64 = 2 ^ (d - 6) * u ∧ (b / 64) % 9 = 1 ∧ b / 64 < b ∧
      d + 2 = (d - 6 + 2) + 6 := by
  have hf : b = 64 * (2 ^ (d - 6) * u) := by
    calc
      b = 2 ^ d * u := h
      _ = (2 : ℕ) ^ (6 + (d - 6)) * u := congrArg (fun t => 2 ^ t * u) (by omega)
      _ = _ := by rw [pow_add, show (2 : ℕ) ^ 6 = 64 by decide, Nat.mul_assoc]
  have hdiv : b / 64 = 2 ^ (d - 6) * u := by omega
  have hm : b = 64 * (b / 64) := by rw [hdiv]; exact hf
  have hc9 : (b / 64) % 9 = 1 := by
    have he : Nat.ModEq 9 (64 * (b / 64)) (b / 64) := by
      simpa only [one_mul] using (by decide : Nat.ModEq 9 64 1).mul_right (b / 64)
    change (64 * (b / 64)) % 9 = (b / 64) % 9 at he
    exact he.symm.trans ((congrArg (· % 9) hm).symm.trans hb9)
  exact ⟨hdiv, hc9, by omega, by omega⟩

/-- A base outside the four deep classes has binary exponent below forty. -/
theorem triplingCofactor_depth_lt_of_not_deep {b d u : ℕ} (h : b = 2 ^ d * u)
    (hshallow : ¬ TriplingDeep b) : d < 40 := by
  by_contra! hd
  apply hshallow
  left
  rw [h]
  exact (Nat.pow_dvd_pow 2 hd).trans (dvd_mul_right _ _)

#print axioms triplingCofactor_row_admissible
#print axioms triplingCofactor_partition
#print axioms triplingCofactor_partition_unique
#print axioms triplingCofactor_normalized
#print axioms triplingCofactor_dropSix
#print axioms triplingCofactor_depth_lt_of_not_deep

end CollatzConjecture
