import Collatz.Ledger.MinimumScoreEvenArrival
import Erdos1135.Tao.Syracuse.OffsetInjectivity

/-! # Arithmetic of the odd-step score phases -/

namespace CollatzConjecture

open Function Erdos1135.Tao

private theorem shortcut_halving_path_for_phase (z k : ℕ) :
    shortcutStep^[k] (2 ^ k * z) = z ∧ shortcutOddCount k (2 ^ k * z) = 0 := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    have hshape : 2 ^ (k + 1) * z = 2 * (2 ^ k * z) := by rw [pow_succ]; ring
    have he : Even (2 ^ (k + 1) * z) := hshape.symm ▸ even_two_mul (2 ^ k * z)
    have hstep : shortcutStep (2 ^ (k + 1) * z) = 2 ^ k * z := by
      rw [shortcutStep, ite_eq_left he, hshape]
      omega
    exact ⟨by rw [iterate_succ_apply, hstep, ih.1],
      by rw [shortcutOddCount, ite_eq_left he, add_zero, hstep, ih.2]⟩

/-- An odd affine transition realizes exactly one odd input in the
specified shortcut clock. -/
theorem shortcut_odd_return_of_affine {n z e : ℕ} (hn : Odd n) (he : 0 < e)
    (haffine : 3 * n + 1 = 2 ^ e * z) :
    shortcutStep^[e] n = z ∧ shortcutOddCount e n = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hnot := Nat.not_even_iff_odd.mpr hn
  have hstep : shortcutStep n = 2 ^ k * z := by
    rw [shortcutStep, ite_eq_right hnot, haffine,
      show 2 ^ (k + 1) * z = 2 * (2 ^ k * z) by rw [pow_succ]; ring]
    omega
  obtain ⟨hfinish, hcount⟩ := shortcut_halving_path_for_phase z k
  exact ⟨by rw [iterate_succ_apply, hstep, hfinish],
    by rw [shortcutOddCount, ite_eq_right hnot, hstep, hcount, zero_add]⟩

/-- The next odd Syracuse label is attained at the valuation clock, with
exactly one odd input in the shortcut prefix. -/
theorem shortcut_syracuse_return {n : ℕ} (hn : Odd n) :
    shortcutStep^[syracuseExponent n] n = syracuse n ∧
      shortcutOddCount (syracuseExponent n) n = 1 :=
  shortcut_odd_return_of_affine hn (syracuseExponent_pos_of_odd hn)
    (two_pow_syracuseExponent_mul_syracuse n).symm

/-- The next odd Syracuse label is always prime to three. -/
theorem syracuse_phase_unit (n : ℕ) : ¬ 3 ∣ syracuse n := by
  rintro ⟨k, hk⟩
  have ha := two_pow_syracuseExponent_mul_syracuse n
  rw [hk, show 2 ^ syracuseExponent n * (3 * k) = 3 * (2 ^ syracuseExponent n * k) by ring] at ha
  omega

/-- Removing the single odd return preserves the unbounded component. -/
theorem hasUnboundedOrbit_syracuse_iff_of_odd {n : ℕ} (hn : Odd n) :
    HasUnboundedOrbit (syracuse n) ↔ HasUnboundedOrbit n := by
  have h := hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := syracuseExponent n) (u := 0)
    (n := n) (r := syracuse n) (by simpa using (shortcut_syracuse_return hn).1)
  simpa only [hasUnboundedOrbit_iff_not_hasBoundedOrbit] using not_congr h.symm

/-- The score changes by `3/2^e` across the actual next odd return. -/
theorem shortcutLimitScore_syracuse_eq {n : ℕ} (hn : Odd n) (hu : HasUnboundedOrbit n) :
    shortcutLimitScore (syracuse n) =
      ((3 : ℝ) / (2 : ℝ) ^ syracuseExponent n) * shortcutLimitScore n := by
  obtain ⟨hfinish, hcount⟩ := shortcut_syracuse_return hn
  simpa only [hfinish, hcount, pow_one] using
    shortcutLimitScore_iterate_eq_gain_mul hn.pos hu (syracuseExponent n)

/-- The score of an even start halves at the first shortcut step. -/
theorem shortcutLimitScore_even_step {n : ℕ} (hn : 0 < n) (he : Even n) (hu : HasUnboundedOrbit n) :
    shortcutLimitScore (shortcutStep n) = (1 / 2 : ℝ) * shortcutLimitScore n := by
  simpa [shortcutOddCount, he] using shortcutLimitScore_iterate_eq_gain_mul hn hu 1

/-- On a unit target, this residue table gives the least exponent of an odd
unit parent. The default branch is used for residue seven. -/
def leastOddUnitParentExponent (z : ℕ) : ℕ :=
  if z % 9 = 2 ∨ z % 9 = 8 then 1
  else if z % 9 = 1 ∨ z % 9 = 4 then 2
  else if z % 9 = 5 then 3
  else 4

/-- A positive exponent gives an odd unit parent precisely when the
scaled target is four or seven modulo nine. -/
theorem exists_syracuse_odd_unit_parent_at_exponent_iff {z e : ℕ} (hz : Odd z) (he : 0 < e) :
    (∃ u, Odd u ∧ ¬ 3 ∣ u ∧ syracuse u = z ∧ syracuseExponent u = e) ↔
      (2 ^ e * z) % 9 = 4 ∨ (2 ^ e * z) % 9 = 7 := by
  constructor
  · rintro ⟨u, _, hunit, hfinish, hclock⟩
    have ha := two_pow_syracuseExponent_mul_syracuse u
    rw [hfinish, hclock] at ha
    have hu : u % 3 ≠ 0 := fun h => hunit (Nat.dvd_of_mod_eq_zero h)
    omega
  · intro hmod
    let P := 2 ^ e * z
    let u := (P - 1) / 3
    change P % 9 = 4 ∨ P % 9 = 7 at hmod
    have hP : Even P := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      refine ⟨2 ^ k * z, ?_⟩
      dsimp only [P]
      rw [hk, pow_succ]
      ring
    have ha : 3 * u + 1 = P := by dsimp only [u]; omega
    have hou : Odd u := Nat.odd_iff.mpr (by have h := Nat.even_iff.mp hP; omega)
    have hunit : ¬ 3 ∣ u := by
      rintro ⟨k, hk⟩
      omega
    have htotal := (two_pow_syracuseExponent_mul_syracuse u).trans ha
    obtain ⟨hclock, hfinish⟩ := two_pow_mul_odd_cancel (syracuse_odd u) hz htotal
    exact ⟨u, hou, hunit, hfinish, hclock⟩

private theorem leastOddUnitParentExponent_table : ∀ r : Fin 9, r.val % 3 ≠ 0 →
    let k := leastOddUnitParentExponent r.val
    0 < k ∧ k ≤ 4 ∧ ((2 ^ k * r.val) % 9 = 4 ∨ (2 ^ k * r.val) % 9 = 7) ∧
      ∀ e : Fin 5, 0 < e.val → e.val < k → ¬ ((2 ^ e.val * r.val) % 9 = 4 ∨ (2 ^ e.val * r.val) % 9 = 7) :=
  by decide

private theorem leastOddUnitParentExponent_spec {z : ℕ} (hz : ¬ 3 ∣ z) :
    let k := leastOddUnitParentExponent z
    0 < k ∧ k ≤ 4 ∧ ((2 ^ k * z) % 9 = 4 ∨ (2 ^ k * z) % 9 = 7) ∧
      ∀ e : ℕ, 0 < e → e < k → ¬ ((2 ^ e * z) % 9 = 4 ∨ (2 ^ e * z) % 9 = 7) := by
  let r : Fin 9 := ⟨z % 9, Nat.mod_lt _ (by decide)⟩
  have hr : r.val % 3 ≠ 0 := by
    change z % 9 % 3 ≠ 0
    rw [Nat.mod_mod_of_dvd z (by decide : 3 ∣ 9)]
    exact fun hm => hz (Nat.dvd_of_mod_eq_zero hm)
  have hmin_eq : leastOddUnitParentExponent z = leastOddUnitParentExponent r.val := by
    simp only [leastOddUnitParentExponent, r, Nat.mod_mod]
  have hzmod : z ≡ r.val [MOD 9] := by
    change z % 9 = (z % 9) % 9
    simp
  have hprod (e : ℕ) : (2 ^ e * z) % 9 = (2 ^ e * r.val) % 9 := hzmod.mul_left (2 ^ e)
  obtain ⟨hpos, hbound, hlegal, hmin⟩ := leastOddUnitParentExponent_table r hr
  dsimp only
  rw [hmin_eq]
  refine ⟨hpos, hbound, by rw [hprod]; exact hlegal, ?_⟩
  intro e he hlt
  rw [hprod]
  exact hmin ⟨e, by omega⟩ he hlt

/-- The odd unit parent exponent from the residue table is in `1,...,4`. -/
theorem leastOddUnitParentExponent_bounds {z : ℕ} (hz : ¬ 3 ∣ z) :
    0 < leastOddUnitParentExponent z ∧ leastOddUnitParentExponent z ≤ 4 := by
  obtain ⟨hpos, hbound, _, _⟩ := leastOddUnitParentExponent_spec hz
  exact ⟨hpos, hbound⟩

/-- The least exponent in the residue table is realized by an actual odd
unit parent. -/
theorem exists_syracuse_odd_unit_parent_least_exponent {z : ℕ} (hz : Odd z) (hzunit : ¬ 3 ∣ z) :
    ∃ u, Odd u ∧ ¬ 3 ∣ u ∧ syracuse u = z ∧ syracuseExponent u = leastOddUnitParentExponent z := by
  obtain ⟨hpos, _, hlegal, _⟩ := leastOddUnitParentExponent_spec hzunit
  exact (exists_syracuse_odd_unit_parent_at_exponent_iff hz hpos).2 hlegal

/-- Every actual odd unit parent has exponent at least the table value. -/
theorem leastOddUnitParentExponent_le_of_syracuse_eq {z u : ℕ} (hu : Odd u) (huunit : ¬ 3 ∣ u)
    (hfinish : syracuse u = z) : leastOddUnitParentExponent z ≤ syracuseExponent u := by
  have hz : Odd z := hfinish ▸ syracuse_odd u
  have hzunit : ¬ 3 ∣ z := hfinish ▸ syracuse_phase_unit u
  have hpos := syracuseExponent_pos_of_odd hu
  obtain ⟨_, _, _, hmin⟩ := leastOddUnitParentExponent_spec hzunit
  by_contra! hsmall
  exact hmin _ hpos hsmall ((exists_syracuse_odd_unit_parent_at_exponent_iff hz hpos).1
    ⟨u, hu, huunit, hfinish, rfl⟩)

end CollatzConjecture
