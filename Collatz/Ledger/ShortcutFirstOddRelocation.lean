import Collatz.Ledger.MinimumScorePhaseArithmetic
import Collatz.Ledger.SyracuseSiblingRepair

/-! # Balanced relocation of the first odd shortcut input -/

namespace CollatzConjecture

open Erdos1135.Tao Function

private theorem shortcut_halving_prefix_for_relocation (i x : ℕ) :
    shortcutStep^[i] (2 ^ i * x) = x ∧ shortcutOddCount i (2 ^ i * x) = 0 := by
  induction i with
  | zero => simp [shortcutOddCount]
  | succ i ih =>
    have hshape : 2 ^ (i + 1) * x = 2 * (2 ^ i * x) := by rw [pow_succ]; ring
    have he : Even (2 ^ (i + 1) * x) := hshape.symm ▸ even_two_mul (2 ^ i * x)
    have hstep : shortcutStep (2 ^ (i + 1) * x) = 2 ^ i * x := by
      rw [shortcutStep, ite_eq_left he, hshape]
      omega
    exact ⟨by rw [iterate_succ_apply, hstep, ih.1],
      by rw [shortcutOddCount, ite_eq_left he, add_zero, hstep, ih.2]⟩

/-- An even prefix followed by an odd affine hit has one odd input at the
specified position. -/
theorem shortcut_oneOddPrefix_of_dyadic_affine {i e x y : ℕ} (hx : Odd x) (he : 0 < e)
    (ha : 3 * x + 1 = 2 ^ e * y) :
    (shortcutStep^[i] (2 ^ i * x) = x ∧ shortcutOddCount i (2 ^ i * x) = 0) ∧
      (shortcutStep^[i + e] (2 ^ i * x) = y ∧ shortcutOddCount (i + e) (2 ^ i * x) = 1) := by
  have hprefix := shortcut_halving_prefix_for_relocation i x
  have hodd := shortcut_odd_return_of_affine hx he ha
  refine ⟨hprefix, ?_, ?_⟩
  · rw [Nat.add_comm i e, iterate_add_apply, hprefix.1, hodd.1]
  · rw [shortcutOddCount_add, hprefix.1, hprefix.2, hodd.2]

private theorem shortcut_firstOddRelocation_left_shape (k u : ℕ) :
    (2 : ℕ) ^ (k + 4) * (2 * u + 1) = 2 ^ k * (32 * u + 16) := by
  rw [pow_add]
  norm_num
  ring

private theorem shortcut_firstOddRelocation_center_shape (k u : ℕ) :
    (2 : ℕ) ^ (k + 2) * (8 * u + 5) = 2 ^ k * (32 * u + 20) := by
  rw [pow_add]
  norm_num
  ring

/-- Each start in the triple has exactly one odd input and the same actual
endpoint at the common shortcut clock `k+5`. -/
theorem shortcut_firstOddRelocation_paths (k u : ℕ) :
    (shortcutStep^[k + 5] (2 ^ k * (32 * u + 16)) = 3 * u + 2 ∧
      shortcutOddCount (k + 5) (2 ^ k * (32 * u + 16)) = 1) ∧
    (shortcutStep^[k + 5] (2 ^ k * (32 * u + 20)) = 3 * u + 2 ∧
      shortcutOddCount (k + 5) (2 ^ k * (32 * u + 20)) = 1) ∧
    (shortcutStep^[k + 5] (2 ^ k * (32 * u + 21)) = 3 * u + 2 ∧
      shortcutOddCount (k + 5) (2 ^ k * (32 * u + 21)) = 1) := by
  have hL := shortcut_oneOddPrefix_of_dyadic_affine (i := k + 4) (e := 1)
    (x := 2 * u + 1) (y := 3 * u + 2) (Nat.odd_iff.mpr (by omega)) (by decide) (by omega)
  have hC := shortcut_oneOddPrefix_of_dyadic_affine (i := k + 2) (e := 3)
    (x := 8 * u + 5) (y := 3 * u + 2) (Nat.odd_iff.mpr (by omega)) (by decide) (by omega)
  have hR := shortcut_oneOddPrefix_of_dyadic_affine (i := k) (e := 5)
    (x := 32 * u + 21) (y := 3 * u + 2) (Nat.odd_iff.mpr (by omega)) (by decide) (by omega)
  refine ⟨?_, ?_, hR.2⟩
  · simpa only [shortcut_firstOddRelocation_left_shape, show k + 4 + 1 = k + 5 by omega] using hL.2
  · simpa only [shortcut_firstOddRelocation_center_shape, show k + 2 + 3 = k + 5 by omega] using hC.2

/-- The positions of the unique odd inputs are respectively `k+4`, `k+2`
and `k` for the increasing triple. -/
theorem shortcut_firstOddRelocation_positions (k u : ℕ) :
    (shortcutStep^[k + 4] (2 ^ k * (32 * u + 16)) = 2 * u + 1 ∧
      shortcutOddCount (k + 4) (2 ^ k * (32 * u + 16)) = 0) ∧
    (shortcutStep^[k + 2] (2 ^ k * (32 * u + 20)) = 8 * u + 5 ∧
      shortcutOddCount (k + 2) (2 ^ k * (32 * u + 20)) = 0) ∧
    (shortcutStep^[k] (2 ^ k * (32 * u + 21)) = 32 * u + 21 ∧
      shortcutOddCount k (2 ^ k * (32 * u + 21)) = 0) := by
  refine ⟨?_, ?_, shortcut_halving_prefix_for_relocation k (32 * u + 21)⟩
  · simpa only [shortcut_firstOddRelocation_left_shape] using
      shortcut_halving_prefix_for_relocation (k + 4) (2 * u + 1)
  · simpa only [shortcut_firstOddRelocation_center_shape] using
      shortcut_halving_prefix_for_relocation (k + 2) (8 * u + 5)

/-- All three actual first odd arrivals coincide, including when the common
height at clock `k+5` is even. -/
theorem shortcut_firstOddRelocation_odd_landing (k u : ℕ) :
    let t := k + syracuseExponent (32 * u + 21)
    let y := syracuse (32 * u + 21)
    Odd y ∧
    (shortcutStep^[t] (2 ^ k * (32 * u + 16)) = y ∧
      shortcutOddCount t (2 ^ k * (32 * u + 16)) = 1) ∧
    (shortcutStep^[t] (2 ^ k * (32 * u + 20)) = y ∧
      shortcutOddCount t (2 ^ k * (32 * u + 20)) = 1) ∧
    (shortcutStep^[t] (2 ^ k * (32 * u + 21)) = y ∧
      shortcutOddCount t (2 ^ k * (32 * u + 21)) = 1) := by
  dsimp
  let a := 2 * u + 1
  let b := 8 * u + 5
  let c := 32 * u + 21
  have hab : 4 * a + 1 = b := by dsimp [a, b]; omega
  have hbc : 4 * b + 1 = c := by dsimp [b, c]; omega
  have hAB := syracuse_four_mul_add_one_eq a
  have hBC := syracuse_four_mul_add_one_eq b
  rw [hab] at hAB
  rw [hbc] at hBC
  have hclockL : k + 4 + syracuseExponent a = k + syracuseExponent c := by
    rw [hBC.2, hAB.2]
    omega
  have hclockC : k + 2 + syracuseExponent b = k + syracuseExponent c := by
    rw [hBC.2]
    omega
  have ho (v : ℕ) (hv : Odd v) (i : ℕ) := shortcut_oneOddPrefix_of_dyadic_affine (i := i)
    hv (syracuseExponent_pos_of_odd hv) (two_pow_syracuseExponent_mul_syracuse v).symm
  have hL := (ho a (Nat.odd_iff.mpr (by dsimp [a]; omega)) (k + 4)).2
  have hC := (ho b (Nat.odd_iff.mpr (by dsimp [b]; omega)) (k + 2)).2
  have hR := (ho c (Nat.odd_iff.mpr (by dsimp [c]; omega)) k).2
  rw [hclockL, ← hAB.1, ← hBC.1] at hL
  rw [hclockC, ← hBC.1] at hC
  refine ⟨syracuse_odd c, ?_, ?_, hR⟩
  · simpa only [a, c, shortcut_firstOddRelocation_left_shape] using hL
  · simpa only [b, c, shortcut_firstOddRelocation_center_shape] using hC

private theorem two_pow_mod_three_for_relocation (k : ℕ) :
    (2 : ℕ) ^ k % 3 = 1 ∨ (2 : ℕ) ^ k % 3 = 2 := by
  induction k with
  | zero => exact Or.inl (by decide)
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> simp [h]

/-- The spacings are `4*2^k` and `2^k`, so the center is an exact weighted
mean. The three starts occupy different residues modulo three. -/
theorem shortcut_firstOddRelocation_geometry (k u : ℕ) :
    let q := (2 : ℕ) ^ k
    let left := q * (32 * u + 16)
    let center := q * (32 * u + 20)
    let right := q * (32 * u + 21)
    0 < left ∧ left < center ∧ center < right ∧ 5 * center = left + 4 * right ∧
      left % 3 ≠ center % 3 ∧ center % 3 ≠ right % 3 ∧ left % 3 ≠ right % 3 := by
  dsimp
  let q := (2 : ℕ) ^ k
  let l := q * (32 * u + 16)
  let n := q * (32 * u + 20)
  let r := q * (32 * u + 21)
  change 0 < l ∧ l < n ∧ n < r ∧ 5 * n = l + 4 * r ∧
    l % 3 ≠ n % 3 ∧ n % 3 ≠ r % 3 ∧ l % 3 ≠ r % 3
  have hq : 0 < q := by dsimp [q]; positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have hnl : n = l + 4 * q := by dsimp [n, l]; ring
  have hrn : r = n + q := by dsimp [r, n]; ring
  refine ⟨hl, by omega, by omega, by omega, ?_⟩
  have hL : l % 3 = ((q % 3) * ((32 * u + 16) % 3)) % 3 := Nat.mul_mod _ _ _
  have hN : n % 3 = ((q % 3) * ((32 * u + 20) % 3)) % 3 := Nat.mul_mod _ _ _
  have hR : r % 3 = ((q % 3) * ((32 * u + 21) % 3)) % 3 := Nat.mul_mod _ _ _
  rcases two_pow_mod_three_for_relocation k with h | h
  · change q % 3 = 1 at h
    rw [h] at hL hN hR
    omega
  · change q % 3 = 2 at h
    rw [h] at hL hN hR
    omega

/-- In the original indexing `n=2^i*x`, the earlier and later positions use
the starts `n+2^(i-2)` and `n-2^i`, respectively. -/
theorem shortcut_firstOddRelocation_of_mod_eight_five {i x : ℕ} (hi : 2 ≤ i) (hx : x % 8 = 5) :
    let n := 2 ^ i * x
    let left := n - 2 ^ i
    let right := n + 2 ^ (i - 2)
    let y := (3 * x + 1) / 8
    (shortcutStep^[i + 3] left = y ∧ shortcutOddCount (i + 3) left = 1) ∧
    (shortcutStep^[i + 3] n = y ∧ shortcutOddCount (i + 3) n = 1) ∧
    (shortcutStep^[i + 3] right = y ∧ shortcutOddCount (i + 3) right = 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 2 := ⟨i - 2, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, x = 8 * u + 5 := ⟨x / 8, by omega⟩
  dsimp
  have hs : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; norm_num; ring
  have hc := shortcut_firstOddRelocation_center_shape k u
  have hl : (2 : ℕ) ^ (k + 2) * (8 * u + 5) - 2 ^ (k + 2) = 2 ^ k * (32 * u + 16) := by
    rw [hc, hs]
    have h := show (2 : ℕ) ^ k * (32 * u + 20) = 2 ^ k * (32 * u + 16) + 4 * 2 ^ k by ring
    omega
  have hr : (2 : ℕ) ^ (k + 2) * (8 * u + 5) + 2 ^ (k + 2 - 2) = 2 ^ k * (32 * u + 21) := by
    rw [hc, Nat.add_sub_cancel]
    ring
  have hy : (3 * (8 * u + 5) + 1) / 8 = 3 * u + 2 := by omega
  rw [hl, hr, hc, hy]
  exact shortcut_firstOddRelocation_paths k u

theorem shortcut_firstOddRelocation_mod_eight_iff {x : ℕ} :
    x % 8 = 5 ↔ 8 ∣ 3 * x + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

theorem shortcut_firstOddRelocation_four_dvd_half_iff {x : ℕ} (hx : Odd x) :
    4 ∣ (3 * x + 1) / 2 ↔ x % 8 = 5 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have := Nat.odd_iff.mp hx
  omega

/-- The largest start can be used whenever its odd part has at least five
halvings before the next odd label. -/
theorem shortcut_firstOddRelocation_largest_iff {x : ℕ} :
    5 ≤ syracuseExponent x ↔ x % 32 = 21 := by
  constructor
  · intro h
    have hd : (32 : ℕ) ∣ 3 * x + 1 := by
      rw [← two_pow_syracuseExponent_mul_syracuse x]
      exact (Nat.pow_dvd_pow 2 h).trans (dvd_mul_right _ _)
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega
  · intro hm
    obtain ⟨u, rfl⟩ : ∃ u : ℕ, x = 32 * u + 21 := ⟨x / 32, by omega⟩
    have h₁ := (syracuse_four_mul_add_one_eq (2 * u + 1)).2
    have h₂ := (syracuse_four_mul_add_one_eq (8 * u + 5)).2
    rw [show 4 * (2 * u + 1) + 1 = 8 * u + 5 by omega] at h₁
    rw [show 4 * (8 * u + 5) + 1 = 32 * u + 21 by omega] at h₂
    have ho : Odd (2 * u + 1) := Nat.odd_iff.mpr (by omega)
    have hp := syracuseExponent_pos_of_odd ho
    omega

private def shortcutFirstOddRelocationGap (j : Fin 3) : ℕ := 2 ^ (2 * (j : ℕ)) / 3

/-- Index the three starts by decreasing height, with index zero at the right. -/
def shortcutFirstOddRelocationStart (k u : ℕ) (j : Fin 3) : ℕ :=
  2 ^ k * (32 * u + 21 - shortcutFirstOddRelocationGap j)

theorem shortcutFirstOddRelocationStart_zero (k u : ℕ) :
    shortcutFirstOddRelocationStart k u 0 = 2 ^ k * (32 * u + 21) := rfl

theorem shortcutFirstOddRelocationStart_one (k u : ℕ) :
    shortcutFirstOddRelocationStart k u 1 = 2 ^ k * (32 * u + 20) := by
  change (2 : ℕ) ^ k * (32 * u + 21 - 1) = _
  congr 1

theorem shortcutFirstOddRelocationStart_two (k u : ℕ) :
    shortcutFirstOddRelocationStart k u 2 = 2 ^ k * (32 * u + 16) := by
  change (2 : ℕ) ^ k * (32 * u + 21 - 5) = _
  congr 1

private theorem shortcutFirstOddRelocationGap_le (j : Fin 3) : shortcutFirstOddRelocationGap j ≤ 5 := by
  fin_cases j <;> decide

private theorem shortcutFirstOddRelocationStart_add_gap (k u : ℕ) (j : Fin 3) :
    shortcutFirstOddRelocationStart k u j + shortcutFirstOddRelocationGap j * 2 ^ k =
      2 ^ k * (32 * u + 21) := by
  have hgap := shortcutFirstOddRelocationGap_le j
  unfold shortcutFirstOddRelocationStart
  rw [mul_comm (shortcutFirstOddRelocationGap j), ← Nat.mul_add, Nat.sub_add_cancel (by omega)]

private theorem shortcutFirstOddRelocationStart_factor (k u : ℕ) (j : Fin 3) :
    ∃ w : ℕ, Odd w ∧ shortcutFirstOddRelocationStart k u j = 2 ^ (k + 2 * (j : ℕ)) * w := by
  fin_cases j
  · refine ⟨32 * u + 21, Nat.odd_iff.mpr (by omega), ?_⟩
    exact shortcutFirstOddRelocationStart_zero k u
  · refine ⟨8 * u + 5, Nat.odd_iff.mpr (by omega), ?_⟩
    exact (shortcutFirstOddRelocationStart_one k u).trans (shortcut_firstOddRelocation_center_shape k u).symm
  · refine ⟨2 * u + 1, Nat.odd_iff.mpr (by omega), ?_⟩
    exact (shortcutFirstOddRelocationStart_two k u).trans (shortcut_firstOddRelocation_left_shape k u).symm

private theorem shortcutFirstOddRelocation_pow_mod (k : ℕ) (j : Fin 3) :
    (2 : ℕ) ^ (k + 2 * (j : ℕ)) % 3 = (2 : ℕ) ^ k % 3 := by
  have hj : (2 : ℕ) ^ (2 * (j : ℕ)) % 3 = 1 := by fin_cases j <;> decide
  rw [pow_add, Nat.mul_mod, hj]
  simp

/-- The packets whose largest start has residue two are disjoint, including
across different clocks and endpoints. Every shared start determines both
packet parameters and its position in the packet. -/
theorem shortcutFirstOddRelocation_rightResidueTwo_injective {k u l v : ℕ} {i j : Fin 3}
    (hku : ((2 : ℕ) ^ k * (32 * u + 21)) % 3 = 2)
    (hlv : ((2 : ℕ) ^ l * (32 * v + 21)) % 3 = 2)
    (h : shortcutFirstOddRelocationStart k u i = shortcutFirstOddRelocationStart l v j) :
    k = l ∧ u = v ∧ i = j := by
  obtain ⟨a, hao, ha⟩ := shortcutFirstOddRelocationStart_factor k u i
  obtain ⟨b, hbo, hb⟩ := shortcutFirstOddRelocationStart_factor l v j
  have hval : k + 2 * (i : ℕ) = l + 2 * (j : ℕ) :=
    (two_pow_mul_odd_cancel hao hbo ((ha.symm.trans h).trans hb)).1
  have hmod : (2 : ℕ) ^ k % 3 = (2 : ℕ) ^ l % 3 := by
    calc
      _ = (2 : ℕ) ^ (k + 2 * (i : ℕ)) % 3 := (shortcutFirstOddRelocation_pow_mod k i).symm
      _ = (2 : ℕ) ^ (l + 2 * (j : ℕ)) % 3 := by rw [hval]
      _ = _ := shortcutFirstOddRelocation_pow_mod l j
  have hleft := (congrArg (fun n : ℕ => n % 3) (shortcutFirstOddRelocationStart_add_gap k u i)).trans hku
  have hright := (congrArg (fun n : ℕ => n % 3) (shortcutFirstOddRelocationStart_add_gap l v j)).trans hlv
  change (shortcutFirstOddRelocationStart k u i + shortcutFirstOddRelocationGap i * 2 ^ k) % 3 = 2 at hleft
  change (shortcutFirstOddRelocationStart l v j + shortcutFirstOddRelocationGap j * 2 ^ l) % 3 = 2 at hright
  rw [Nat.add_mod, Nat.mul_mod (shortcutFirstOddRelocationGap i) ((2 : ℕ) ^ k) 3] at hleft
  rw [Nat.add_mod, Nat.mul_mod (shortcutFirstOddRelocationGap j) ((2 : ℕ) ^ l) 3] at hright
  rw [← h, ← hmod] at hright
  have hij : i = j := by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (rcases two_pow_mod_three_for_relocation k with hk | hk <;>
          norm_num [shortcutFirstOddRelocationGap, hk] at hleft hright <;> omega)
  have hkl : k = l := by rw [hij] at hval; omega
  have huv : u = v := by
    rw [← hkl, ← hij] at h
    have he : 32 * u + 21 - shortcutFirstOddRelocationGap i =
        32 * v + 21 - shortcutFirstOddRelocationGap i :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < (2 : ℕ)) k) h
    have hg := shortcutFirstOddRelocationGap_le i
    omega
  exact ⟨hkl, huv, hij⟩

#print axioms shortcut_oneOddPrefix_of_dyadic_affine
#print axioms shortcut_firstOddRelocation_paths
#print axioms shortcut_firstOddRelocation_positions
#print axioms shortcut_firstOddRelocation_odd_landing
#print axioms shortcut_firstOddRelocation_geometry
#print axioms shortcut_firstOddRelocation_of_mod_eight_five
#print axioms shortcut_firstOddRelocation_mod_eight_iff
#print axioms shortcut_firstOddRelocation_four_dvd_half_iff
#print axioms shortcut_firstOddRelocation_largest_iff
#print axioms shortcutFirstOddRelocationStart_zero
#print axioms shortcutFirstOddRelocationStart_one
#print axioms shortcutFirstOddRelocationStart_two
#print axioms shortcutFirstOddRelocation_rightResidueTwo_injective

end CollatzConjecture
