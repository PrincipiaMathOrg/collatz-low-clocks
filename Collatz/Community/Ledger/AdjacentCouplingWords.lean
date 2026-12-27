import Collatz.Community.Ledger.Delayed214Families
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjacent coupling: holding counts, bounded-gap words and the 3x+5 label

Part lean-399cfa34dc57: the finite and exact pieces of pages 8-9 of "Natural densities of hitting
sets", as re-derived in n-69de41829b. Everything here is exact counting or integer algebra. The
probabilistic parts (wait bound, supermartingale, merger a.s.) are not formalized.

(i) **Holding count.** Arms `u` and `3^j u - d` keep identical parity words for `L` more steps only
if `(3^j - 1) u ≡ d (mod 2^L)`. For `a = 2^s m` with `m` odd, that congruence has at most `2^s`
solutions `u < 2^L` when `s ≤ L` (`card_solutions_le`). For every `a ≠ 0` it has at most
`2^(min (v₂ a) L)` (`hold_count_le`). So the holding probability is `≤ min(1, 2^(s-L))`. Also
`v₂(3^j - 1) = 1` for odd `j` and `v₂(3^j - 1) = 2 + v₂ j` for even `j ≠ 0`
(`v2_three_pow_sub_one_odd`, `v2_three_pow_sub_one_even`, via Mathlib's LTE).

(ii) **Bounded-gap words.** Take the ledger's shortcut map `Delayed214.step c z = z/2` or `(3z+c)/2` on `ℤ`
(`c = 1` is 3x+1, `c = -1` is 3x-1). The steps of the gap reduction hold for every odd `c`:
* Even gap `D`: a shared step sends `D` to `D/2` or `3D/2` (`gap_even_shared`).
* Odd gap `D`: from `2w` and `2w - D`, the next forms are `w` and `3w - v` with `v = (3D-c)/2`
  (`odd_gap_step`). Even `v` halves (`halving_step`). Odd `w` with odd `v` leaves gap `(v+c)/2`
  (`final_gap`). That is the note's `(v+1)/2` for 3x+1 and `(v-1)/2` for 3x-1, and for `c = ±1` it
  is `< D` (`final_gap_lt`).
* Gap-one mergers in three steps: `T³(8t+5) = T³(8t+4) = 3t+2` (`merge_gap_one`, `c = 1`) and
  `Tm³(8t+4) = Tm³(8t+3) = 3t+1` (`m_merge_gap_one`, `c = -1`).

(iii) **3x+5.** The label `1[5 ∣ x]` is invariant under `Delayed214.step 5`
(`five_dvd_Tc_five_iff`). Adjacent starts disagree on it exactly when `x ≡ 0` or `4 (mod 5)`, which is
`2N` of the `x < 5N`, density `2/5` (`adjacent_disagreement_count`). This is the corrected value of
n-69de41829b, not 0.74.
-/

namespace CollatzConjecture.AdjacentCouplingWords

open Finset

/-! ## (i) Holding counts -/

theorem card_solutions_le (L s m d : ℕ) (hm : Odd m) (hs : s ≤ L) :
    ((range (2 ^ L)).filter (fun u => (2 ^ s * m * u) % 2 ^ L = d)).card ≤ 2 ^ s := by
  rcases ((range (2 ^ L)).filter (fun u => (2 ^ s * m * u) % 2 ^ L = d)).eq_empty_or_nonempty
    with he | ⟨u₀, hu₀⟩
  · rw [he]; simp
  · rw [mem_filter] at hu₀
    have hsub : (range (2 ^ L)).filter (fun u => (2 ^ s * m * u) % 2 ^ L = d) ⊆
        (range (2 ^ L)).filter (fun u => u ≡ u₀ [MOD 2 ^ (L - s)]) := by
      intro u hu
      rw [mem_filter] at hu ⊢
      refine ⟨hu.1, ?_⟩
      have h : 2 ^ s * m * u ≡ 2 ^ s * m * u₀ [MOD 2 ^ L] := hu.2.trans hu₀.2.symm
      have hg : Nat.gcd (2 ^ L) (2 ^ s * m) = 2 ^ s := by
        rw [Nat.Coprime.gcd_mul_right_cancel_right (2 ^ s)
          (Nat.Coprime.pow_right L (Nat.coprime_two_right.mpr hm))]
        exact Nat.gcd_eq_right (pow_dvd_pow 2 hs)
      have h2 := h.cancel_left_div_gcd (by positivity)
      rwa [hg, Nat.pow_div hs (by norm_num)] at h2
    calc _ ≤ _ := card_le_card hsub
      _ = 2 ^ s := by
        rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card (2 ^ L) (by positivity) u₀]
        have hmod : 2 ^ L % 2 ^ (L - s) = 0 :=
          Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (Nat.sub_le L s))
        rw [hmod]
        simp only [Nat.not_lt_zero, ↓reduceIte, add_zero]
        rw [Nat.pow_div (Nat.sub_le L s) (by norm_num)]
        congr 1
        omega

/-- For any `a ≠ 0`, `(a u) mod 2^L = d` has at most `2^(min (v₂ a) L)` solutions `u < 2^L`. -/
theorem hold_count_le (L a d : ℕ) (ha : a ≠ 0) :
    ((range (2 ^ L)).filter (fun u => (a * u) % 2 ^ L = d)).card ≤
      2 ^ min (multiplicity 2 a) L := by
  obtain ⟨m, hm, hnd⟩ := ((Nat.finiteMultiplicity_iff (a := 2) (b := a)).mpr
    ⟨by norm_num, Nat.pos_of_ne_zero ha⟩).exists_eq_pow_mul_and_not_dvd
  have hmo : Odd m := Nat.not_even_iff_odd.mp (fun he => hnd (even_iff_two_dvd.mp he))
  rcases le_total (multiplicity 2 a) L with hs | hs
  · rw [min_eq_left hs]
    have h := card_solutions_le L (multiplicity 2 a) m d hmo hs
    rwa [← hm] at h
  · rw [min_eq_right hs]
    calc _ ≤ (range (2 ^ L)).card := card_filter_le _ _
      _ = 2 ^ L := card_range _

theorem v2_three_pow_sub_one_odd (j : ℕ) (hj : Odd j) : multiplicity 2 (3 ^ j - 1) = 1 := by
  obtain ⟨i, rfl⟩ := hj
  have h9 : 9 ^ i % 4 = 1 := by rw [Nat.pow_mod]; norm_num
  have hp : 3 ^ (2 * i + 1) = 3 * 9 ^ i := by rw [pow_succ, pow_mul]; ring
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [hp, pow_one, Nat.dvd_iff_mod_eq_zero]; omega
  · rw [hp, Nat.dvd_iff_mod_eq_zero]; norm_num; omega

theorem v2_three_pow_sub_one_even (j : ℕ) (hj0 : j ≠ 0) (hj : Even j) :
    multiplicity 2 (3 ^ j - 1) = 2 + multiplicity 2 j := by
  have h := Nat.multiplicity_pow_two_sub_one (x := 3) (n := j) (by norm_num) (by norm_num) hj0 hj
  have h4 : multiplicity 2 (3 + 1) = 2 :=
    multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  have h2 : multiplicity 2 (3 - 1) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  omega

/-! ## (ii) Bounded-gap words for the shortcut `3x + c` maps -/

/-! The shortcut `3x + c` map on `ℤ` is the ledger's `Delayed214.step c z`
(`z/2` or `(3z + c)/2`): `c = 1` is 3x+1, `c = -1` is 3x-1 and `c = 5` is 3x+5. -/

/-- Shared step at even gap `D`: `D ↦ D/2` (both even) or `3D/2` (both odd), for every `c`. -/
theorem gap_even_shared (c z D : ℤ) (hc : c % 2 = 1) (hD : D % 2 = 0) :
    Delayed214.step c (z + D) - Delayed214.step c z = if z % 2 = 0 then D / 2 else 3 * D / 2 := by
  unfold Delayed214.step; split_ifs <;> omega

/-- Odd gap `D`, first arm even: arms `2w` and `2w - D` become `w` and `3w - v`, with
`v = (3D - c)/2`. -/
theorem odd_gap_step (c w D : ℤ) (hc : c % 2 = 1) (hD : D % 2 = 1) :
    Delayed214.step c (2 * w) = w ∧ Delayed214.step c (2 * w - D) = 3 * w - (3 * D - c) / 2 := by
  unfold Delayed214.step; constructor <;> split_ifs <;> omega

/-- While `v` is even and the first arm is even, the forms `w, 3w - v` become `w', 3w' - v/2`. -/
theorem halving_step (c w v : ℤ) (hv : v % 2 = 0) :
    Delayed214.step c (2 * w) = w ∧ Delayed214.step c (3 * (2 * w) - v) = 3 * w - v / 2 := by
  unfold Delayed214.step; constructor <;> split_ifs <;> omega

/-- First arm odd with `v` odd: the gap becomes `(v + c)/2`. -/
theorem final_gap (c w v : ℤ) (hc : c % 2 = 1) (hw : w % 2 = 1) (hv : v % 2 = 1) :
    Delayed214.step c w - Delayed214.step c (3 * w - v) = (v + c) / 2 := by
  unfold Delayed214.step; split_ifs <;> omega

/-- For `c = ±1` and `2 ≤ D`, the final gap `(v + c)/2` with `0 ≤ v ≤ (3D - c)/2` is `< D`. -/
theorem final_gap_lt (c D v : ℤ) (hc : c = 1 ∨ c = -1) (hD : 2 ≤ D) (hv : v ≤ (3 * D - c) / 2) :
    (v + c) / 2 < D := by
  omega

/-- Gap-one merger for 3x+1 (`c = 1`): `T³(8t+5) = T³(8t+4) = 3t+2`. -/
theorem merge_gap_one (t : ℤ) :
    (Delayed214.step 1)^[3] (8 * t + 5) = 3 * t + 2 ∧ (Delayed214.step 1)^[3] (8 * t + 4) = 3 * t + 2 := by
  have a1 : Delayed214.step 1 (8 * t + 5) = 12 * t + 8 := by unfold Delayed214.step; split_ifs <;> omega
  have a2 : Delayed214.step 1 (12 * t + 8) = 6 * t + 4 := by unfold Delayed214.step; split_ifs <;> omega
  have a3 : Delayed214.step 1 (6 * t + 4) = 3 * t + 2 := by unfold Delayed214.step; split_ifs <;> omega
  have b1 : Delayed214.step 1 (8 * t + 4) = 4 * t + 2 := by unfold Delayed214.step; split_ifs <;> omega
  have b2 : Delayed214.step 1 (4 * t + 2) = 2 * t + 1 := by unfold Delayed214.step; split_ifs <;> omega
  have b3 : Delayed214.step 1 (2 * t + 1) = 3 * t + 2 := by unfold Delayed214.step; split_ifs <;> omega
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  exact ⟨by rw [a1, a2, a3], by rw [b1, b2, b3]⟩

/-- Gap-one merger for 3x-1 (`c = -1`): `Tm³(8t+4) = Tm³(8t+3) = 3t+1`. -/
theorem m_merge_gap_one (t : ℤ) :
    (Delayed214.step (-1))^[3] (8 * t + 4) = 3 * t + 1 ∧ (Delayed214.step (-1))^[3] (8 * t + 3) = 3 * t + 1 := by
  have a1 : Delayed214.step (-1) (8 * t + 4) = 4 * t + 2 := by unfold Delayed214.step; split_ifs <;> omega
  have a2 : Delayed214.step (-1) (4 * t + 2) = 2 * t + 1 := by unfold Delayed214.step; split_ifs <;> omega
  have a3 : Delayed214.step (-1) (2 * t + 1) = 3 * t + 1 := by unfold Delayed214.step; split_ifs <;> omega
  have b1 : Delayed214.step (-1) (8 * t + 3) = 12 * t + 4 := by unfold Delayed214.step; split_ifs <;> omega
  have b2 : Delayed214.step (-1) (12 * t + 4) = 6 * t + 2 := by unfold Delayed214.step; split_ifs <;> omega
  have b3 : Delayed214.step (-1) (6 * t + 2) = 3 * t + 1 := by unfold Delayed214.step; split_ifs <;> omega
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  exact ⟨by rw [a1, a2, a3], by rw [b1, b2, b3]⟩

/-! ## (iii) The 3x+5 label -/

/-- The label `1[5 ∣ x]` is invariant under the 3x+5 shortcut map. -/
theorem five_dvd_Tc_five_iff (x : ℤ) : 5 ∣ Delayed214.step 5 x ↔ 5 ∣ x := by
  unfold Delayed214.step; split_ifs <;> omega

theorem adjacent_disagreement_count (N : ℕ) :
    ((range (5 * N)).filter (fun x => ¬((5 ∣ x) ↔ (5 ∣ x + 1)))).card = 2 * N := by
  simp only [card_filter]
  induction N with
  | zero => simp
  | succ N ih =>
      rw [mul_add, mul_one, sum_range_add, ih]
      have hc : ∀ i ∈ range 5,
          (if ¬((5 ∣ 5 * N + i) ↔ (5 ∣ 5 * N + i + 1)) then 1 else 0) =
            (if i = 0 ∨ i = 4 then 1 else 0) := by
        intro i hi
        rw [mem_range] at hi
        have e : (¬((5 ∣ 5 * N + i) ↔ (5 ∣ 5 * N + i + 1))) ↔ (i = 0 ∨ i = 4) := by omega
        simp only [e]
      have h2 : (∑ i ∈ range 5, if i = 0 ∨ i = 4 then 1 else 0) = 2 := by decide
      rw [sum_congr rfl hc, h2]
      ring

#print axioms card_solutions_le
#print axioms hold_count_le
#print axioms v2_three_pow_sub_one_odd
#print axioms v2_three_pow_sub_one_even
#print axioms gap_even_shared
#print axioms odd_gap_step
#print axioms halving_step
#print axioms final_gap
#print axioms final_gap_lt
#print axioms merge_gap_one
#print axioms m_merge_gap_one
#print axioms five_dvd_Tc_five_iff
#print axioms adjacent_disagreement_count

end CollatzConjecture.AdjacentCouplingWords
