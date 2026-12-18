import Collatz.Community.Ledger.HeightThreeNormalForm
import Collatz.Community.Ledger.MixedBundleHeight

/-! Constant-clock two-helper row-224 bridge for the congruence `B = 2^53 * m - 12`
(`m % 9 = 8`), which contains the entire mixed height-three bundle
`MixedBundleHeight.parent t i`.

For every `m > 0` with `m % 9 = 8`, the two row-224 helpers
`H1 m = 9 * B + 64` (height 4, `W H1 = 81000 * H1`) and
`H2 m = 8 * B + 20` (height 3, `W H2 = 81000 * H2`) satisfy three
constant-clock orbit meetings through the `-1`, `-5`, and `-17` negative cycles:
- `shortcutStep^[7] (H1 m) = shortcutStep^[7] (source m)`
- `shortcutStep^[22] (9 * H1 m - 1) = shortcutStep^[25] (H2 m)`
- `shortcutStep^[56] (9 * H2 m - 1) = shortcutStep^[53] (9 * source m - 1)`

They are pairwise disjoint modulo 128 (`116, 84, 52`) and satisfy
`8999 * H1 m < W (source m)` and `8999 * H2 m < W (source m)`.
We also record the exact constant-clock lower meeting and factor-8 upper
mismatch of `C1 = 36 * source m + 379`.
-/
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace CollatzConjecture.MixedBundleTwoHelperBridge

open Function TriplingNineStackedThree EvenCoverActualParent
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

def source (m : ℕ) : ℕ := 2^53 * m - 12
def H1 (m : ℕ) : ℕ := 9 * source m + 64
def H2 (m : ℕ) : ℕ := 8 * source m + 20

private theorem label {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n j : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

theorem source_pos {m : ℕ} (hm : 0 < m) : 1000000 < source m := by
  unfold source
  have : 2^53 ≤ 2^53 * m := Nat.le_mul_of_pos_right _ hm
  omega

theorem H1_eq {m : ℕ} (hm : 0 < m) : H1 m = 9 * 2^53 * m - 44 := by
  unfold H1 source
  have : 12 ≤ 2^53 * m := (by decide : 12 ≤ 2^53).trans (Nat.le_mul_of_pos_right _ hm)
  omega

theorem H2_eq {m : ℕ} (hm : 0 < m) : H2 m = 2^56 * m - 76 := by
  unfold H2 source
  have : 12 ≤ 2^53 * m := (by decide : 12 ≤ 2^53).trans (Nat.le_mul_of_pos_right _ hm)
  have e : 8 * (2^53 * m) = 2^56 * m := by ring
  omega

/-- Constant-clock lower meeting: `T^7(H1 m) = T^7(source m)` (via `-44 -> -1`, `-12 -> -1`). -/
theorem meet_lower {m : ℕ} (hm : 0 < m) :
    shortcutStep^[7] (H1 m) = shortcutStep^[7] (source m) := by
  have hB : source m = 116 + 2^7 * (2^46 * m - 1) := by
    unfold source
    have h1 : 1 ≤ 2^46 * m := Nat.mul_pos (by positivity) hm
    have e : 2^7 * (2^46 * m) = 2^53 * m := by ring
    omega
  have hH1 : H1 m = 84 + 2^7 * (9 * 2^46 * m - 1) := by
    rw [H1_eq hm]
    have h1 : 1 ≤ 9 * 2^46 * m := Nat.mul_pos (by positivity) hm
    have e : 2^7 * (9 * 2^46 * m) = 9 * 2^53 * m := by ring
    omega
  rw [hB, hH1, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[7] 116 = 26 by decide +kernel,
    show shortcutSlope 7 116 = 27 by decide +kernel,
    show shortcutStep^[7] 84 = 2 by decide +kernel,
    show shortcutSlope 7 84 = 3 by decide +kernel]
  have h1 : 1 ≤ 2^46 * m := Nat.mul_pos (by positivity) hm
  omega

/-- Constant-clock middle meeting through the `-5` cycle:
`T^22(9 * H1 m - 1) = T^25(H2 m)`. -/
theorem meet_middle {m : ℕ} (hm : 0 < m) :
    shortcutStep^[22] (9 * H1 m - 1) = shortcutStep^[25] (H2 m) := by
  have h9H1 : 9 * H1 m - 1 = 4193907 + 2^22 * (81 * 2^31 * m - 1) := by
    rw [H1_eq hm]
    have h1 : 1 ≤ 81 * 2^31 * m := Nat.mul_pos (by positivity) hm
    have h2 : 44 ≤ 9 * 2^53 * m :=
      (by decide : 44 ≤ 9 * 2^53).trans (Nat.le_mul_of_pos_right _ hm)
    have e : 2^22 * (81 * 2^31 * m) = 9 * (9 * 2^53 * m) := by ring
    omega
  have hH2 : H2 m = 33554356 + 2^25 * (2^31 * m - 1) := by
    rw [H2_eq hm]
    have h1 : 1 ≤ 2^31 * m := Nat.mul_pos (by positivity) hm
    have e : 2^25 * (2^31 * m) = 2^56 * m := by ring
    omega
  rw [h9H1, hH2, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[22] 4193907 = 59044 by decide +kernel,
    show shortcutSlope 22 4193907 = 59049 by decide +kernel,
    show shortcutStep^[25] 33554356 = 4782964 by decide +kernel,
    show shortcutSlope 25 33554356 = 4782969 by decide +kernel]
  have h1 : 1 ≤ 2^31 * m := Nat.mul_pos (by positivity) hm
  omega

/-- Constant-clock upper meeting through the `-17` cycle:
`T^56(9 * H2 m - 1) = T^53(9 * source m - 1)`. -/
theorem meet_upper {m : ℕ} (hm : 0 < m) :
    shortcutStep^[56] (9 * H2 m - 1) = shortcutStep^[53] (9 * source m - 1) := by
  have h9H2 : 9 * H2 m - 1 = 72057594037927251 + 2^56 * (9 * m - 1) := by
    rw [H2_eq hm]
    have h1 : 76 ≤ 2^56 * m :=
      (by decide : 76 ≤ 2^56).trans (Nat.le_mul_of_pos_right _ hm)
    have e : 2^56 * (9 * m) = 9 * (2^56 * m) := by ring
    omega
  have h9B : 9 * source m - 1 = 9007199254740883 + 2^53 * (9 * m - 1) := by
    unfold source
    have h1 : 12 ≤ 2^53 * m :=
      (by decide : 12 ≤ 2^53).trans (Nat.le_mul_of_pos_right _ hm)
    have e : 2^53 * (9 * m) = 9 * (2^53 * m) := by ring
    omega
  rw [h9H2, h9B, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[56] 72057594037927251 = 1853020188851824 by decide +kernel,
    show shortcutSlope 56 72057594037927251 = 1853020188851841 by decide +kernel,
    show shortcutStep^[53] 9007199254740883 = 1853020188851824 by decide +kernel,
    show shortcutSlope 53 9007199254740883 = 1853020188851841 by decide +kernel]

/-- Two-helper callback transfer: `Q(H1 m) ∧ Q(H2 m) → Q(source m)`. -/
theorem transfer {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {m : ℕ} (hm : 0 < m)
    (h1 : P (H1 m) ↔ P (9 * H1 m - 1))
    (h2 : P (H2 m) ↔ P (9 * H2 m - 1)) :
    P (source m) ↔ P (9 * source m - 1) := by
  have eL : P (source m) ↔ P (H1 m) :=
    (label inv (source m) 7).trans ((by rw [meet_lower hm] : P (shortcutStep^[7] (source m)) ↔ P (shortcutStep^[7] (H1 m))).trans (label inv (H1 m) 7).symm)
  have eM : P (9 * H1 m - 1) ↔ P (H2 m) :=
    (label inv (9 * H1 m - 1) 22).trans ((by rw [meet_middle hm] : P (shortcutStep^[22] (9 * H1 m - 1)) ↔ P (shortcutStep^[25] (H2 m))).trans (label inv (H2 m) 25).symm)
  have eU : P (9 * H2 m - 1) ↔ P (9 * source m - 1) :=
    (label inv (9 * H2 m - 1) 56).trans ((by rw [meet_upper hm] : P (shortcutStep^[56] (9 * H2 m - 1)) ↔ P (shortcutStep^[53] (9 * source m - 1))).trans (label inv (9 * source m - 1) 53).symm)
  exact eL.trans (h1.trans (eM.trans (h2.trans eU)))

theorem disjoint_mod128 {m : ℕ} (hm : 0 < m) :
    source m % 128 = 116 ∧ H1 m % 128 = 84 ∧ H2 m % 128 = 52 := by
  have p := source_pos hm
  have e : 2^53 * m = 128 * (2^46 * m) := by ring
  unfold source at p
  unfold H1 H2 source
  omega

private theorem price224_of_low {b : ℕ} (h288 : b % 288 = 244)
    (hlow : ¬ 32 ∣ 56 + 72 * (b / 288)) (hm12 : (b / 288) % 12 ≠ 9) :
    W b = 81000 * b := by
  let k := b / 288
  have hb : b = 244 + 288 * k := by dsimp [k]; omega
  have no19 : ¬ 2^19 ∣ 56 + 72 * k := fun d => hlow ((by decide : (32 : ℕ) ∣ 2^19).trans d)
  have no39 : ¬ ((244 + 288 * k) % 288 = 244 ∧ 2^39 ∣ 56 + 72 * ((244 + 288 * k) / 288)) := by
    rintro ⟨_, d⟩
    have q : (244 + 288 * k) / 288 = k := by omega
    rw [q] at d
    exact hlow ((by decide : (32 : ℕ) ∣ 2^39).trans d)
  have base : ThreeExtendedSkipRank.W (244 + 288 * k) = 81 * (244 + 288 * k) := by
    rw [low224 k no19, residueRank_224, ite_eq_right hm12]
  rw [hb]
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right no39]
  split <;> rw [base] <;> ring

theorem rows_and_prices {m : ℕ} (hm : 0 < m) (hmod : m % 9 = 8) :
    (source m % 576 = 244 ∧ W (source m) = 81000 * source m) ∧
    (H1 m % 288 = 244 ∧ (56 + 72 * (H1 m / 288)) % 32 = 16 ∧ W (H1 m) = 81000 * H1 m) ∧
    (H2 m % 576 = 244 ∧ W (H2 m) = 81000 * H2 m) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = 8 + 9 * r := ⟨m / 9, by omega⟩
  have hB576 : source (8 + 9 * r) % 576 = 244 := by
    unfold source
    have : 2^53 * (8 + 9 * r) = 72057594037927936 + 81064793292668928 * r := by ring
    omega
  have hB_price : W (source (8 + 9 * r)) = 81000 * source (8 + 9 * r) := by
    obtain ⟨i, hi⟩ : ∃ i, source (8 + 9 * r) = HeightThreeNormalForm.source i :=
      ⟨source (8 + 9 * r) / 576, by unfold HeightThreeNormalForm.source; omega⟩
    rw [hi, HeightThreeNormalForm.price]
  have hH1_mod : H1 (8 + 9 * r) % 3456 = 2260 := by
    rw [H1_eq hm]
    have : 9 * 2^53 * (8 + 9 * r) = 648518346341351424 + 729583139634020352 * r := by ring
    omega
  have hH1_288 : H1 (8 + 9 * r) % 288 = 244 := by omega
  have hH1_h4 : (56 + 72 * (H1 (8 + 9 * r) / 288)) % 32 = 16 := by omega
  have hH1_m12 : (H1 (8 + 9 * r) / 288) % 12 ≠ 9 := by omega
  have hH1_price : W (H1 (8 + 9 * r)) = 81000 * H1 (8 + 9 * r) :=
    price224_of_low hH1_288 (by omega) hH1_m12
  have hH2_576 : H2 (8 + 9 * r) % 576 = 244 := by
    rw [H2_eq hm]
    have : 2^56 * (8 + 9 * r) = 576460752303423488 + 648518346341351424 * r := by ring
    omega
  have hH2_price : W (H2 (8 + 9 * r)) = 81000 * H2 (8 + 9 * r) := by
    obtain ⟨i, hi⟩ : ∃ i, H2 (8 + 9 * r) = HeightThreeNormalForm.source i :=
      ⟨H2 (8 + 9 * r) / 576, by unfold HeightThreeNormalForm.source; omega⟩
    rw [hi, HeightThreeNormalForm.price]
  exact ⟨⟨hB576, hB_price⟩, ⟨hH1_288, hH1_h4, hH1_price⟩, ⟨hH2_576, hH2_price⟩⟩

/-- Both helpers lie strictly below `W (source m)` under a uniform multiplier `8999`. -/
theorem cap_below_W {m : ℕ} (hm : 0 < m) (hmod : m % 9 = 8) :
    8999 * H1 m < W (source m) ∧ 8999 * H2 m < W (source m) := by
  have p := source_pos hm
  have hw := (rows_and_prices hm hmod).1.2
  rw [hw]
  unfold H1 H2
  omega

private theorem pow2_mod9 (t : ℕ) : 2^(759 + 66 * t) % 9 = 8 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [show 759 + 66 * (t + 1) = (759 + 66 * t) + 66 by omega, pow_add, Nat.mul_mod, ih]
    decide +kernel

/-- Every parent in `MixedBundleHeight.parent t i` belongs to `source m` with `m % 9 = 8`. -/
theorem mixed_bundle_is_source (t i : ℕ) :
    ∃ m, 0 < m ∧ m % 9 = 8 ∧ MixedBundleHeight.parent t i = source m := by
  let e := MixedBundleTrajectory.a (MixedBundleHeight.grade t) - 53
  let m := 2^e * (1 + 9 * i)
  have he : 53 + e = MixedBundleTrajectory.a (MixedBundleHeight.grade t) := by
    dsimp [e, MixedBundleTrajectory.a, MixedBundleHeight.grade]
    omega
  have hm : 0 < m := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hpow : 2^e % 9 = 8 := by
    have he_eq : e = 759 + 66 * t := by
      dsimp [e, MixedBundleTrajectory.a, MixedBundleHeight.grade]; omega
    rw [he_eq]
    exact pow2_mod9 t
  have hmod : m % 9 = 8 := by
    dsimp [m]
    rw [Nat.mul_mod, hpow]
    omega
  refine ⟨m, hm, hmod, ?_⟩
  unfold MixedBundleHeight.parent MixedBundleTrajectory.B source
  dsimp [m]
  rw [← he]
  have hmul : 2^(53 + e) * (1 + 9 * i) = 2^53 * (2^e * (1 + 9 * i)) := by rw [pow_add]; ring
  rw [hmul]
  norm_num

/-- Constant-clock two-helper transfer instantiated on the entire mixed height-three bundle. -/
theorem mixed_bundle_transfer {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (t i : ℕ)
    (h1 : P (9 * MixedBundleHeight.parent t i + 64) ↔
      P (9 * (9 * MixedBundleHeight.parent t i + 64) - 1))
    (h2 : P (8 * MixedBundleHeight.parent t i + 20) ↔
      P (9 * (8 * MixedBundleHeight.parent t i + 20) - 1)) :
    P (MixedBundleHeight.parent t i) ↔ P (9 * MixedBundleHeight.parent t i - 1) := by
  obtain ⟨m, hm, _, eq⟩ := mixed_bundle_is_source t i
  rw [eq] at h1 h2 ⊢
  exact transfer inv hm h1 h2

/-- Independent verification of the row-303 helper `C1 = 36 * source m + 379`:
its lower arm meets `source m` at `(12, 10)`, while at upper clocks `(19, 20)`
it has an exact factor-8 (`2^3`) excess over `9 * source m - 1`. -/
theorem C1_lower_and_upper_mismatch {m : ℕ} (hm : 0 < m) :
    shortcutStep^[12] (36 * source m + 379) = shortcutStep^[10] (source m) ∧
    shortcutStep^[19] (9 * (36 * source m + 379) - 1) = 3^13 * 2^36 * m - 17 ∧
    shortcutStep^[20] (9 * source m - 1) = 3^13 * 2^33 * m - 17 := by
  have h12 : 12 ≤ 2^53 * m :=
    (by decide : 12 ≤ 2^53).trans (Nat.le_mul_of_pos_right _ hm)
  have hadd : source m + 12 = 2^53 * m := by unfold source; omega
  have hC1 : 36 * source m + 379 = 9 * 2^55 * m - 53 := by
    have hmul : 36 * (source m + 12) = 9 * 2^55 * m := by rw [hadd]; ring
    omega
  have hC1_lo : 36 * source m + 379 = 4043 + 2^12 * (9 * 2^43 * m - 1) := by
    rw [hC1]
    have h1 : 1 ≤ 9 * 2^43 * m := Nat.mul_pos (by positivity) hm
    have e : 2^12 * (9 * 2^43 * m) = 9 * 2^55 * m := by ring
    omega
  have hB_lo : source m = 1012 + 2^10 * (2^43 * m - 1) := by
    unfold source
    have h1 : 1 ≤ 2^43 * m := Nat.mul_pos (by positivity) hm
    have e : 2^10 * (2^43 * m) = 2^53 * m := by ring
    omega
  have h9C1 : 9 * (36 * source m + 379) - 1 = 523810 + 2^19 * (81 * 2^36 * m - 1) := by
    rw [hC1]
    have h1 : 1 ≤ 81 * 2^36 * m := Nat.mul_pos (by positivity) hm
    have h53 : 53 ≤ 9 * 2^55 * m :=
      (by decide : 53 ≤ 9 * 2^55).trans (Nat.le_mul_of_pos_right _ hm)
    have e : 2^19 * (81 * 2^36 * m) = 9 * (9 * 2^55 * m) := by ring
    omega
  have h9B : 9 * source m - 1 = 1048467 + 2^20 * (9 * 2^33 * m - 1) := by
    unfold source
    have h1 : 1 ≤ 9 * 2^33 * m := Nat.mul_pos (by positivity) hm
    have e : 2^20 * (9 * 2^33 * m) = 9 * (2^53 * m) := by ring
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hC1_lo, hB_lo, shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutStep^[12] 4043 = 80 by decide +kernel,
      show shortcutSlope 12 4043 = 81 by decide +kernel,
      show shortcutStep^[10] 1012 = 728 by decide +kernel,
      show shortcutSlope 10 1012 = 729 by decide +kernel]
    have h1 : 1 ≤ 2^43 * m := Nat.mul_pos (by positivity) hm
    omega
  · rw [h9C1, shortcutIterate_add_pow,
      show shortcutStep^[19] 523810 = 19666 by decide +kernel,
      show shortcutSlope 19 523810 = 19683 by decide +kernel]
    have h1 : 1 ≤ 81 * 2^36 * m := Nat.mul_pos (by positivity) hm
    have e : 19683 * (81 * 2^36 * m) = 3^13 * 2^36 * m := by ring
    omega
  · rw [h9B, shortcutIterate_add_pow,
      show shortcutStep^[20] 1048467 = 177130 by decide +kernel,
      show shortcutSlope 20 1048467 = 177147 by decide +kernel]
    have h1 : 1 ≤ 9 * 2^33 * m := Nat.mul_pos (by positivity) hm
    have e : 177147 * (9 * 2^33 * m) = 3^13 * 2^33 * m := by ring
    omega

#print axioms meet_lower
#print axioms meet_middle
#print axioms meet_upper
#print axioms transfer
#print axioms disjoint_mod128
#print axioms rows_and_prices
#print axioms cap_below_W
#print axioms mixed_bundle_is_source
#print axioms mixed_bundle_transfer
#print axioms C1_lower_and_upper_mismatch

end CollatzConjecture.MixedBundleTwoHelperBridge
