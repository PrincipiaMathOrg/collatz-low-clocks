import Collatz.Ledger.TriplingRevisedRank
import Collatz.Ledger.MixedResiduesMore

/-!
# Clock 13, profiles (4,7) and (5,8): one light helper each

At clock `g = 13` the profiles `(d, D) = (4, 7)` and `(5, 8)` (base `B = 2^d * u`,
`3^D * u = 1 + 2^13 * v`, `v` odd, `B % 9 = 1`) are paid by a single light helper
`c`, affine in the cofactor, for every odd `v` and every compatible weight `W`:

* `(4,7)`: `u = 147235 + 147456 j`, `c = 41410 + 41472 j = T^9 B`, and
  `T^9 (9c-1) = T^18 (9B-1) = 58961 + 59049 j`.
* `(5,8)`: `u = 76385 + 147456 j`, `c = 64450 + 124416 j`, `T^4 c = T^14 B`, and
  `T^9 (9c-1) = T^19 (9B-1) = 91766 + 177147 j`.

In both cases `c % 8 = 2` and `c % 81 ∉ {1, 64}`, so `c` avoids every charged class of
`extendedTriplingWeight` and clause 3 of `TriplingRaisedWeightCompatible` gives `W c ≤ c < B`.
Principia findings: part think-25711fb99ed6.
-/

namespace CollatzConjecture.TriplingClockThirteenLowDepthHelpers

open Function

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem lightOf {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {c : ℕ}
    (h8 : c % 8 = 2) (h1 : c % 81 ≠ 1) (h64 : c % 81 ≠ 64) : W c ≤ c := by
  have he : extendedTriplingWeight c = c := by
    unfold extendedTriplingWeight
    split_ifs <;> omega
  exact hw.2.2 c he (Or.inl (by omega)) (by omega)

private theorem lowerFourSeven (j : ℕ) :
    shortcutStep^[9] (2355760 + 2 ^ 9 * (4608 * j)) = 41410 + 41472 * j := by
  rw [shortcutIterate_add_pow]
  have h1 : shortcutStep^[9] 2355760 = 41410 := by decide
  have h2 : shortcutSlope 9 2355760 = 9 := by decide
  rw [h1, h2]; ring

private theorem upperFourSevenBase (j : ℕ) :
    shortcutStep^[18] (21201839 + 2 ^ 18 * (81 * j)) = 58961 + 59049 * j := by
  rw [shortcutIterate_add_pow]
  have h1 : shortcutStep^[18] 21201839 = 58961 := by decide
  have h2 : shortcutSlope 18 21201839 = 729 := by decide
  rw [h1, h2]; ring

private theorem upperFourSevenHelper (j : ℕ) :
    shortcutStep^[9] (372689 + 2 ^ 9 * (729 * j)) = 58961 + 59049 * j := by
  rw [shortcutIterate_add_pow]
  have h1 : shortcutStep^[9] 372689 = 58961 := by decide
  have h2 : shortcutSlope 9 372689 = 81 := by decide
  rw [h1, h2]; ring

set_option maxHeartbeats 4000000 in
/-- Clock 13, depth 4, phase 7: every admitted base, every odd cofactor, every compatible `W`. -/
theorem clockThirteen_four_seven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v : ℕ} (physical : 3 ^ 7 * u = 1 + 2 ^ 13 * v) (odd : Odd v)
    (admitted : (2 ^ 4 * u) % 9 = 1)
    (below : TriplingAgreementBelowWith W P (2 ^ 4 * u)) :
    P (2 ^ 4 * u) ↔ P (9 * (2 ^ 4 * u) - 1) := by
  obtain ⟨k, hk⟩ := odd
  norm_num at physical admitted
  obtain ⟨j, hj⟩ : ∃ j, u = 147235 + 147456 * j := ⟨u / 147456, by omega⟩
  subst hj
  have hB : 2 ^ 4 * (147235 + 147456 * j) = 2355760 + 2 ^ 9 * (4608 * j) := by ring
  have hU : 9 * (2 ^ 4 * (147235 + 147456 * j)) - 1 = 21201839 + 2 ^ 18 * (81 * j) := by
    rw [hB]; omega
  have hC : 9 * (41410 + 41472 * j) - 1 = 372689 + 2 ^ 9 * (729 * j) := by omega
  rw [hU]
  rw [hB] at below ⊢
  have hlow : P (2355760 + 2 ^ 9 * (4608 * j)) ↔ P (41410 + 41472 * j) := by
    rw [label hp 9 (2355760 + 2 ^ 9 * (4608 * j)), lowerFourSeven]
  have hlight := lightOf hw (c := 41410 + 41472 * j) (by omega) (by omega) (by omega)
  have hrank := (extendedTriplingWeight_ge (2355760 + 2 ^ 9 * (4608 * j))).trans
    (hw.1 (2355760 + 2 ^ 9 * (4608 * j)))
  have hpay := below (41410 + 41472 * j) (by omega) (by omega)
    (hlight.trans_lt (lt_of_lt_of_le (by omega) hrank))
  rw [hC] at hpay
  have hup : P (372689 + 2 ^ 9 * (729 * j)) ↔ P (21201839 + 2 ^ 18 * (81 * j)) := by
    rw [label hp 9 (372689 + 2 ^ 9 * (729 * j)), upperFourSevenHelper,
      label hp 18 (21201839 + 2 ^ 18 * (81 * j)), upperFourSevenBase]
  exact hlow.trans (hpay.trans hup)

private theorem lowerFiveEightBase (j : ℕ) :
    shortcutStep^[14] (2444320 + 2 ^ 14 * (288 * j)) = 36254 + 69984 * j := by
  rw [shortcutIterate_add_pow]
  have h1 : shortcutStep^[14] 2444320 = 36254 := by decide
  have h2 : shortcutSlope 14 2444320 = 243 := by decide
  rw [h1, h2]; ring

private theorem lowerFiveEightHelper (j : ℕ) :
    shortcutStep^[4] (64450 + 2 ^ 4 * (7776 * j)) = 36254 + 69984 * j := by
  rw [shortcutIterate_add_pow]
  have h1 : shortcutStep^[4] 64450 = 36254 := by decide
  have h2 : shortcutSlope 4 64450 = 9 := by decide
  rw [h1, h2]; ring

private theorem upperFiveEightBase (j : ℕ) :
    shortcutStep^[19] (21998879 + 2 ^ 19 * (81 * j)) = 91766 + 177147 * j := by
  rw [shortcutIterate_add_pow]
  have h1 : shortcutStep^[19] 21998879 = 91766 := by decide
  have h2 : shortcutSlope 19 21998879 = 2187 := by decide
  rw [h1, h2]; ring

private theorem upperFiveEightHelper (j : ℕ) :
    shortcutStep^[9] (580049 + 2 ^ 9 * (2187 * j)) = 91766 + 177147 * j := by
  rw [shortcutIterate_add_pow]
  have h1 : shortcutStep^[9] 580049 = 91766 := by decide
  have h2 : shortcutSlope 9 580049 = 81 := by decide
  rw [h1, h2]; ring

set_option maxHeartbeats 4000000 in
/-- Clock 13, depth 5, phase 8: every admitted base, every odd cofactor, every compatible `W`. -/
theorem clockThirteen_five_eight {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v : ℕ} (physical : 3 ^ 8 * u = 1 + 2 ^ 13 * v) (odd : Odd v)
    (admitted : (2 ^ 5 * u) % 9 = 1)
    (below : TriplingAgreementBelowWith W P (2 ^ 5 * u)) :
    P (2 ^ 5 * u) ↔ P (9 * (2 ^ 5 * u) - 1) := by
  obtain ⟨k, hk⟩ := odd
  norm_num at physical admitted
  obtain ⟨j, hj⟩ : ∃ j, u = 76385 + 147456 * j := ⟨u / 147456, by omega⟩
  subst hj
  have hB : 2 ^ 5 * (76385 + 147456 * j) = 2444320 + 2 ^ 14 * (288 * j) := by ring
  have hU : 9 * (2 ^ 5 * (76385 + 147456 * j)) - 1 = 21998879 + 2 ^ 19 * (81 * j) := by
    rw [hB]; omega
  have hC : 9 * (64450 + 124416 * j) - 1 = 580049 + 2 ^ 9 * (2187 * j) := by omega
  have hCl : 64450 + 124416 * j = 64450 + 2 ^ 4 * (7776 * j) := by ring
  rw [hU]
  rw [hB] at below ⊢
  have hlow : P (2444320 + 2 ^ 14 * (288 * j)) ↔ P (64450 + 124416 * j) := by
    rw [label hp 14 (2444320 + 2 ^ 14 * (288 * j)), lowerFiveEightBase, hCl,
      label hp 4 (64450 + 2 ^ 4 * (7776 * j)), lowerFiveEightHelper]
  have hlight := lightOf hw (c := 64450 + 124416 * j) (by omega) (by omega) (by omega)
  have hrank := (extendedTriplingWeight_ge (2444320 + 2 ^ 14 * (288 * j))).trans
    (hw.1 (2444320 + 2 ^ 14 * (288 * j)))
  have hpay := below (64450 + 124416 * j) (by omega) (by omega)
    (hlight.trans_lt (lt_of_lt_of_le (by omega) hrank))
  rw [hC] at hpay
  have hup : P (580049 + 2 ^ 9 * (2187 * j)) ↔ P (21998879 + 2 ^ 19 * (81 * j)) := by
    rw [label hp 9 (580049 + 2 ^ 9 * (2187 * j)), upperFiveEightHelper,
      label hp 19 (21998879 + 2 ^ 19 * (81 * j)), upperFiveEightBase]
  exact hlow.trans (hpay.trans hup)

#print axioms clockThirteen_four_seven
#print axioms clockThirteen_five_eight

end CollatzConjecture.TriplingClockThirteenLowDepthHelpers
