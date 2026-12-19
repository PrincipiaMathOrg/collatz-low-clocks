import Collatz.Community.Ledger.OneFamilyStepBridge
import Collatz.Community.Ledger.TriplingProfile214TowerSlice

/-!
# The one family on the tower slice: under the sparse agreement hypothesis the comparison is one-sided

`TriplingProfile214TowerSlice.comparison_iff` restates the comparison at `B = 10 + 144 k`,
`243 k + 17 = 2^(3+2n+e) w`, as `P (1 + 3^n 2^e w) ↔ P (3^(5+2n+e) w - 1)`. Here:

* `paid_of_height`: for `n ≥ 37` and every `w > 0` the lower exit is below the price,
  `196609 (1 + 3^n 2^e w) ≤ B`;
* `tower_slice_sparse`: hence at a sparse parent, under `TriplingAgreementBelowWith V P B` (the
  hypothesis of `OneFamilyResidual.StepOn`), the comparison at `B` is exactly
  `P (3^(5+2n+e) w - 1) ↔ P 1`, by `OneFamilyStepBridge.labels_of_sparse_below`.

This extends `Profile214MersenneStepExact.sparse_ray_iff` from the ray `w = 1` to every cofactor of the
slice. It proves no comparison: on these members of `S` the open statement is that the tower value
`3^(5+2n+e) w - 1` carries the label of `1`.
-/

namespace CollatzConjecture.OneFamilyTowerSlicePaid
open Function

/-- `27 * 196609 = 5308443`. From height `37` on, the ladder value is below the price. -/
theorem ladder_price_add (m : ℕ) :
    5308443 * 3 ^ (37 + m) + 5308445 ≤ 128 * 4 ^ (37 + m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h3 : 3 ^ (37 + (m + 1)) = 3 * 3 ^ (37 + m) := by ring
    have h4 : 4 ^ (37 + (m + 1)) = 4 * 4 ^ (37 + m) := by ring
    rw [h3, h4]
    generalize 3 ^ (37 + m) = a at ih ⊢
    generalize 4 ^ (37 + m) = b at ih ⊢
    omega

theorem ladder_price (n : ℕ) (hn : 37 ≤ n) : 5308443 * 3 ^ n + 5308445 ≤ 128 * 4 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ladder_price_add m

/-- On the tower slice `243 k + 17 = 2^(3+2n+e) w` with `n ≥ 37`, the lower exit `1 + 3^n 2^e w` of the
parent `B = 10 + 144 k` costs at most `B`: `196609 (1 + 3^n 2^e w) ≤ B`, for every cofactor `w > 0`. -/
theorem paid_of_height (n e w k : ℕ) (hn : 37 ≤ n) (hw : 0 < w)
    (h : 243 * k + 17 = 2 ^ (3 + 2 * n + e) * w) :
    196609 * (1 + 3 ^ n * 2 ^ e * w) ≤ 10 + 144 * k := by
  have hp := ladder_price n hn
  have h2 : 2 ^ (3 + 2 * n + e) = 8 * 4 ^ n * 2 ^ e := by
    rw [pow_add, pow_add, pow_mul]; norm_num
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ e * w := ⟨_, rfl⟩
  have hXpos : 1 ≤ X := by rw [hX]; exact Nat.mul_pos (by positivity) hw
  have h' : 243 * k + 17 = 8 * (4 ^ n * X) := by rw [hX, h, h2]; ring
  have g' : 3 ^ n * 2 ^ e * w = 3 ^ n * X := by rw [hX]; ring
  rw [g']
  have hmul : (5308443 * 3 ^ n + 5308445) * X ≤ 128 * 4 ^ n * X := Nat.mul_le_mul_right X hp
  have e1 : (5308443 * 3 ^ n + 5308445) * X = 5308443 * (3 ^ n * X) + 5308445 * X := by ring
  have e2 : 128 * 4 ^ n * X = 128 * (4 ^ n * X) := by ring
  rw [e1, e2] at hmul
  generalize 3 ^ n * X = A at hmul ⊢
  generalize 4 ^ n * X = Bx at hmul h'
  omega

/-- **Tower slice with the lower exit paid: the comparison is one-sided.** Let `B = 10 + 144 k` with
`243 k + 17 = 2^(3+2n+e) w`, `n ≥ 37`, `w > 0`. If every positive `x` with `196609 x ≤ B` carries the
label of `1`, the comparison at `B` is exactly `P (3^(5+2n+e) w - 1) ↔ P 1`. -/
theorem tower_slice_one_sided {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (n e w k : ℕ) (hn : 37 ≤ n) (hw : 0 < w)
    (h : 243 * k + 17 = 2 ^ (3 + 2 * n + e) * w)
    (labels : ∀ x, 0 < x → 196609 * x ≤ 10 + 144 * k → (P x ↔ P 1)) :
    (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) ↔
      (P (3 ^ (5 + 2 * n + e) * w - 1) ↔ P 1) := by
  have c := TriplingProfile214TowerSlice.comparison_iff hp n e w k h
  have hl : P (1 + 3 ^ n * 2 ^ e * w) ↔ P 1 :=
    labels _ (by positivity) (paid_of_height n e w k hn hw h)
  exact c.trans ⟨fun g => g.symm.trans hl, fun g => hl.trans g.symm⟩

/-- **The same at a sparse parent under the sparse agreement hypothesis.** For `B = 10 + 144 k` in `S`
on the tower slice with `n ≥ 37`, the hypothesis that `OneFamilyResidual.StepOn` hands the prover turns
the comparison at `B` into `P (3^(5+2n+e) w - 1) ↔ P 1`: a tower value against the label of `1`. The
case `e = 0`, `w = 1`, `n = 15 + 81 t` is the ray of `Profile214MersenneStepExact.sparse_ray_iff`. -/
theorem tower_slice_sparse {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (n e w k : ℕ) (hn : 37 ≤ n) (hw : 0 < w)
    (h : 243 * k + 17 = 2 ^ (3 + 2 * n + e) * w)
    (hS : TriplingMersenneSupport.S (10 + 144 * k))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144 * k)) :
    (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) ↔
      (P (3 ^ (5 + 2 * n + e) * w - 1) ↔ P 1) :=
  tower_slice_one_sided hp n e w k hn hw h
    (fun _ px paid => OneFamilyStepBridge.labels_of_sparse_below hp hS below px paid)

end CollatzConjecture.OneFamilyTowerSlicePaid
