import Mathlib

/-!
# Sign propagation along a coprime rotation

Rossi n-981bf06d26 §§3–4 index ranks by `j ↦ j + R (mod K)` with `gcd(R, K) = 1` and argue:
"a nonpositive value stays nonpositive under `T`, impossible since the sum is positive".
* `invariant_all`: a `T`-invariant predicate holding at one point holds everywhere if every
  point is reached from every other by iterating `T`.
* `rotation_transitive`: on `ZMod K`, `x ↦ R + x` with `R` a unit reaches every point.
* `all_pos_of_sum_pos`: if `D x ≤ 0 → D (T x) ≤ 0`, `T` is transitive on a finite type and
  `Σ D > 0`, then every `D x > 0`.
-/

namespace CollatzConjecture.RotationSignPropagation

theorem invariant_all {α : Type*} {T : α → α} {N : α → Prop} (hinv : ∀ j, N j → N (T j))
    (htrans : ∀ i j, ∃ n, T^[n] i = j) {i : α} (hi : N i) : ∀ j, N j := by
  intro j
  obtain ⟨n, rfl⟩ := htrans i j
  induction n with
  | zero => simpa using hi
  | succ n ih => rw [Function.iterate_succ_apply']; exact hinv _ ih

theorem rotation_transitive {K : ℕ} [NeZero K] {R : ZMod K} (hR : IsUnit R) :
    ∀ i j : ZMod K, ∃ n, (fun x => R + x)^[n] i = j := by
  intro i j
  obtain ⟨u, rfl⟩ := hR
  refine ⟨((j - i) * ↑u⁻¹).val, ?_⟩
  rw [add_left_iterate, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul,
    mul_one]
  simp

theorem all_pos_of_sum_pos {α : Type*} [Fintype α] {T : α → α} {D : α → ℤ}
    (hinv : ∀ j, D j ≤ 0 → D (T j) ≤ 0) (htrans : ∀ i j, ∃ n, T^[n] i = j)
    (hsum : 0 < ∑ j, D j) : ∀ j, 0 < D j := by
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hall := invariant_all (N := fun j => D j ≤ 0) hinv htrans hi
  have : ∑ j, D j ≤ 0 := Finset.sum_nonpos (fun j _ => hall j)
  omega

/-- The coprime rotation on `ZMod K`. -/
theorem rotation_all_pos {K : ℕ} [NeZero K] {R : ZMod K} (hR : IsUnit R) {D : ZMod K → ℤ}
    (hinv : ∀ j, D j ≤ 0 → D (R + j) ≤ 0) (hsum : 0 < ∑ j, D j) : ∀ j, 0 < D j :=
  all_pos_of_sum_pos (T := fun x => R + x) hinv (rotation_transitive hR) hsum

end CollatzConjecture.RotationSignPropagation
