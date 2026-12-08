import Mathlib

namespace CollatzConjecture.KummerParseval

open scoped BigOperators

noncomputable def characterTransform {k : ℕ} [NeZero k]
    (ψ : AddChar (ZMod k) ℂ) (a : ZMod k → ℂ) (j : ZMod k) : ℂ :=
  ∑ r : ZMod k, a r * ψ (r * j)

theorem character_orthogonality {k : ℕ} [NeZero k]
    (ψ : AddChar (ZMod k) ℂ) (hψ : ψ.IsPrimitive) (r s : ZMod k) :
    (∑ j : ZMod k, ψ (r * j) * (starRingEnd ℂ) (ψ (s * j))) =
      if r = s then (k : ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj ψ, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← sub_mul]
  by_cases h : r = s
  · simp [h, mul_comm, ZMod.card]
  · simpa [h, mul_comm, sub_eq_zero, ZMod.card] using
      AddChar.sum_mulShift (r - s) hψ

theorem transform_pairing {k : ℕ} [NeZero k]
    (ψ : AddChar (ZMod k) ℂ) (hψ : ψ.IsPrimitive) (a : ZMod k → ℂ) :
    (∑ j : ZMod k,
      characterTransform ψ a j * (starRingEnd ℂ) (characterTransform ψ a j)) =
        (k : ℂ) * ∑ r : ZMod k, a r * (starRingEnd ℂ) (a r) := by
  classical
  calc
    _ = ∑ j : ZMod k, ∑ r : ZMod k, ∑ s : ZMod k,
        (a r * (starRingEnd ℂ) (a s)) *
          (ψ (r * j) * (starRingEnd ℂ) (ψ (s * j))) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [characterTransform, map_sum, map_mul]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = ∑ r : ZMod k, ∑ s : ZMod k, ∑ j : ZMod k,
        (a r * (starRingEnd ℂ) (a s)) *
          (ψ (r * j) * (starRingEnd ℂ) (ψ (s * j))) := by
      calc
        _ = ∑ r : ZMod k, ∑ j : ZMod k, ∑ s : ZMod k,
            (a r * (starRingEnd ℂ) (a s)) *
              (ψ (r * j) * (starRingEnd ℂ) (ψ (s * j))) := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro r _
          exact Finset.sum_comm
    _ = ∑ r : ZMod k, ∑ s : ZMod k,
        (a r * (starRingEnd ℂ) (a s)) *
          (if r = s then (k : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.mul_sum, character_orthogonality ψ hψ]
    _ = (k : ℂ) * ∑ r : ZMod k, a r * (starRingEnd ℂ) (a r) := by
      simp [Finset.mul_sum, mul_comm]

/-- Finite Parseval for every primitive character of ZMod k. -/
theorem sum_norm_sq_transform {k : ℕ} [NeZero k]
    (ψ : AddChar (ZMod k) ℂ) (hψ : ψ.IsPrimitive) (a : ZMod k → ℂ) :
    (∑ j : ZMod k, ‖characterTransform ψ a j‖ ^ 2) =
      (k : ℝ) * ∑ r : ZMod k, ‖a r‖ ^ 2 := by
  have h := transform_pairing ψ hψ a
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  apply Complex.ofReal_injective
  push_cast at h ⊢
  exact h

theorem sum_zmod_val_eq_sum_fin {k : ℕ} [NeZero k] {β : Type*} [AddCommMonoid β]
    (f : ℕ → β) :
    (∑ r : ZMod k, f r.val) = ∑ r : Fin k, f r.val := by
  cases k with
  | zero => exact False.elim ((NeZero.ne (0 : ℕ)) rfl)
  | succ k => rfl

theorem weighted_coefficient_norm (c : ℤ) (t : ℝ) (r : ℕ) :
    ‖(c : ℂ) * (t : ℂ) ^ r‖ ^ 2 = t ^ (2 * r) * (c : ℝ) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, map_mul, map_pow]
  simp only [Complex.normSq_intCast, Complex.normSq_ofReal, ← pow_two, ← pow_mul]
  ring

/-- Weighted Parseval on the k equally spaced roots. No sign restriction on t
is needed for this identity; the norm application supplies positive t later. -/
theorem polynomial_weighted_parseval (k : ℕ) (hk : 0 < k)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ k) (t : ℝ)
    (R : Polynomial ℤ) (hR : R.natDegree < k) :
    (∑ j : Fin k, ‖R.eval₂ (Int.castRingHom ℂ) (ζ ^ j.val * (t : ℂ))‖ ^ 2) =
      (k : ℝ) * ∑ r : Fin k, t ^ (2 * r.val) * (R.coeff r.val : ℝ) ^ 2 := by
  let : NeZero k := ⟨hk.ne'⟩
  let ψ : AddChar (ZMod k) ℂ := AddChar.zmodChar k hζ.pow_eq_one
  have hψ : ψ.IsPrimitive :=
    AddChar.zmodChar_primitive_of_primitive_root k hζ
  let a : ZMod k → ℂ := fun r => (R.coeff r.val : ℂ) * (t : ℂ) ^ r.val
  have hchar (r j : ZMod k) : ψ (r * j) = (ζ ^ j.val) ^ r.val := by
    have hn : r.val • j = r * j := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [← hn, AddChar.map_nsmul_eq_pow]
    rfl
  have hsample (j : ZMod k) :
      characterTransform ψ a j =
        R.eval₂ (Int.castRingHom ℂ) (ζ ^ j.val * (t : ℂ)) := by
    rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℂ) hR]
    change (∑ r : ZMod k,
      ((R.coeff r.val : ℂ) * (t : ℂ) ^ r.val) * ψ (r * j)) = _
    simp_rw [hchar]
    rw [sum_zmod_val_eq_sum_fin
      (fun r : ℕ => (R.coeff r : ℂ) * (t : ℂ) ^ r * (ζ ^ j.val) ^ r),
      Fin.sum_univ_eq_sum_range
        (fun r : ℕ => (R.coeff r : ℂ) * (t : ℂ) ^ r * (ζ ^ j.val) ^ r)]
    apply Finset.sum_congr rfl
    intro r _
    change ((R.coeff r : ℂ) * (t : ℂ) ^ r) * (ζ ^ j.val) ^ r =
      (R.coeff r : ℂ) * (ζ ^ j.val * (t : ℂ)) ^ r
    rw [mul_pow]
    ring
  have hp := sum_norm_sq_transform ψ hψ a
  simp_rw [hsample] at hp
  have hleft :
      (∑ j : ZMod k, ‖R.eval₂ (Int.castRingHom ℂ) (ζ ^ j.val * (t : ℂ))‖ ^ 2) =
        ∑ j : Fin k, ‖R.eval₂ (Int.castRingHom ℂ) (ζ ^ j.val * (t : ℂ))‖ ^ 2 :=
    sum_zmod_val_eq_sum_fin
      (fun j : ℕ => ‖R.eval₂ (Int.castRingHom ℂ) (ζ ^ j * (t : ℂ))‖ ^ 2)
  have hright : (∑ r : ZMod k, ‖a r‖ ^ 2) =
      ∑ r : Fin k, t ^ (2 * r.val) * (R.coeff r.val : ℝ) ^ 2 := by
    calc
      _ = ∑ r : ZMod k, t ^ (2 * r.val) * (R.coeff r.val : ℝ) ^ 2 := by
        apply Finset.sum_congr rfl
        intro r _
        exact weighted_coefficient_norm _ _ _
      _ = _ := sum_zmod_val_eq_sum_fin
        (fun r : ℕ => t ^ (2 * r) * (R.coeff r : ℝ) ^ 2)
  rw [hleft, hright] at hp
  exact hp


noncomputable def energy (k : ℕ) (t : ℝ) (R : Polynomial ℤ) : ℝ :=
  ∑ r ∈ Finset.range k, t ^ (2 * r) * (R.coeff r : ℝ) ^ 2

theorem eval_parseval (k : ℕ) (hk : 0 < k)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ k) (t : ℝ)
    (R : Polynomial ℤ) (hR : R.natDegree < k) :
    (∑ j ∈ Finset.range k,
      ‖R.eval₂ (Int.castRingHom ℂ) (ζ ^ j * (t : ℂ))‖ ^ 2) =
        (k : ℝ) * energy k t R := by
  have h := polynomial_weighted_parseval k hk ζ hζ t R hR
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ => ‖R.eval₂ (Int.castRingHom ℂ) (ζ ^ j * (t : ℂ))‖ ^ 2),
    Fin.sum_univ_eq_sum_range
      (fun r : ℕ => t ^ (2 * r) * (R.coeff r : ℝ) ^ 2)] at h
  simpa only [energy] using h

end CollatzConjecture.KummerParseval
