import Mathlib

/-! JoinedCylinderConcrete (lean-a, 2026-12-18, lean-0105644e2c0d).

Concrete stage of the joined-cylinder ceiling (n-51c9732efe), complementing
the externally landed abstract core JoinedCylinderCeiling (n-abc3d087a5),
which is not duplicated here.

Established here, sorry-free:
* exact phase period arithmetic: 2^(2*3^k) = 1 + 3^(k+1) * u with u % 3 = 1,
  hence 2^(2*3^k) = 1 mod 3^(k+1), but not mod 3^(k+2), and
  2^(3^k) is not 1 mod 3^(k+1).  So ord = 2*3^(k-1) is the exact
  multiplicative order of 2 modulo 3^k (k >= 1): it is a period, and
  neither maximal proper divisor type 3^(k-1) nor 2*3^(k-2) is.
* cylinder separation: if 2^f divides 3^k * d then 2^f divides d; in
  particular an adjacent pair (d = 1) cannot lie in one f-cylinder with
  f >= 1, and distinct points of one cylinder are at least 2^f apart.

Not established here: the embedding/phase-floor instantiation at actual
joined cylinders, the theta lower bound at actual parameters, and the
adjacent-pair derivation k >= 2 at actual cylinders.  Those remain
explicit hypotheses / open on lean-0105644e2c0d. -/

namespace CollatzConjecture.JoinedCylinderConcrete

/-- Exact lifting form of the phase period: `2^(2*3^k) = 1 + 3^(k+1) * u`
with `u % 3 = 1`. -/
theorem exists_u (k : ℕ) :
    ∃ u : ℕ, u % 3 = 1 ∧ 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * u := by
  induction k with
  | zero => exact ⟨1, rfl, by norm_num⟩
  | succ k ih =>
    obtain ⟨u, hu, h⟩ := ih
    refine ⟨u + 3 * (3 ^ k * u ^ 2 + 3 ^ (2 * k) * u ^ 3), ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left]; exact hu
    · have hA : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
        rw [← pow_mul]; congr 1; ring
      rw [hA, h]
      have e1 : (3 : ℕ) ^ (k + 1 + 1) = 9 * 3 ^ k := by ring
      have e2 : (3 : ℕ) ^ (k + 1) = 3 * 3 ^ k := by ring
      have e3 : (3 : ℕ) ^ (2 * k) = (3 ^ k) ^ 2 := by
        rw [← pow_mul]; congr 1; ring
      rw [e1, e2, e3]
      ring

/-- `2^(2*3^k)` is a period modulo `3^(k+1)`. -/
theorem two_pow_ord_modEq (k : ℕ) :
    2 ^ (2 * 3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)] := by
  obtain ⟨u, -, h⟩ := exists_u k
  rw [h]
  exact Nat.add_mul_mod_self_left 1 (3 ^ (k + 1)) u

/-- The period does not lift: `2^(2*3^k)` is not `1` modulo `3^(k+2)`. -/
theorem not_two_pow_ord_modEq_succ (k : ℕ) :
    ¬ 2 ^ (2 * 3 ^ k) ≡ 1 [MOD 3 ^ (k + 2)] := by
  obtain ⟨u, hu, h⟩ := exists_u k
  intro hmod
  have hdvd : 3 ^ (k + 2) ∣ 2 ^ (2 * 3 ^ k) - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp hmod.symm
  rw [h, Nat.add_sub_cancel_left] at hdvd
  obtain ⟨t, ht⟩ := hdvd
  have hpos : 0 < 3 ^ (k + 1) := by positivity
  have heq : u = 3 * t := by
    apply Nat.mul_left_cancel hpos
    rw [ht, show (3 : ℕ) ^ (k + 2) = 3 * 3 ^ (k + 1) by ring]; ring
  rw [heq] at hu
  simp at hu

/-- The odd part is not a period: `2^(3^k)` is not `1` modulo `3^(k+1)`
(it is `2` modulo `3`). -/
theorem not_two_pow_odd_modEq (k : ℕ) :
    ¬ 2 ^ (3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)] := by
  intro hmod
  have h3 : 2 ^ (3 ^ k) ≡ 1 [MOD 3] :=
    Nat.ModEq.of_dvd (by exact ⟨3 ^ k, by ring⟩) hmod
  obtain ⟨m, hm⟩ : Odd (3 ^ k) := Odd.pow (by decide)
  have hval : 2 ^ (3 ^ k) = 2 * 4 ^ m := by
    rw [hm, pow_succ, pow_mul]; norm_num; ring
  have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have h2 : 2 ^ (3 ^ k) ≡ 2 [MOD 3] := by
    rw [hval]
    exact Nat.ModEq.mul_left 2 (by simpa using h4.pow m)
  have : (2 : ℕ) ≡ 1 [MOD 3] := h2.symm.trans h3
  exact (by decide : ¬ (2 : ℕ) ≡ 1 [MOD 3]) this

/-- Cylinder separation: the factor `3^k` cannot absorb any `2`-power. -/
theorem cylinder_separation {f k d : ℕ} (h : 2 ^ f ∣ 3 ^ k * d) :
    2 ^ f ∣ d := by
  have hcop : Nat.Coprime (2 ^ f) (3 ^ k) := by
    apply Nat.Coprime.pow
    decide
  exact hcop.dvd_of_dvd_mul_left h

/-- An adjacent pair cannot lie in one `f`-cylinder with `f >= 1`. -/
theorem adjacent_not_same_cylinder {f k : ℕ} (hf : 0 < f) :
    ¬ 2 ^ f ∣ 3 ^ k * 1 := by
  intro h
  have h1 : 2 ^ f ∣ 1 := cylinder_separation h
  have : 2 ^ f = 1 := Nat.dvd_one.mp h1
  have hge : 2 ^ f ≥ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hf
  simp at hge
  omega

/-- Distinct points of one cylinder are at least `2^f` apart. -/
theorem distinct_in_cylinder_ge {f k x y : ℕ} (hxy : x < y)
    (h : 2 ^ f ∣ 3 ^ k * (y - x)) : 2 ^ f ≤ y - x :=
  Nat.le_of_dvd (by omega) (cylinder_separation h)

end CollatzConjecture.JoinedCylinderConcrete
