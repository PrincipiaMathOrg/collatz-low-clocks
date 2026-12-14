import Mathlib.Tactic

namespace CollatzConjecture.MixedObstructionExact

/-- The H=3 mixed-block link equations (part lean-7a4cc72946d0). -/
def Link (l q w v : ℕ) : Prop :=
  3 ≤ q ∧ 3 ^ q * w = 55 + 65536 * l ∧ 2 ^ q * w = 17 + 243 * v

/-- Exact obstruction: a link forces `l ≡ 2 [MOD 3]`, `3 ∤ w`,
    `v₃(55 + 65536*l) = q` (stated as exact divisibility), and
    `v₃(81*l) = 4` (exact divisibility). In particular `3 ∣ l` is
    impossible and the `v₃(k) ≥ 5` family is empty. -/
theorem link_forces {l q w v : ℕ} (h : Link l q w v) :
    l % 3 = 2 ∧ ¬ 3 ∣ w ∧ w ≠ 0 ∧ l ≠ 0 ∧
    3 ^ q ∣ 55 + 65536 * l ∧ ¬ 3 ^ (q + 1) ∣ 55 + 65536 * l ∧
    81 ∣ 81 * l ∧ ¬ 243 ∣ 81 * l ∧ ¬ 3 ∣ l := by
  obtain ⟨hq, h1, h2⟩ := h
  have hw : w ≠ 0 := by
    rintro rfl; simp at h1; omega
  have h3w : ¬ 3 ∣ w := by
    intro hd
    have : (2 ^ q * w) % 3 = 0 := by
      obtain ⟨c, rfl⟩ := hd
      rw [Nat.mul_mod, Nat.mul_mod_right]; simp
    rw [h2] at this
    omega
  have hl : l % 3 = 2 := by
    have hmod : (55 + 65536 * l) % 3 = 0 := by
      rw [← h1]
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [pow_succ]
      have : 3 ∣ 3 ^ r * 3 * w := ⟨3 ^ r * w, by ring⟩
      exact Nat.mod_eq_zero_of_dvd this
    omega
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl
  have h3l : ¬ 3 ∣ l := by
    intro hd; rw [Nat.dvd_iff_mod_eq_zero] at hd; omega
  refine ⟨hl, h3w, hw, hl0, ⟨w, h1.symm⟩, ?_, Dvd.intro _ rfl, ?_, h3l⟩
  · intro hd
    obtain ⟨c, hc⟩ := hd
    rw [← h1, pow_succ] at hc
    have hpos : 0 < 3 ^ q := by positivity
    have : w = 3 * c := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc 3 ^ q * w = 3 ^ q * 3 * c := hc
        _ = 3 ^ q * (3 * c) := by ring
    exact h3w ⟨c, this⟩
  · intro hd
    obtain ⟨c, hc⟩ := hd
    have : l = 3 * c := by omega
    exact h3l ⟨c, this⟩

/-- No link has `3 ∣ l`, for any `q ≥ 1` (a fortiori all `q ≥ 3`),
    and degenerate `w = 0` / `l = 0` links do not exist. -/
theorem no_three_dvd_l {l q w v : ℕ} (h : Link l q w v) : ¬ 3 ∣ l :=
  (link_forces h).2.2.2.2.2.2.2.2

/-- The `v₃(k) ≥ 5` count is zero: no link satisfies `243 ∣ 81 * l`. -/
theorem v3_ge_five_empty {l q w v : ℕ} (h : Link l q w v) :
    ¬ 243 ∣ 81 * l :=
  (link_forces h).2.2.2.2.2.2.2.1

/-- Factorization form: `v₃(55 + 65536*l) = q` and `v₃(81*l) = 4`. -/
theorem link_factorization {l q w v : ℕ} (h : Link l q w v) :
    (55 + 65536 * l).factorization 3 = q ∧ (81 * l).factorization 3 = 4 := by
  have hf := link_forces h
  obtain ⟨hq, h1, h2⟩ := h
  have hw : w ≠ 0 := hf.2.2.1
  have hl0 : l ≠ 0 := hf.2.2.2.1
  have h3w : ¬ 3 ∣ w := hf.2.1
  have h3l : ¬ 3 ∣ l := hf.2.2.2.2.2.2.2.2
  constructor
  · rw [← h1, Nat.factorization_mul (by positivity) hw,
      Nat.factorization_pow]
    simp [Nat.Prime.factorization (by norm_num : Nat.Prime 3),
      Nat.factorization_eq_zero_of_not_dvd h3w]
  · have h81 : (81 : ℕ) = 3 ^ 4 := by norm_num
    rw [h81, Nat.factorization_mul (by positivity) hl0,
      Nat.factorization_pow]
    simp [Nat.Prime.factorization (by norm_num : Nat.Prime 3),
      Nat.factorization_eq_zero_of_not_dvd h3l]

#print axioms link_forces
#print axioms link_factorization

end CollatzConjecture.MixedObstructionExact
