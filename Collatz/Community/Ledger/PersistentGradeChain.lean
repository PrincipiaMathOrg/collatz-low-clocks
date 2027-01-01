import Mathlib

namespace CollatzConjecture.PersistentGradeChain

/-- One step in `u`-coordinates (`u = x + 1`), over ℚ so the four
parity-case formulas are exact without divisibility side conditions.
`p = u mod 2`, `q = v mod 2` select the case; grade restricted to
`g ≥ 0` (explicit hypothesis of this file, per spec). -/
def stepU (p : Bool) (u : ℚ) : ℚ := if p then (u + 1) / 2 else 3 * u / 2

/-- The four parity-case transitions for
`delta = u - 3^g * v`, with `g' = g, g, g-1, g+1` respectively. -/
theorem transitions {u v : ℚ} {g : ℕ} (hg : 1 ≤ g) :
    stepU true u - 3 ^ g * stepU true v = ((u - 3 ^ g * v) + 1 - 3 ^ g) / 2 ∧
    stepU false u - 3 ^ g * stepU false v = 3 * (u - 3 ^ g * v) / 2 ∧
    stepU true u - 3 ^ (g - 1) * stepU false v = ((u - 3 ^ g * v) + 1) / 2 ∧
    stepU false u - 3 ^ (g + 1) * stepU true v =
      (3 * (u - 3 ^ g * v) - 3 ^ (g + 1)) / 2 := by
  refine ⟨by simp [stepU]; ring, by simp [stepU]; ring, ?_, by simp [stepU]; ring⟩
  have h3 : (3 : ℚ) ^ (g - 1) * 3 = 3 ^ g := by
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    simp [pow_succ]
  simp [stepU]
  have : (3 : ℚ) ^ (g - 1) * (3 * v / 2) = 3 ^ g * v / 2 := by
    rw [← h3]; ring
  rw [this]; ring

/-- Parity relation `p = delta + q (mod 2)` for integers:
`delta = u - 3^g * v` with `3^g` odd gives
`delta ≡ u + v (mod 2)`. -/
theorem parity_relation {u v : ℤ} {g : ℕ} :
    (u - 3 ^ g * v) % 2 = (u + v) % 2 := by
  have hodd : (3 : ℤ) ^ g % 2 = 1 := by
    induction g with
    | zero => norm_num
    | succ n ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
  have h1 : (u - 3 ^ g * v) % 2 = (u - v) % 2 := by
    rw [Int.sub_emod, Int.mul_emod, hodd]
    norm_num
  rw [h1]
  omega

/-- Merge state: `(g, delta) = (0, 0)` iff grade zero and `u = v`. -/
theorem merge_iff {u v : ℚ} {g : ℕ} :
    (g = 0 ∧ u - 3 ^ g * v = 0) ↔ (g = 0 ∧ u = v) := by
  constructor
  · rintro ⟨rfl, h⟩
    simp at h ⊢
    linarith
  · rintro ⟨rfl, rfl⟩
    simp

/-- Gateway/sign: before merge (`delta < 0`, `g ≥ 0` in the ℕ grade),
every parity case gives `delta' ≤ 0`, and `delta' = 0` only in the
`p=1, q=0` case from `delta = -1`; reaching merge `(0,0)` then forces
the gateway state `(g, delta) = (1, -1)` followed by `p=1, q=0`. -/
theorem gateway {d : ℤ} {g : ℕ} (hd : d < 0) :
    ((d : ℚ) + 1 - 3 ^ g) / 2 ≤ 0 ∧ 3 * (d : ℚ) / 2 < 0 ∧
    ((d : ℚ) + 1) / 2 ≤ 0 ∧ (3 * (d : ℚ) - 3 ^ (g + 1)) / 2 < 0 ∧
    (((d : ℚ) + 1 - 3 ^ g) / 2 = 0 → False) ∧
    (((d : ℚ) + 1) / 2 = 0 → d = -1) := by
  have h3 : (1 : ℚ) ≤ 3 ^ g := one_le_pow₀ (by norm_num)
  have h3' : (0 : ℚ) < 3 ^ (g + 1) := by positivity
  have hd1 : (d : ℚ) ≤ -1 := by exact_mod_cast (by omega : d ≤ -1)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro h
    have : (d : ℚ) = 3 ^ g - 1 := by linarith
    linarith
  · intro h
    have : (d : ℚ) = -1 := by linarith
    exact_mod_cast this

end CollatzConjecture.PersistentGradeChain
