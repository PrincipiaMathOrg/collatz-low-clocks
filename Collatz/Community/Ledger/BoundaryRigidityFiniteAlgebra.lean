import Mathlib

namespace CollatzConjecture
namespace BoundaryRigidityFiniteAlgebra

/-- The `n = 7` chain equation `(3u+1)/(3*2^t) = 152`, cleared of
denominators, is impossible modulo `3`: the left side is `1 mod 3`
while `456 * 2^t` is `0 mod 3`. -/
theorem chain_152_impossible (u t : ℕ) : 3 * u + 1 ≠ 456 * 2 ^ t := by
  intro h
  have h3 : (3 * u + 1) % 3 = (456 * 2 ^ t) % 3 := by rw [h]
  simp [Nat.add_mod, Nat.mul_mod] at h3

/-- An isolated `alpha = 152` state has `a = 152 * 2^s`, which is even
and `0 mod 8`; so the odd-`a` exits and the `a ≡ 5 (mod 8)` exit are
all impossible. -/
theorem iso_152_no_exit (s : ℕ) :
    Even (152 * 2 ^ s) ∧ (152 * 2 ^ s) % 8 = 0 ∧
      ¬ Odd (152 * 2 ^ s) ∧ (152 * 2 ^ s) % 8 ≠ 5 := by
  refine ⟨⟨76 * 2 ^ s, by ring⟩, by omega, ?_, by omega⟩
  rintro ⟨k, hk⟩
  omega

/-- The rigid `n = 7` state's `Z = 192a - 13b` with `a = 152 * 2^s` and
`b = 2187 * 2^s` equals `753 * 2^s` (exact: `192*152 - 13*2187 = 753`). -/
theorem rigid_Z (s : ℕ) :
    192 * (152 * 2 ^ s) - 13 * (2187 * 2 ^ s) = 753 * 2 ^ s := by
  have h : 192 * (152 * 2 ^ s) = 13 * (2187 * 2 ^ s) + 753 * 2 ^ s := by ring
  omega

/-- The `H`-exit table for `n < 7`: `Phi_Y / const_n` is never an integer
(each fraction, in lowest terms, has denominator a nontrivial power of
`3`), so no integer `a` at `s = 0` can realise it.  Stated as: no
natural `a` satisfies the cleared equation. -/
theorem H_table_noninteger :
    (∀ a : ℕ, 2187 * a ≠ 311296) ∧ (∀ a : ℕ, 729 * a ≠ 77824) ∧
    (∀ a : ℕ, 243 * a ≠ 9728) ∧ (∀ a : ℕ, 81 * a ≠ 4864) ∧
    (∀ a : ℕ, 27 * a ≠ 2432) ∧ (∀ a : ℕ, 9 * a ≠ 608) ∧
    (∀ a : ℕ, 3 * a ≠ 304) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a h <;> omega

/-- The finite list of `Phi_Y` states with `s ≤ 1` from the source note,
as `(n, s, a)` triples.  Completeness of this enumeration (from
`alpha ≤ Phi_Y / const_n` and the exact `Phi` equation) is an explicit
hypothesis of the consumer theorem below, not proved here. -/
def states : List (ℕ × ℕ × ℕ) :=
  [(0,0,139),(0,1,278),(0,1,279),(0,1,281),(1,0,105),(1,1,209),
   (1,1,210),(1,1,211),(2,0,39),(2,1,78),(2,1,79),(3,0,59),
   (3,1,118),(3,1,119),(4,0,89),(4,1,178),(4,1,179),(5,0,67),
   (5,1,134),(6,0,101),(6,1,202),(7,0,152),(7,1,304)]

/-- Every listed state has `n ≤ 7` and `s ≤ 1`, and the only listed state
with `a ≡ 5 (mod 8)` (the `J`-congruence) is `(6, 0, 101)`, whose
validity index `i = 1 < 3` makes the `J` exit invalid in the source. -/
theorem states_check :
    (∀ p ∈ states, p.1 ≤ 7 ∧ p.2.1 ≤ 1) ∧
    (∀ p ∈ states, p.2.2 % 8 = 5 → p = (6, 0, 101)) := by
  decide

/-- Consumer form: given completeness of `states` for `Phi_Y` states with
`s ≤ 1` (explicit hypothesis), any such state other than `(6,0,101)`
fails the `J`-congruence `a ≡ 5 (mod 8)`. -/
theorem no_J_exit_of_complete (PhiState : ℕ → ℕ → ℕ → Prop)
    (hcomplete : ∀ n s a : ℕ, PhiState n s a → s ≤ 1 → (n, s, a) ∈ states)
    {n s a : ℕ} (hphi : PhiState n s a) (hs : s ≤ 1)
    (hne : (n, s, a) ≠ (6, 0, 101)) :
    a % 8 ≠ 5 := by
  intro h5
  exact hne (states_check.2 _ (hcomplete n s a hphi hs) h5)

end BoundaryRigidityFiniteAlgebra
end CollatzConjecture
