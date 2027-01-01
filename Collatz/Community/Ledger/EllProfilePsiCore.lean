import Collatz.Community.Ledger.TopChainHitCore

namespace EllProfilePsi

/-- Abstract core for the ell-profile model and Psi hit criterion:
the profile count form `C(E+R-4, E-2)` equals `C(E+R-4, R-2)` by
binomial symmetry (for `E, R ≥ 2`), the hit constant factors as
`2080 = 2^5 * 65` with `2080 % 3 = 1`, the modulus scale
`3^(v+16) = 3^16 * 3^v`, and a finite-window package: if a hit
predicate depends only on the first `v+16` profile entries, two
profiles agreeing there have the same hit status. The bijection
with Tau=X primitive sets, the definitions of Phi/Psi, and the
donor-tail identification remain unproved; per the critic steer
this model statement gives Q at no single caller. -/
theorem count_symmetry (E R : ℕ) (hE : 2 ≤ E) (hR : 2 ≤ R) :
    Nat.choose (E + R - 4) (E - 2) = Nat.choose (E + R - 4) (R - 2) := by
  have h : E + R - 4 - (E - 2) = R - 2 := by omega
  rw [← h]
  exact (Nat.choose_symm (by omega)).symm

theorem hit_constant : 2080 = 2 ^ 5 * 65 ∧ 2080 % 3 = 1 := by
  norm_num

theorem modulus_scale (v : ℕ) : 3 ^ (v + 16) = 3 ^ 16 * 3 ^ v := by
  rw [pow_add, mul_comm]

theorem window_package
    {Hit : (ℕ → ℕ) → Prop} {v : ℕ}
    (hdep : ∀ a b : ℕ → ℕ,
      (∀ i : ℕ, i ≤ v + 15 → a i = b i) → (Hit a ↔ Hit b))
    (a b : ℕ → ℕ)
    (hab : ∀ i : ℕ, i ≤ v + 15 → a i = b i) :
    Hit a ↔ Hit b :=
  hdep a b hab

theorem package (E R v : ℕ) (hE : 2 ≤ E) (hR : 2 ≤ R) :
    Nat.choose (E + R - 4) (E - 2) = Nat.choose (E + R - 4) (R - 2) ∧
    3 ^ (v + 16) = 3 ^ 16 * 3 ^ v :=
  ⟨count_symmetry E R hE hR, modulus_scale v⟩

end EllProfilePsi
