import Mathlib
import Collatz.Community.Ledger.CycleMinCount
import Collatz.Community.Ledger.CycleExtremeCounts

/-!
# Residues mod 4 at the extremes of a cycle

For odd `x` and odd `y` with `2^e y = 3x + 1`: `e = 1 ↔ x % 4 = 3`.
Hence in a set of odd naturals mapped into itself (`3z+1 = 2^(e z) f z`):
the minimum `m > 1` is `≡ 3 (mod 4)` and the maximum `P` is `≡ 1 (mod 4)`.
-/

namespace CollatzConjecture.CycleExtremeResidues

theorem count_one_iff {x y e : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : 3 * x + 1 = 2 ^ e * y) : e = 1 ↔ x % 4 = 3 := by
  constructor
  · intro he; rw [he, pow_one] at h; omega
  · intro h4
    rcases Nat.lt_or_ge e 2 with hlt | hge
    · interval_cases e
      · simp at h; omega
      · rfl
    · exfalso
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      have : 4 ∣ 3 * x + 1 := ⟨2 ^ k * y, by rw [h, pow_add]; ring⟩
      omega

theorem min_mod_four {A : Finset ℕ} {f e : ℕ → ℕ} {m : ℕ}
    (hA : ∀ x ∈ A, f x ∈ A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hm : m ∈ A) (hmin : ∀ x ∈ A, m ≤ x) (hm1 : 1 < m) :
    m % 4 = 3 :=
  (count_one_iff (hodd m hm) (hodd _ (hA m hm)) (he m hm)).1
    (CycleMinCount.min_count_one hA he hodd hm hmin hm1)

theorem max_mod_four {A : Finset ℕ} {f e : ℕ → ℕ} {P : ℕ}
    (hA : ∀ x ∈ A, f x ∈ A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hP : P ∈ A) (hmax : ∀ x ∈ A, x ≤ P) :
    P % 4 = 1 := by
  have h2 := CycleExtremeCounts.max_count_ge_two hA he hP hmax
  have hne : ¬ e P = 1 := by omega
  rw [count_one_iff (hodd P hP) (hodd _ (hA P hP)) (he P hP)] at hne
  have := hodd P hP
  omega

end CollatzConjecture.CycleExtremeResidues
