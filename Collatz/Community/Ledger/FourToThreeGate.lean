import Collatz.Community.Ledger.FourToThreeHit
import Collatz.Ledger.SignedShortcutClock

/-!
# Gates of the 4-to-3 direct hit

Paper source: n-e86a86f786 §1 (gate lemma of the `(Δ, ρ)` chain), on n-09bbd42714 and
n-71ff61dfa8; part think-f0ef5153dbf0. `Hit x k r` is the direct merger of `FourToThreeHit`.

Write `p = T^(k+2) (x + 36 r)`, `q = T^k (x + 27 r)` and `δ = o_{k+2}(x + 36 r) - o_k(x + 27 r)`.

* `hit_of_succ_slope`: when `δ = 1` (equal slopes), a hit at depth `k + 1` is already a hit
  at depth `k`; in the chain, a nonzero `Δ` at `ρ = 1` never reaches `0`.
* `first_hit_iff`: a class that is not hit at depth `k` is hit at depth `k + 1` exactly at
  one of the two gates: `δ = 0, q = 3p + 1, p` odd, or `δ = 2, p = 3q + 1, q` odd.
  These are the chain states `(Δ, ρ) = (-1/3, 1/3)` and `(1, 3)`.
-/

namespace CollatzConjecture.FourToThreeGate

open CollatzConjecture.FourToThreeHit

theorem oddCount_one_of_even {n : ℕ} (h : Even n) : shortcutOddCount 1 n = 0 := by
  show shortcutOddCount 0 (shortcutStep n) + (if Even n then 0 else 1) = 0
  rw [ite_eq_left h]
  rfl

theorem oddCount_one_of_not_even {n : ℕ} (h : ¬Even n) : shortcutOddCount 1 n = 1 := by
  show shortcutOddCount 0 (shortcutStep n) + (if Even n then 0 else 1) = 1
  rw [ite_eq_right h]
  rfl

/-- Two inputs with the same image whose shifts by `2 c` also share an image are equal. -/
theorem step_cancel {p q c : ℕ} (hc : 0 < c) (h1 : shortcutStep p = shortcutStep q)
    (h2 : shortcutStep (p + 2 * c) = shortcutStep (q + 2 * c)) : p = q := by
  rcases Nat.even_or_odd p with hp | hp <;> rcases Nat.even_or_odd q with hq | hq
  · have a1 := two_mul_step_of_even hp
    have a2 := two_mul_step_of_even hq
    omega
  · have a1 := two_mul_step_of_even hp
    have a2 := two_mul_step_of_not_even (Nat.not_even_iff_odd.2 hq)
    have a3 := two_mul_step_of_even (hp.add (even_two_mul c))
    have a4 := two_mul_step_of_not_even (Nat.not_even_iff_odd.2 (hq.add_even (even_two_mul c)))
    omega
  · have a1 := two_mul_step_of_not_even (Nat.not_even_iff_odd.2 hp)
    have a2 := two_mul_step_of_even hq
    have a3 := two_mul_step_of_not_even (Nat.not_even_iff_odd.2 (hp.add_even (even_two_mul c)))
    have a4 := two_mul_step_of_even (hq.add (even_two_mul c))
    omega
  · have a1 := two_mul_step_of_not_even (Nat.not_even_iff_odd.2 hp)
    have a2 := two_mul_step_of_not_even (Nat.not_even_iff_odd.2 hq)
    omega

/-- The value equation one depth later, as one more step on each side. -/
theorem succ_value {x k u : ℕ} (h : shortcutStep^[k + 1 + 2] (x + 36 * u) =
    shortcutStep^[k + 1] (x + 27 * u)) :
    shortcutStep (shortcutStep^[k + 2] (x + 36 * u)) =
      shortcutStep (shortcutStep^[k] (x + 27 * u)) := by
  rw [show k + 1 + 2 = (k + 2) + 1 by omega,
    Function.iterate_succ_apply' shortcutStep (k + 2) (x + 36 * u),
    Function.iterate_succ_apply' shortcutStep k (x + 27 * u)] at h
  exact h

/-- At equal slopes no new hit appears: a hit at depth `k + 1` is already one at depth `k`. -/
theorem hit_of_succ_slope {x k r : ℕ} (h : Hit x (k + 1) r)
    (hs : shortcutOddCount (k + 2) (x + 36 * r) = shortcutOddCount k (x + 27 * r) + 1) :
    Hit x k r := by
  rw [hit_iff_value]
  refine ⟨?_, hs⟩
  have hα := (slope_iff _ _).2 hs
  have h1 := succ_value (h r Nat.ModEq.rfl)
  have hmod : r + 2 ^ k * 2 ≡ r [MOD 2 ^ (k + 1)] := by
    show (r + 2 ^ k * 2) % 2 ^ (k + 1) = r % 2 ^ (k + 1)
    rw [← pow_succ]
    exact Nat.add_mod_right r _
  have h2 := succ_value (h (r + 2 ^ k * 2) hmod)
  rw [iterA, iterB, ← hα] at h2
  have hc : 0 < 3 ^ shortcutOddCount (k + 2) (x + 36 * r) * 9 := by positivity
  apply step_cancel hc h1
  rw [mul_comm 2]
  exact h2

/-- First hits happen exactly at the two gates. -/
theorem first_hit_iff {x k r : ℕ} (hn : ¬Hit x k r) :
    Hit x (k + 1) r ↔
      (shortcutOddCount (k + 2) (x + 36 * r) = shortcutOddCount k (x + 27 * r) ∧
        shortcutStep^[k] (x + 27 * r) = 3 * shortcutStep^[k + 2] (x + 36 * r) + 1 ∧
        ¬Even (shortcutStep^[k + 2] (x + 36 * r))) ∨
      (shortcutOddCount (k + 2) (x + 36 * r) = shortcutOddCount k (x + 27 * r) + 2 ∧
        shortcutStep^[k + 2] (x + 36 * r) = 3 * shortcutStep^[k] (x + 27 * r) + 1 ∧
        ¬Even (shortcutStep^[k] (x + 27 * r))) := by
  have eA := shortcutOddCount_add (k + 2) 1 (x + 36 * r)
  have eB := shortcutOddCount_add k 1 (x + 27 * r)
  rw [show k + 2 + 1 = k + 1 + 2 by omega] at eA
  rw [hit_iff_value]
  constructor
  · rintro ⟨hv, hs⟩
    have hne : shortcutOddCount (k + 2) (x + 36 * r) ≠ shortcutOddCount k (x + 27 * r) + 1 :=
      fun h1 => hn (hit_of_succ_slope ((hit_iff_value x (k + 1) r).2 ⟨hv, hs⟩) h1)
    have hT := succ_value hv
    by_cases hp : Even (shortcutStep^[k + 2] (x + 36 * r)) <;>
      by_cases hq : Even (shortcutStep^[k] (x + 27 * r))
    · have o1 := oddCount_one_of_even hp
      have o2 := oddCount_one_of_even hq
      exfalso
      omega
    · have o1 := oddCount_one_of_even hp
      have o2 := oddCount_one_of_not_even hq
      have a1 := two_mul_step_of_even hp
      have a2 := two_mul_step_of_not_even hq
      right
      exact ⟨by omega, by omega, hq⟩
    · have o1 := oddCount_one_of_not_even hp
      have o2 := oddCount_one_of_even hq
      have a1 := two_mul_step_of_not_even hp
      have a2 := two_mul_step_of_even hq
      left
      exact ⟨by omega, by omega, hp⟩
    · have o1 := oddCount_one_of_not_even hp
      have o2 := oddCount_one_of_not_even hq
      exfalso
      omega
  · rintro (⟨hs, hv, hp⟩ | ⟨hs, hv, hq⟩)
    · have hq : Even (shortcutStep^[k] (x + 27 * r)) := by
        rw [hv]
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 hp
        exact ⟨3 * m + 2, by omega⟩
      have o1 := oddCount_one_of_not_even hp
      have o2 := oddCount_one_of_even hq
      have a1 := two_mul_step_of_not_even hp
      have a2 := two_mul_step_of_even hq
      refine ⟨?_, by omega⟩
      rw [show k + 1 + 2 = (k + 2) + 1 by omega,
        Function.iterate_succ_apply' shortcutStep (k + 2) (x + 36 * r),
        Function.iterate_succ_apply' shortcutStep k (x + 27 * r)]
      omega
    · have hp : Even (shortcutStep^[k + 2] (x + 36 * r)) := by
        rw [hv]
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 hq
        exact ⟨3 * m + 2, by omega⟩
      have o1 := oddCount_one_of_even hp
      have o2 := oddCount_one_of_not_even hq
      have a1 := two_mul_step_of_even hp
      have a2 := two_mul_step_of_not_even hq
      refine ⟨?_, by omega⟩
      rw [show k + 1 + 2 = (k + 2) + 1 by omega,
        Function.iterate_succ_apply' shortcutStep (k + 2) (x + 36 * r),
        Function.iterate_succ_apply' shortcutStep k (x + 27 * r)]
      omega

#print axioms CollatzConjecture.FourToThreeGate.step_cancel
#print axioms CollatzConjecture.FourToThreeGate.hit_of_succ_slope
#print axioms CollatzConjecture.FourToThreeGate.first_hit_iff

end CollatzConjecture.FourToThreeGate
