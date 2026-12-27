import Collatz.Community.Ledger.ProtectedCrestMerger

/-!
# Residual crest tail visitor

CRT progression `n = 2^(k+1) * t - 1` with `3^(k+1) ∣ n` and
`3^(k+2) * t ≡ 1 (mod 2^(h+2))`, `h ≡ 4 (mod 6)`, `k ≥ 11`.
Conditional on the orbit value `q = T^(k+h+3) n` satisfying
`9 ∣ q + 1` and `4 * (q + 1) < 9 * (n + 1)`, the visitor
`z = 4 * (q + 1) / 9 - 1` satisfies `0 < z < n`, `T^2 z = q`, and
`MeetsSmaller n`.  The orbit properties of `q` are explicit
hypotheses; `ProtectedCrestMerger` is the generic landed visitor.
-/

namespace CollatzConjecture.CrestTailVisitor

open Function

/-- The visitor from a crest orbit value divisible by 9 after `+1`. -/
theorem visitor {n q : ℕ} (hq : 9 ∣ q + 1)
    (hbound : 4 * (q + 1) < 9 * (n + 1)) :
    ∃ z : ℕ, 0 < z ∧ z < n ∧ shortcutStep^[2] z = q := by
  obtain ⟨u, hu⟩ := hq
  have hu1 : 1 ≤ u := by omega
  refine ⟨4 * u - 1, by omega, by omega, ?_⟩
  have step1 : shortcutStep (4 * u - 1) = 6 * u - 1 := by
    have hodd : ¬ Even (4 * u - 1) := by rintro ⟨r, hr⟩; omega
    simp only [shortcutStep, if_neg hodd]
    have h : 3 * (4 * u - 1) + 1 = 2 * (6 * u - 1) := by omega
    rw [h]
    omega
  have step2 : shortcutStep (6 * u - 1) = 9 * u - 1 := by
    have hodd : ¬ Even (6 * u - 1) := by rintro ⟨r, hr⟩; omega
    simp only [shortcutStep, if_neg hodd]
    omega
  rw [show (2 : ℕ) = 1 + 1 from rfl, iterate_add_apply, iterate_one,
    step1, step2]
  omega

/-- Visitor meets the crest orbit, hence `MeetsSmaller`. -/
theorem meets {k h n : ℕ}
    (hq : 9 ∣ shortcutStep^[k + h + 3] n + 1)
    (hbound : 4 * (shortcutStep^[k + h + 3] n + 1) < 9 * (n + 1)) :
    ∃ z : ℕ, 0 < z ∧ z < n
      ∧ shortcutStep^[2] z = shortcutStep^[k + h + 3] n
      ∧ MeetsSmaller n := by
  obtain ⟨z, hz0, hzlt, hz⟩ := visitor hq hbound
  refine ⟨z, hz0, hzlt, hz, ?_⟩
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate (k + h + 3) n
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate 2 z
  exact ⟨z, i, j, hz0, hzlt, hi.trans (hz.symm.trans hj.symm)⟩

/-- CRT: the progression parameter `t` exists for every `k, h`. -/
theorem exists_t (k h : ℕ) :
    ∃ t : ℕ, 0 < t ∧ 3 ^ (k + 1) ∣ 2 ^ (k + 1) * t - 1
      ∧ 3 ^ (k + 2) * t ≡ 1 [MOD 2 ^ (h + 2)] := by
  have hcop1 : Nat.Coprime (2 ^ (k + 1)) (3 ^ (k + 1)) := by
    apply Nat.Coprime.pow
    decide
  have hcop2 : Nat.Coprime (3 ^ (k + 2)) (2 ^ (h + 2)) := by
    apply Nat.Coprime.pow
    decide
  have hcop : Nat.Coprime (3 ^ (k + 1)) (2 ^ (h + 2)) := by
    apply Nat.Coprime.pow
    decide
  -- Euler inverses.
  have htot1 : Nat.totient (3 ^ (k + 1)) = 2 * 3 ^ k := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < k + 1),
      show k + 1 - 1 = k by omega]
    have : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
    omega
  have htot2 : Nat.totient (2 ^ (h + 2)) = 2 ^ (h + 1) := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 2) (by omega : 0 < h + 2),
      show h + 2 - 1 = h + 1 by omega]
    have : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by
      rw [show h + 2 = (h + 1) + 1 by omega, pow_succ]; ring
    omega
  have hexp1 : k + 1 ≤ 2 * 3 ^ k := by
    have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    omega
  set r1 := 2 ^ (2 * 3 ^ k - (k + 1)) with hr1def
  have hr1 : 2 ^ (k + 1) * r1 ≡ 1 [MOD 3 ^ (k + 1)] := by
    have he := Nat.ModEq.pow_totient (show Nat.Coprime 2 (3 ^ (k + 1)) by apply Nat.Coprime.pow_right; decide)
    rw [htot1] at he
    have hmul : 2 ^ (k + 1) * r1 = 2 ^ (2 * 3 ^ k) := by
      rw [hr1def, ← pow_add]
      congr 1
      omega
    rw [hmul]
    exact he
  set r2 := 3 ^ ((k + 2) * 2 ^ (h + 1) - (k + 2)) with hr2def
  have hr2 : 3 ^ (k + 2) * r2 ≡ 1 [MOD 2 ^ (h + 2)] := by
    have he := Nat.ModEq.pow_totient (show Nat.Coprime 3 (2 ^ (h + 2)) by apply Nat.Coprime.pow_right; decide)
    rw [htot2] at he
    have hpow : (3 ^ (k + 2)) ^ (2 ^ (h + 1)) ≡ 1 [MOD 2 ^ (h + 2)] := by
      have hmul2 : (3 ^ (k + 2)) ^ (2 ^ (h + 1))
          = (3 ^ (2 ^ (h + 1))) ^ (k + 2) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [hmul2]
      simpa using Nat.ModEq.pow (k + 2) he
    have hmul : 3 ^ (k + 2) * r2 = (3 ^ (k + 2)) ^ (2 ^ (h + 1)) := by
      rw [hr2def, ← pow_add, ← pow_mul]
      congr 1
      have hle : k + 2 ≤ (k + 2) * 2 ^ (h + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (show (0:ℕ) < 2 by decide))
      omega
    rw [hmul]
    exact hpow
  -- CRT combine r1 (mod 3^(k+1)) and r2 (mod 2^(h+2)).
  obtain ⟨t0, ht1, ht2⟩ := Nat.chineseRemainder hcop r1 r2
  refine ⟨t0 + 3 ^ (k + 1) * 2 ^ (h + 2), by positivity, ?_, ?_⟩
  · have hmod : 2 ^ (k + 1) * (t0 + 3 ^ (k + 1) * 2 ^ (h + 2))
        ≡ 1 [MOD 3 ^ (k + 1)] := by
      have h1 : 2 ^ (k + 1) * t0 ≡ 2 ^ (k + 1) * r1 [MOD 3 ^ (k + 1)] :=
        Nat.ModEq.mul_left _ ht1
      have h2 : 2 ^ (k + 1) * (t0 + 3 ^ (k + 1) * 2 ^ (h + 2))
          ≡ 2 ^ (k + 1) * t0 [MOD 3 ^ (k + 1)] := by
        have heq : 2 ^ (k + 1) * (t0 + 3 ^ (k + 1) * 2 ^ (h + 2))
            = 2 ^ (k + 1) * t0 + 3 ^ (k + 1) * (2 ^ (k + 1) * 2 ^ (h + 2)) := by
          ring
        rw [heq]
        exact Nat.add_mul_mod_self_left _ _ _
      exact h2.trans (h1.trans hr1)
    exact (Nat.modEq_iff_dvd' (Nat.mul_pos (Nat.pow_pos (show (0:ℕ) < 2 by decide)) (by positivity))).mp hmod.symm
  · have h1 : 3 ^ (k + 2) * t0 ≡ 3 ^ (k + 2) * r2 [MOD 2 ^ (h + 2)] :=
      Nat.ModEq.mul_left _ ht2
    have h2 : 3 ^ (k + 2) * (t0 + 3 ^ (k + 1) * 2 ^ (h + 2))
        ≡ 3 ^ (k + 2) * t0 [MOD 2 ^ (h + 2)] := by
      have heq : 3 ^ (k + 2) * (t0 + 3 ^ (k + 1) * 2 ^ (h + 2))
          = 3 ^ (k + 2) * t0 + 2 ^ (h + 2) * (3 ^ (k + 2) * 3 ^ (k + 1)) := by
        ring
      rw [heq]
      exact Nat.add_mul_mod_self_left _ _ _
    exact h2.trans (h1.trans hr2)

#print axioms visitor
#print axioms meets
#print axioms exists_t

end CollatzConjecture.CrestTailVisitor
