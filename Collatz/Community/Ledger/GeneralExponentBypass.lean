import Collatz.Ledger.ShortcutAllGapArms
import Collatz.Ledger.ShortcutCriticalFork

/-! # Ordinary bypasses at odd Collatz edges of arbitrary exponent -/

namespace CollatzConjecture

open Function

private theorem even_two_pow_mul_of_pos {k z : ℕ} (hk : 0 < k) :
    Even (2 ^ k * z) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact ⟨2 ^ j * z, by rw [pow_succ]; ring⟩

private theorem two_pow_mod_three (k : ℕ) :
    (2 ^ k : ℕ) % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : k % 2 = 0
    · have h' : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [h, h']

private theorem mul_two_pow_mod_three_iff {p z e k : ℕ}
    (hpz : 3 * p + 1 = 2 ^ e * z) :
    (2 ^ k * z) % 3 = 1 ↔ k ≡ e [MOD 2] := by
  have he : (2 ^ e * z) % 3 = 1 := by rw [← hpz]; omega
  change _ ↔ k % 2 = e % 2
  rw [Nat.mul_mod, two_pow_mod_three] at he ⊢
  have hlt : z % 3 < 3 := Nat.mod_lt _ (by decide)
  have hres : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases hres with h | h | h <;> by_cases hk : k % 2 = 0 <;> by_cases he' : e % 2 = 0 <;>
    norm_num [h, hk, he'] at he <;> norm_num [h, hk, he'] <;> omega

/-- A positive exponent gives an exact odd parent iff it has the original exponent's parity. -/
theorem exists_odd_parent_iff_modEq {p z e k : ℕ} (hk : 0 < k)
    (hpz : 3 * p + 1 = 2 ^ e * z) :
    (∃ q : ℕ, Odd q ∧ 3 * q + 1 = 2 ^ k * z) ↔ k ≡ e [MOD 2] := by
  rw [← mul_two_pow_mod_three_iff hpz]
  constructor
  · rintro ⟨q, _, hq⟩
    omega
  · intro h
    have hEven := Nat.even_iff.mp (even_two_pow_mul_of_pos (z := z) hk)
    exact ⟨(2 ^ k * z - 1) / 3, Nat.odd_iff.mpr (by omega), by omega⟩

private theorem ordinary_hit_clock_eq {z n i j : ℕ}
    (hz : ∀ k > 0, collatzStep^[k] z ≠ z)
    (hi : collatzStep^[i] n = z) (hj : collatzStep^[j] n = z) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hz (j - i) (by omega)
      (by rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hij.le, hj]; exact hi.symm)
  · exact hz (i - j) (by omega)
      (by rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel hji.le, hi]; exact hj.symm)

private theorem not_odd_before_halving_end {i j z : ℕ} (hij : i < j) :
    ¬ Odd (collatzStep^[i] (2 ^ j * z)) := by
  have h : (2 : ℕ) ^ j * z = 2 ^ i * (2 ^ (j - i) * z) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hij.le]
  rw [h, iterate_collatzStep_two_pow_mul]
  exact Nat.not_odd_iff_even.mpr (even_two_pow_mul_of_pos (by omega))

private theorem not_odd_after_parent {p z e i : ℕ} (hp : Odd p)
    (hpz : 3 * p + 1 = 2 ^ e * z) (hi : 0 < i) (hie : i ≤ e) :
    ¬ Odd (collatzStep^[i] p) := by
  rw [show i = i - 1 + 1 by omega, iterate_add_apply, iterate_one, collatzStep,
    ite_eq_right (Nat.not_even_iff_odd.mpr hp), hpz]
  exact not_odd_before_halving_end (by omega)

/-- Two odd parents visited by the same orbit before a nonperiodic target have the same exponent. -/
theorem ordinary_odd_parent_hit_exponent_eq {p q z n e k : ℕ} (hp : Odd p) (hq : Odd q)
    (hpz : 3 * p + 1 = 2 ^ e * z) (hqz : 3 * q + 1 = 2 ^ k * z)
    (hz : ∀ t > 0, collatzStep^[t] z ≠ z)
    (hpn : reachesTarget p n) (hqn : reachesTarget q n) : e = k := by
  obtain ⟨i, hi⟩ := hpn
  obtain ⟨j, hj⟩ := hqn
  have hpHit : collatzStep^[e + 1 + i] n = z := by
    rw [iterate_add_apply, hi, iterate_collatzStep_of_odd_affine (Nat.not_even_iff_odd.mpr hp) hpz]
  have hqHit : collatzStep^[k + 1 + j] n = z := by
    rw [iterate_add_apply, hj, iterate_collatzStep_of_odd_affine (Nat.not_even_iff_odd.mpr hq) hqz]
  have ht := ordinary_hit_clock_eq hz hpHit hqHit
  rcases lt_trichotomy i j with h | h | h
  · have hqp : collatzStep^[j - i] p = q := by
      rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel h.le, hj]
    exact (not_odd_after_parent hp hpz (by omega) (by omega) (hqp.symm ▸ hq)).elim
  · omega
  · have hpq : collatzStep^[i - j] q = p := by
      rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel h.le, hi]
    exact (not_odd_after_parent hq hqz (by omega) (by omega) (hpq.symm ▸ hp)).elim

/-- An orbit reaches a nonperiodic odd target while missing its specified odd parent exactly
    when it starts on the halving ray or reaches another odd parent. -/
theorem ordinary_bypass_iff_alternate_odd_parent_or_entry {p z n e : ℕ}
    (hp : Odd p) (hzOdd : Odd z) (he : 1 ≤ e) (hpz : 3 * p + 1 = 2 ^ e * z)
    (hz : ∀ t > 0, collatzStep^[t] z ≠ z) :
    (reachesTarget z n ∧ ¬reachesTarget p n) ↔
      (∃ k, n = 2 ^ k * z) ∨
        ∃ k, k ≡ e [MOD 2] ∧ k ≠ e ∧ 1 ≤ k ∧
          reachesTarget ((2 ^ k * z - 1) / 3) n := by
  constructor
  · rintro ⟨hvis, hmiss⟩
    rcases shortcutReachesTarget_odd_parent_or_halving
        ((shortcutReachesTarget_iff_reachesTarget_of_odd hzOdd).2 hvis) with
      entry | ⟨q, j, hq, hqz, hreach⟩
    · exact .inl entry
    · have hr := (shortcutReachesTarget_iff_reachesTarget_of_odd hq).1 hreach
      have hne : j + 1 ≠ e := by
        intro h
        rw [h, ← hpz] at hqz
        have : q = p := by omega
        exact hmiss (this ▸ hr)
      have hval : q = (2 ^ (j + 1) * z - 1) / 3 := by omega
      exact .inr ⟨j + 1, (exists_odd_parent_iff_modEq (by omega) hpz).1 ⟨q, hq, hqz⟩,
        hne, by omega, hval ▸ hr⟩
  · rintro (⟨k, rfl⟩ | ⟨k, hk, hne, hkpos, hreach⟩)
    · have hhit := iterate_collatzStep_two_pow_mul z k
      refine ⟨⟨k, hhit⟩, ?_⟩
      rintro ⟨i, hi⟩
      have hpHit : collatzStep^[e + 1 + i] (2 ^ k * z) = z := by
        rw [iterate_add_apply, hi,
          iterate_collatzStep_of_odd_affine (Nat.not_even_iff_odd.mpr hp) hpz]
      have ht := ordinary_hit_clock_eq hz hpHit hhit
      exact not_odd_before_halving_end (by omega : i < k) (hi.symm ▸ hp)
    · obtain ⟨q, hq, hqz⟩ := (exists_odd_parent_iff_modEq hkpos hpz).2 hk
      have hval : q = (2 ^ k * z - 1) / 3 := by omega
      rw [← hval] at hreach
      refine ⟨?_, fun h =>
        hne (ordinary_odd_parent_hit_exponent_eq hp hq hpz hqz hz h hreach).symm⟩
      obtain ⟨i, hi⟩ := hreach
      exact ⟨k + 1 + i, by rw [iterate_add_apply, hi,
        iterate_collatzStep_of_odd_affine (Nat.not_even_iff_odd.mpr hq) hqz]⟩

/-- The exact factor relates the affine heights of the two parents. -/
theorem odd_parent_affine_height_factor {p q z e k : ℕ} (hle : k ≤ e)
    (hk : k ≡ e [MOD 2]) (hpz : 3 * p + 1 = 2 ^ e * z) (hqz : 3 * q + 1 = 2 ^ k * z) :
    3 * p + 1 = 4 ^ ((e - k) / 2) * (3 * q + 1) := by
  change k % 2 = e % 2 at hk
  calc
    3 * p + 1 = 2 ^ e * z := hpz
    _ = 2 ^ (2 * ((e - k) / 2) + k) * z :=
      congrArg (fun j : ℕ => (2 : ℕ) ^ j * z) (by omega)
    _ = 4 ^ ((e - k) / 2) * (3 * q + 1) := by
      norm_num only [hqz, pow_add, pow_mul, mul_assoc, Nat.reducePow]

/-- For a fixed target, the parents have the same strict order as their exponents. -/
theorem odd_parent_lt_iff_exponent_lt {p q z e k : ℕ}
    (hpz : 3 * p + 1 = 2 ^ e * z) (hqz : 3 * q + 1 = 2 ^ k * z) : q < p ↔ k < e := by
  have hz : 0 < z := by
    by_contra! h
    rw [show z = 0 by omega, mul_zero] at hpz
    omega
  constructor
  · intro hqp
    by_contra! h
    have hpow : (2 : ℕ) ^ e * z ≤ 2 ^ k * z := by gcongr
    omega
  · intro hlt
    have hpow : (2 : ℕ) ^ k * z < 2 ^ e * z := by
      gcongr
      decide
    omega

/-- A smaller odd parent exists exactly when the specified exponent is at least three. -/
theorem exists_smaller_odd_parent_iff {p z e : ℕ} (hpz : 3 * p + 1 = 2 ^ e * z) :
    (∃ q k : ℕ, Odd q ∧ 1 ≤ k ∧ 3 * q + 1 = 2 ^ k * z ∧ q < p) ↔ 3 ≤ e := by
  constructor
  · rintro ⟨q, k, hq, hk, hqz, hqp⟩
    have hpar := (exists_odd_parent_iff_modEq hk hpz).1 ⟨q, hq, hqz⟩
    have hlt := (odd_parent_lt_iff_exponent_lt hpz hqz).1 hqp
    change k % 2 = e % 2 at hpar
    omega
  · intro he
    have hk : e - 2 ≡ e [MOD 2] := by
      change (e - 2) % 2 = e % 2
      omega
    obtain ⟨q, hq, hqz⟩ := (exists_odd_parent_iff_modEq (by omega) hpz).2 hk
    exact ⟨q, e - 2, hq, by omega, hqz, (odd_parent_lt_iff_exponent_lt hpz hqz).2 (by omega)⟩

#print axioms exists_odd_parent_iff_modEq
#print axioms ordinary_odd_parent_hit_exponent_eq
#print axioms ordinary_bypass_iff_alternate_odd_parent_or_entry
#print axioms odd_parent_affine_height_factor
#print axioms odd_parent_lt_iff_exponent_lt
#print axioms exists_smaller_odd_parent_iff

end CollatzConjecture
