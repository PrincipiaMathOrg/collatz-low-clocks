import Collatz.Ledger.MixedResiduesMore

/-! # Backward bounded-clock finiteness and the L = 7 joined-cylinder class

Data note n-98f41c14fb (sources tcejvan19 n-5befa7705d, n-51db5e82e0).

* `le_two_pow`: if `T^[j] n = 1` then `n ≤ 2^j`, since `n ≤ 2 * T n`.
* `B J` (starts reaching `1` within `J` shortcut steps) lies in `[0, 2^J]`, so
  it is finite (`finite`); no residue class lies inside it (`not_class_subset`).
* The L = 7 instance: `2^319 ≡ 38 (mod 729)`, the order of `2` mod `729` is
  `486`, `319` is the only solution in `[0, 486)`, and `729 ∣ 2^e - 38` exactly
  when `e ≡ 319 (mod 486)`.

An obstruction only: it proves no link toward either open step.
-/

namespace CollatzConjecture.BackwardBoundedClock

open Function

theorem le_two_mul_step (n : ℕ) : n ≤ 2 * shortcutStep n := by
  unfold shortcutStep
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h; omega
  · omega

theorem le_two_pow {j n : ℕ} (h : shortcutStep^[j] n = 1) : n ≤ 2 ^ j := by
  induction j generalizing n with
  | zero => simp at h; omega
  | succ j ih =>
    rw [iterate_succ_apply] at h
    have := ih h
    have := le_two_mul_step n
    rw [pow_succ]; omega

/-- Starts reaching `1` within `J` shortcut steps. -/
def B (J : ℕ) : Set ℕ := {n | ∃ j ≤ J, shortcutStep^[j] n = 1}

theorem le_of_mem {J n : ℕ} (h : n ∈ B J) : n ≤ 2 ^ J := by
  obtain ⟨j, hj, e⟩ := h
  exact (le_two_pow e).trans (Nat.pow_le_pow_right (by norm_num) hj)

theorem subset_Iic (J : ℕ) : B J ⊆ Set.Iic (2 ^ J) := fun _ h => le_of_mem h

theorem finite (J : ℕ) : (B J).Finite := (Set.finite_Iic _).subset (subset_Iic J)

/-- No residue class lies inside `B J`. -/
theorem not_class_subset (J : ℕ) {m r : ℕ} (hm : 0 < m) (hr : r < m) :
    ¬ {n | n % m = r} ⊆ B J := by
  intro h
  have hmem : r + m * (2 ^ J + 1) ∈ {n | n % m = r} := by
    show (r + m * (2 ^ J + 1)) % m = r
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have := le_of_mem (h hmem)
  have := Nat.le_mul_of_pos_left (2 ^ J + 1) hm
  omega

/-- No nonempty finite union of residue classes lies inside `B J`. -/
theorem not_union_subset (J : ℕ) (S : Finset (ℕ × ℕ)) (hS : S.Nonempty)
    (hval : ∀ p ∈ S, 0 < p.1 ∧ p.2 < p.1) :
    ¬ {n | ∃ p ∈ S, n % p.1 = p.2} ⊆ B J := by
  intro h
  obtain ⟨p, hp⟩ := hS
  exact not_class_subset J (hval p hp).1 (hval p hp).2
    fun n hn => h ⟨p, hp, hn⟩

theorem pow_319 : 2 ^ 319 % 729 = 38 := by decide +kernel

theorem pow_486 : 2 ^ 486 % 729 = 1 := by decide +kernel

theorem pow_ne_one : ∀ m < 486, 0 < m → 2 ^ m % 729 ≠ 1 := by decide +kernel

theorem orderOf_two : orderOf (2 : ZMod 729) = 486 := by
  have cast (m : ℕ) : (2 : ZMod 729) ^ m = 1 ↔ 2 ^ m % 729 = 1 := by
    rw [show (2 : ZMod 729) ^ m = ((2 ^ m : ℕ) : ZMod 729) by push_cast; rfl,
      show (1 : ZMod 729) = ((1 : ℕ) : ZMod 729) by simp,
      ZMod.natCast_eq_natCast_iff']
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨(cast 486).2 pow_486, fun m hm hm0 h => pow_ne_one m hm hm0 ((cast m).1 h)⟩

theorem solutions :
    (Finset.range 486).filter (fun e => 2 ^ e % 729 = 38) = {319} := by decide +kernel

theorem pow_mod_period (e : ℕ) : 2 ^ e % 729 = 2 ^ (e % 486) % 729 := by
  have h1 : (2 ^ 486) ^ (e / 486) % 729 = 1 := by
    rw [Nat.pow_mod (2 ^ 486) (e / 486) 729, pow_486, one_pow]; rfl
  conv_lhs => rw [← Nat.mod_add_div e 486, pow_add, pow_mul, Nat.mul_mod, h1]
  simp

theorem pow_mod_iff (e : ℕ) : 2 ^ e % 729 = 38 ↔ e % 486 = 319 := by
  rw [pow_mod_period]
  have hlt : e % 486 < 486 := Nat.mod_lt _ (by norm_num)
  have key := congrArg (fun s => e % 486 ∈ s) solutions
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hlt, true_and,
    eq_iff_iff] at key
  exact key

/-- `u = (2^e - 38) / 3^6` is an integer exactly on `e ≡ 319 (mod 486)`. -/
theorem dvd_iff (e : ℕ) : (729 : ℤ) ∣ 2 ^ e - 38 ↔ e % 486 = 319 := by
  rw [← pow_mod_iff, ← Int.modEq_iff_dvd, Int.ModEq,
    show (2 : ℤ) ^ e = ((2 ^ e : ℕ) : ℤ) by push_cast; rfl]
  omega

end CollatzConjecture.BackwardBoundedClock
