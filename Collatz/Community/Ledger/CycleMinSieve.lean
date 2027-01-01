import Mathlib
import Collatz.Community.Ledger.CarryResidue

/-!
# Residue sieve for cycle minima

`descent_mod`: if `3^J < 2^ℓ` and the carry of the residue is `< (2^ℓ - 3^J) 2^ℓ` (both read off
`x mod 2^ℓ`), then every `x ≥ 2^ℓ` in that class drops: `T^ℓ x < x`. Since the carry is positive,
this is false for `3x - 1`.

A positive cycle has a minimal element (`exists_cycle_min`), and a minimal element survives every
such drop test (`survives_of_min`). Kernel computations: minima `≥ 16` are `7, 11, 15 mod 16`
(`min_mod16`), and minima `≥ 2^10` lie in at most `64` of the `1024` classes mod `2^10`
(`survivors_10`).
-/

namespace CollatzConjecture.CycleMinSieve

open CollatzConjecture.SignedPrefixGate CollatzConjecture.CycleEquation

theorem descent_mod {ℓ x : ℕ} (hx : 2 ^ ℓ ≤ x)
    (h3 : 3 ^ oddCount ℓ (x % 2 ^ ℓ) < 2 ^ ℓ)
    (hc : carry ℓ (x % 2 ^ ℓ) < (2 ^ ℓ - 3 ^ oddCount ℓ (x % 2 ^ ℓ)) * 2 ^ ℓ) :
    shortcutStep^[ℓ] x < x := by
  obtain ⟨hJ, hC⟩ := CarryResidue.shift_mod ℓ x
  rw [← hJ] at h3 hc
  rw [← hC] at hc
  have he := carry_eq ℓ x
  set A := 3 ^ oddCount ℓ x
  set P := 2 ^ ℓ
  have h1 : (P - A) * P ≤ (P - A) * x := Nat.mul_le_mul_left _ hx
  have h2 : (P - A) * x + A * x = P * x := by rw [← Nat.add_mul, Nat.sub_add_cancel h3.le]
  by_contra hn
  push_neg at hn
  have h4 : P * x ≤ P * shortcutStep^[ℓ] x := Nat.mul_le_mul_left _ hn
  omega

def drops (ℓ r : ℕ) : Bool :=
  decide (3 ^ oddCount ℓ r < 2 ^ ℓ ∧ carry ℓ r < (2 ^ ℓ - 3 ^ oddCount ℓ r) * 2 ^ ℓ)

def survives (L r : ℕ) : Bool :=
  (List.range L).all fun k => !drops (k + 1) (r % 2 ^ (k + 1))

theorem survives_of_min {L x : ℕ} (hmin : ∀ i, x ≤ shortcutStep^[i] x) (hx : 2 ^ L ≤ x) :
    survives L (x % 2 ^ L) = true := by
  unfold survives
  rw [List.all_eq_true]
  intro k hk
  have hkL : k + 1 ≤ L := List.mem_range.mp hk
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hkL)]
  cases hd : drops (k + 1) (x % 2 ^ (k + 1))
  · rfl
  · exfalso
    simp only [drops, decide_eq_true_eq] at hd
    have hle : 2 ^ (k + 1) ≤ x := le_trans (Nat.pow_le_pow_right (by norm_num) hkL) hx
    have := descent_mod hle hd.1 hd.2
    have := hmin (k + 1)
    omega

theorem iterate_mod {p x : ℕ} (hx : shortcutStep^[p] x = x) (n : ℕ) :
    shortcutStep^[n] x = shortcutStep^[n % p] x := by
  conv_lhs => rw [← Nat.mod_add_div n p]
  rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hx]

theorem exists_cycle_min {p x : ℕ} (hp : 1 ≤ p) (hx : shortcutStep^[p] x = x) :
    ∃ i < p, ∀ j, shortcutStep^[i] x ≤ shortcutStep^[j] (shortcutStep^[i] x) := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range p)
    (fun i => shortcutStep^[i] x) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨i, Finset.mem_range.mp hi, fun j => ?_⟩
  rw [← Function.iterate_add_apply, iterate_mod hx (j + i)]
  exact hmin _ (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))

theorem res16 : ∀ r < 16, survives 4 r = true → r = 7 ∨ r = 11 ∨ r = 15 := by decide +kernel

theorem min_mod16 {x : ℕ} (hmin : ∀ i, x ≤ shortcutStep^[i] x) (hx : 16 ≤ x) :
    x % 16 = 7 ∨ x % 16 = 11 ∨ x % 16 = 15 :=
  res16 _ (Nat.mod_lt _ (by norm_num)) (survives_of_min (L := 4) hmin ((by norm_num : (2:ℕ) ^ 4 = 16).trans_le hx))

theorem survivors_10 : ((List.range 1024).filter (survives 10)).length = 64 := by decide +kernel

theorem min_mem_10 {x : ℕ} (hmin : ∀ i, x ≤ shortcutStep^[i] x) (hx : 1024 ≤ x) :
    x % 1024 ∈ (List.range 1024).filter (survives 10) := by
  rw [List.mem_filter, List.mem_range]
  exact ⟨Nat.mod_lt _ (by norm_num), survives_of_min (L := 10) hmin ((by norm_num : (2:ℕ) ^ 10 = 1024).trans_le hx)⟩

end CollatzConjecture.CycleMinSieve
