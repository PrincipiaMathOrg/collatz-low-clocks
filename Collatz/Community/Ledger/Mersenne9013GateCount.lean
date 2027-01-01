import Mathlib
import Collatz.Community.Ledger.Mersenne9013Transfer

/-!
# Exact parameter counts of one fixed gate class on the 9013 cylinder (n-c0bca94b4a)

A fixed lower-endpoint gate of n-c0bca94b4a at depth `j = k + 2` is a single congruence
`2^u X ≡ q mod 3^j` (`q = p + 3^k`; see `Mersenne9013Transfer.gate_necessary`).  On the exponent
family `X t = 2^(1238169 + 3188646 t + 1)` we count the parameters `t < 3^m` meeting it EXACTLY:

* `count_gate_shallow`: for `j ≤ 14` the count is `0` or `3^m` (all or nothing: no shallow gate
  separates parameters);
* `count_gate`: for `14 ≤ j ≤ 14 + m` the count is `0` or exactly `3^(14+m-j)`, i.e. relative
  frequency `0` or `3^(14-j)`, at every precision `m`.

This is the per-gate frequency used in the union bound of the note; the enumeration of which
gates occur (the word semantics, the root bounds and the frontier `F`) is not formalized here.
-/

namespace CollatzConjecture.Mersenne9013GateCount

open Mersenne9013Transfer Finset

theorem X_mod_shallow {j : ℕ} (hj : j ≤ 14) (t : ℕ) : X t % 3 ^ j = 3378688 % 3 ^ j := by
  rw [← Nat.mod_mod_of_dvd (X t) (pow_dvd_pow 3 hj), X_cyl]

/-- Shallow gates (`j ≤ 14`) are constant on the family: `0` or all `3^m` parameters. -/
theorem count_gate_shallow (m u q j : ℕ) (hj : j ≤ 14) :
    ((range (3 ^ m)).filter (fun t => (2 ^ u * X t) % 3 ^ j = q % 3 ^ j)).card = 0 ∨
    ((range (3 ^ m)).filter (fun t => (2 ^ u * X t) % 3 ^ j = q % 3 ^ j)).card = 3 ^ m := by
  have hconst : ∀ t, (2 ^ u * X t) % 3 ^ j = (2 ^ u * 3378688) % 3 ^ j := fun t =>
    Nat.ModEq.mul_left (2 ^ u) (X_mod_shallow hj t)
  by_cases h : (2 ^ u * 3378688) % 3 ^ j = q % 3 ^ j
  · right
    rw [filter_true_of_mem (fun t _ => (hconst t).trans h), card_range]
  · left
    rw [filter_false_of_mem (fun t _ => fun h' => h ((hconst t).symm.trans h')), card_empty]

/-- Deep gates (`14 ≤ j ≤ 14 + m`): exactly `0` or `3^(14+m-j)` parameters `t < 3^m`. -/
theorem count_gate (m u q j : ℕ) (hj1 : 14 ≤ j) (hj2 : j ≤ 14 + m) :
    ((range (3 ^ m)).filter (fun t => (2 ^ u * X t) % 3 ^ j = q % 3 ^ j)).card = 0 ∨
    ((range (3 ^ m)).filter (fun t => (2 ^ u * X t) % 3 ^ j = q % 3 ^ j)).card =
      3 ^ (14 + m - j) := by
  by_cases hE : ∃ t0 ∈ range (3 ^ m), (2 ^ u * X t0) % 3 ^ j = q % 3 ^ j
  · right
    obtain ⟨t0, -, h0⟩ := hE
    have hcop : Nat.gcd (3 ^ j) (2 ^ u) = 1 :=
      Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 3 2)
    have e : (range (3 ^ m)).filter (fun t => (2 ^ u * X t) % 3 ^ j = q % 3 ^ j) =
        (range (3 ^ m)).filter (fun t => X t % 3 ^ j = X t0 % 3 ^ j) := by
      apply filter_congr
      intro t _
      constructor
      · intro h
        have h' : 2 ^ u * X t ≡ 2 ^ u * X t0 [MOD 3 ^ j] := h.trans h0.symm
        exact Nat.ModEq.cancel_left_of_coprime hcop h'
      · intro h
        have h' : 2 ^ u * X t ≡ 2 ^ u * X t0 [MOD 3 ^ j] := Nat.ModEq.mul_left (2 ^ u) h
        exact h'.trans h0
    rw [e]
    exact count_class m j (X t0) hj1 hj2 (X_cyl t0)
  · left
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t ht h
    exact hE ⟨t, ht, h⟩

end CollatzConjecture.Mersenne9013GateCount
