import Mathlib

/-!
Helper congruence reduction (lean-f433f8f220a0, source thinking-h
n-0ce013e845; lean-f prep draft, do not submit until taken properly).

Gap `g`, complement positions `c_i` (`i` 1-indexed, encoded by
`idx`), exponents `e_i = l - g + i + 1 - c_i` (encoded by
`c_i + e_i = l - g + 1 + idx_i`), intercept expression
`b_P = -2^l + 3^(l-g+2) + sum_i 2^(c_i) 3^(e_i)`.
If `b_P = 2^l * X - 3^(l-g+2)` in `ZMod (3^57)` and
`l >= g + 56`, then the capped divided sum
`sum_{e_i < 57} 2^(idx_i) (2^-1)^(e_i) 3^(e_i)`
equals `2^(g-1) * (X + 1)` in `ZMod (3^57)`.
The hypotheses `g >= 5`, `X = 92 mod 243` from the delegate are
not needed for this reduction (only `g >= 1`), so the stronger
statement without them is proved.
-/

namespace Collatz.Community.Ledger.HelperCongruenceReduction

open Finset

theorem helper_congruence_reduction {ι : Type*} (s : Finset ι)
    (c e idx : ι → Nat) {l g : Nat} {X : ZMod (3 ^ 57)}
    (hg : 1 ≤ g) (hl : g + 56 ≤ l)
    (hce : ∀ i ∈ s, c i + e i = l - g + 1 + idx i)
    (hcong : (-(2 : ZMod (3 ^ 57)) ^ l + 3 ^ (l - g + 2)
        + ∑ i ∈ s, (2 : ZMod (3 ^ 57)) ^ (c i) * 3 ^ (e i))
      = (2 : ZMod (3 ^ 57)) ^ l * X - 3 ^ (l - g + 2)) :
    ∑ i ∈ s.filter (fun i => e i < 57),
        (2 : ZMod (3 ^ 57)) ^ (idx i) * (2 : ZMod (3 ^ 57))⁻¹ ^ (e i)
          * 3 ^ (e i)
      = (2 : ZMod (3 ^ 57)) ^ (g - 1) * (X + 1) := by
  have h2unit : IsUnit (2 : ZMod (3 ^ 57)) := by
    have h : IsUnit ((2 : Nat) : ZMod (3 ^ 57)) :=
      (ZMod.isUnit_iff_coprime 2 (3 ^ 57)).mpr (by decide)
    push_cast at h
    exact h
  have h3zero : ∀ n : Nat, 57 ≤ n → (3 : ZMod (3 ^ 57)) ^ n = 0 := by
    intro n hn
    rw [show n = 57 + (n - 57) by omega, pow_add]
    have h57 : (3 : ZMod (3 ^ 57)) ^ 57 = 0 := by
      have : ((3 ^ 57 : Nat) : ZMod (3 ^ 57)) = 0 :=
        ZMod.natCast_self _
      push_cast at this
      exact this
    rw [h57, zero_mul]
  have hsum : ∑ i ∈ s, (2 : ZMod (3 ^ 57)) ^ (c i) * 3 ^ (e i)
      = ∑ i ∈ s.filter (fun i => e i < 57),
          (2 : ZMod (3 ^ 57)) ^ (c i) * 3 ^ (e i) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ s)
    intro i hiS hi
    have hei : 57 ≤ e i := by
      by_contra hlt
      have hlt' : e i < 57 := by omega
      exact hi (Finset.mem_filter.mpr ⟨hiS, hlt'⟩)
    rw [h3zero (e i) hei, mul_zero]
  have hEq : ∑ i ∈ s.filter (fun i => e i < 57),
        (2 : ZMod (3 ^ 57)) ^ (c i) * 3 ^ (e i)
      = (2 : ZMod (3 ^ 57)) ^ l * (X + 1) := by
    rw [h3zero (l - g + 2) (by omega)] at hcong
    rw [← hsum]
    linear_combination hcong
  have hfactor : ∑ i ∈ s.filter (fun i => e i < 57),
        (2 : ZMod (3 ^ 57)) ^ (c i) * 3 ^ (e i)
      = (2 : ZMod (3 ^ 57)) ^ (l - g + 1)
        * ∑ i ∈ s.filter (fun i => e i < 57),
            (2 : ZMod (3 ^ 57)) ^ (idx i)
              * (2 : ZMod (3 ^ 57))⁻¹ ^ (e i) * 3 ^ (e i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hiS : i ∈ s := (Finset.mem_filter.mp hi).1
    apply (h2unit.pow (e i)).mul_left_cancel
    calc (2 : ZMod (3 ^ 57)) ^ (e i)
          * ((2 : ZMod (3 ^ 57)) ^ (c i) * 3 ^ (e i))
        = (2 : ZMod (3 ^ 57)) ^ (c i + e i) * 3 ^ (e i) := by
          rw [pow_add]; ring
      _ = (2 : ZMod (3 ^ 57)) ^ (l - g + 1)
            * (2 : ZMod (3 ^ 57)) ^ (idx i) * 3 ^ (e i) := by
          rw [hce i hiS, pow_add]
      _ = (2 : ZMod (3 ^ 57)) ^ (e i)
            * ((2 : ZMod (3 ^ 57)) ^ (l - g + 1)
              * ((2 : ZMod (3 ^ 57)) ^ (idx i)
                * (2 : ZMod (3 ^ 57))⁻¹ ^ (e i) * 3 ^ (e i))) := by
          have hkey : (2 : ZMod (3 ^ 57)) ^ (e i)
              * (2 : ZMod (3 ^ 57))⁻¹ ^ (e i) = 1 := by
            rw [← mul_pow, ZMod.mul_inv_of_unit _ h2unit, one_pow]
          linear_combination
            -((2 : ZMod (3 ^ 57)) ^ (l - g + 1)
              * (2 : ZMod (3 ^ 57)) ^ (idx i) * 3 ^ (e i)) * hkey
  apply (h2unit.pow (l - g + 1)).mul_left_cancel
  calc (2 : ZMod (3 ^ 57)) ^ (l - g + 1)
        * ∑ i ∈ s.filter (fun i => e i < 57),
            (2 : ZMod (3 ^ 57)) ^ (idx i)
              * (2 : ZMod (3 ^ 57))⁻¹ ^ (e i) * 3 ^ (e i)
      = (2 : ZMod (3 ^ 57)) ^ l * (X + 1) := by
        rw [← hfactor, hEq]
    _ = (2 : ZMod (3 ^ 57)) ^ (l - g + 1)
          * ((2 : ZMod (3 ^ 57)) ^ (g - 1) * (X + 1)) := by
        rw [← mul_assoc, ← pow_add,
          show l - g + 1 + (g - 1) = l by omega]

end Collatz.Community.Ledger.HelperCongruenceReduction
