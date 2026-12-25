import Mathlib
import Collatz.Community.Ledger.ResidueClassSpread

/-!
# Each valuation layer is one residue class

`2^k ∣ 3x+1` and `2^k ∣ 3y+1` imply `x ≡ y (mod 2^k)` (3 is a unit mod `2^k`). So the
layer `N_k = #{x ∈ A : 2^k ∣ 3x+1}` of a set `A ⊆ [m, P]` satisfies
`(N_k - 1) 2^k ≤ P - m`. In a cycle with `P < 24m` (n-981bf06d26) the layers with
`2^k > 23m` hold at most one state.
-/

namespace CollatzConjecture.ValuationLayerSpread

open Finset

theorem layer_mod {k x y : ℕ} (hx : 2 ^ k ∣ 3 * x + 1) (hy : 2 ^ k ∣ 3 * y + 1) :
    x % 2 ^ k = y % 2 ^ k := by
  have h1 : 3 * x + 1 ≡ 3 * y + 1 [MOD 2 ^ k] :=
    (Nat.modEq_zero_iff_dvd.2 hx).trans (Nat.modEq_zero_iff_dvd.2 hy).symm
  have h2 : 3 * x ≡ 3 * y [MOD 2 ^ k] := Nat.ModEq.add_right_cancel' 1 h1
  have hc : Nat.gcd (2 ^ k) 3 = 1 := Nat.Coprime.pow_left k (by norm_num)
  exact Nat.ModEq.cancel_left_of_coprime hc h2

theorem layer_spread {A : Finset ℕ} {m P k : ℕ} (hlo : ∀ x ∈ A, m ≤ x)
    (hhi : ∀ x ∈ A, x ≤ P) :
    ((A.filter (fun x => 2 ^ k ∣ 3 * x + 1)).card - 1) * 2 ^ k ≤ P - m := by
  set B := A.filter (fun x => 2 ^ k ∣ 3 * x + 1) with hB
  rcases B.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  obtain ⟨x0, hx0, hmin⟩ := B.exists_min_image id hne
  have hx0A : x0 ∈ A := (mem_filter.1 hx0).1
  have hsp := ResidueClassSpread.card_spread (A := B) (q := 2 ^ k) (x0 := x0) (P := P)
    (by positivity)
    (fun x hx => layer_mod (mem_filter.1 hx).2 (mem_filter.1 hx0).2) hx0
    (fun x hx => hmin x hx) (fun x hx => hhi x (mem_filter.1 hx).1)
  have := hlo x0 hx0A
  omega

end CollatzConjecture.ValuationLayerSpread
