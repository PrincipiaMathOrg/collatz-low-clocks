import Mathlib
import Collatz.Community.Ledger.CarryResidue

/-!
# No nontrivial cycle of small period (via the cycle equation)

`check p` runs over all residues `r < 2^p`: whenever `3^K < 2^p` (`K = oddCount p r`) and
`x := carry p r / (2^p - 3^K)` is an exact quotient with `x % 2^p = r`, it requires `x ≤ 2`.
`small_of_check`: if `check p` holds and `p ≥ 1`, every positive point with `T^p x = x` is `≤ 2`
(i.e. lies on the trivial cycle `1 → 2 → 1`). Proof: `CarryResidue.cycle_div`, plus `3^K ≠ 2^p`.
`no_cycle_le_10`: instances `p = 1, …, 10` by kernel evaluation.
-/

namespace CollatzConjecture.SmallPeriod


open CollatzConjecture.SignedPrefixGate CollatzConjecture.CycleEquation

def check (p : ℕ) : Bool :=
  (List.range (2 ^ p)).all fun r =>
    let K := oddCount p r
    let D := 2 ^ p - 3 ^ K
    if 3 ^ K < 2 ^ p ∧ carry p r % D = 0 ∧ (carry p r / D) % 2 ^ p = r then
      decide (carry p r / D ≤ 2) else true

theorem small_of_check {p x : ℕ} (hp : 1 ≤ p) (hc : check p = true) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 := by
  have h := CarryResidue.cycle_div hx
  set r := x % 2 ^ p with hr
  set K := oddCount p r with hK
  have hrl : r < 2 ^ p := Nat.mod_lt _ (by positivity)
  have hne : 3 ^ K ≠ 2 ^ p := by
    intro e
    have h1 : (3 ^ K) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have h2 : (2 ^ p) % 2 = 0 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [pow_succ, Nat.mul_mod_left]
    omega
  have hlt : 3 ^ K < 2 ^ p := by
    by_contra hge
    push_neg at hge
    have hgt : 2 ^ p < 3 ^ K := lt_of_le_of_ne hge (Ne.symm hne)
    have : ((2 : ℤ) ^ p - 3 ^ K) < 0 := by
      have : ((2 ^ p : ℕ) : ℤ) < ((3 ^ K : ℕ) : ℤ) := by exact_mod_cast hgt
      push_cast at this; linarith
    have hxz : (0 : ℤ) < x := by exact_mod_cast hx0
    have : (x : ℤ) * (2 ^ p - 3 ^ K) < 0 := mul_neg_of_pos_of_neg hxz this
    have : (0 : ℤ) ≤ (carry p r : ℤ) := by positivity
    linarith
  have hD : (2 : ℤ) ^ p - 3 ^ K = ((2 ^ p - 3 ^ K : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hlt.le]; ring
  rw [hD] at h
  have hN : x * (2 ^ p - 3 ^ K) = carry p r := by exact_mod_cast h
  have hDpos : 0 < 2 ^ p - 3 ^ K := by omega
  have hq : carry p r / (2 ^ p - 3 ^ K) = x := by
    rw [← hN, Nat.mul_div_cancel _ hDpos]
  have hm : carry p r % (2 ^ p - 3 ^ K) = 0 := by
    rw [← hN, Nat.mul_mod_left]
  unfold check at hc
  rw [List.all_eq_true] at hc
  have key := hc r (List.mem_range.mpr hrl)
  have : (if 3 ^ K < 2 ^ p ∧ carry p r % (2 ^ p - 3 ^ K) = 0 ∧
      (carry p r / (2 ^ p - 3 ^ K)) % 2 ^ p = r then
      decide (carry p r / (2 ^ p - 3 ^ K) ≤ 2) else true) = true := key
  rw [if_pos ⟨hlt, hm, by rw [hq]⟩, hq] at this
  simpa using this

theorem check_le_10 : ∀ p ∈ Finset.Icc 1 10, check p = true := by decide +kernel

theorem no_cycle_le_10 {p x : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 10) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 :=
  small_of_check hp1 (check_le_10 p (Finset.mem_Icc.mpr ⟨hp1, hp⟩)) hx0 hx

end CollatzConjecture.SmallPeriod
