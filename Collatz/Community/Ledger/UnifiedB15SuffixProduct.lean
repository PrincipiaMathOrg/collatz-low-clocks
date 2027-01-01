import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Unified B15 integer suffix product bound.

Source: lean-62cb54702d77, see n-60c7d210cc.  For distinct odd
naturals `x ≥ 3`, the fourth power of `∏ 3x/(3x-1)` is at most
`length + 1`.  This is the uniform suffix estimate behind the
replayable B15 red cut for the Unified Height-1 step; it is
independent of any Collatz conjecture and closes no callback.
-/

namespace UnifiedB15SuffixProduct

/-- The suffix factor at `x`. -/
def factor (x : ℕ) : ℚ := (3 * x : ℚ) / (3 * x - 1)

/-- Term bound: if `x ≥ 2k+1` with `k ≥ 1`, then
`factor x ^ 4 ≤ (k+1)/k`.  The factor decreases in `x`, and at
`x = 2k+1` the inequality cross-multiplies to
`k*(6k+3)^4 ≤ (k+1)*(6k+2)^4`, whose difference is
`432k^4 + 648k^3 + 408k^2 + 127k + 16 > 0`. -/
theorem factor_pow_four_le {k x : ℕ} (hk : 1 ≤ k) (hx : 2 * k + 1 ≤ x) :
    factor x ^ 4 ≤ ((k : ℚ) + 1) / k := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hxq : (2 * (k : ℚ) + 1) ≤ x := by exact_mod_cast hx
  have hden : (0 : ℚ) < 3 * x - 1 := by linarith [hxq, hkq]
  -- `factor x ≤ factor (2k+1)`, by cross-multiplication.
  have hmono : factor x ≤ (6 * (k : ℚ) + 3) / (6 * k + 2) := by
    rw [factor, div_le_div_iff₀ hden (by positivity)]
    nlinarith [hxq, hkq]
  have hnonneg : (0 : ℚ) ≤ factor x := by
    rw [factor]; apply div_nonneg <;> linarith [hxq, hkq]
  have hbase : ((6 * (k : ℚ) + 3) / (6 * k + 2)) ^ 4 ≤ ((k : ℚ) + 1) / k := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hkq]
    nlinarith [sq_nonneg ((k : ℚ) ^ 2), sq_nonneg (k : ℚ), hkq]
  exact le_trans (pow_le_pow_left₀ hnonneg hmono 4) hbase

/-- A finset of odd naturals `≥ 3` with maximum `m` has
`2 * card + 1 ≤ m`: the map `x ↦ (x-3)/2` injects it into
`range ((m-1)/2)`. -/
theorem two_card_add_one_le_max {S : Finset ℕ} {m : ℕ}
    (hmem : m ∈ S) (hmax : ∀ x ∈ S, x ≤ m)
    (hodd : ∀ x ∈ S, Odd x ∧ 3 ≤ x) :
    2 * S.card + 1 ≤ m := by
  have hcard : S.card ≤ (m - 1) / 2 := by
    have h := Finset.card_le_card_of_injOn (s := S)
      (t := Finset.range ((m - 1) / 2)) (f := fun x => (x - 3) / 2) ?_ ?_
    · simpa using h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_range]
      obtain ⟨hxo, hx3⟩ := hodd x hx
      have hxm := hmax x hx
      omega
    · intro x hx y hy hxy
      obtain ⟨hxo, hx3⟩ := hodd x hx
      obtain ⟨hyo, hy3⟩ := hodd y hy
      obtain ⟨a, rfl⟩ := hxo
      obtain ⟨b, rfl⟩ := hyo
      simp only at hxy
      omega
  obtain ⟨hmo, hm3⟩ := hodd m hmem
  obtain ⟨a, rfl⟩ := hmo
  omega

/-- Finset form: distinct odd naturals `≥ 3` satisfy
`(∏ x in S, factor x) ^ 4 ≤ card S + 1`.  Induction on the card,
removing the maximum element, which is at least `2 * card + 1`. -/
theorem prod_factor_pow_four_le (S : Finset ℕ)
    (hodd : ∀ x ∈ S, Odd x ∧ 3 ≤ x) :
    (∏ x ∈ S, factor x) ^ 4 ≤ (S.card : ℚ) + 1 := by
  induction hn : S.card generalizing S with
  | zero =>
      rw [Finset.card_eq_zero.mp hn]
      simp
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by rw [hn]; omega)
    set m := S.max' hne with hm
    have hmem : m ∈ S := S.max'_mem hne
    have hmax : ∀ x ∈ S, x ≤ m := fun x hx => S.le_max' x hx
    have hcard_erase : (S.erase m).card = n := by
      rw [Finset.card_erase_of_mem hmem, hn]
      omega
    have ih' := ih (S.erase m)
      (fun x hx => hodd x (Finset.mem_of_mem_erase hx)) hcard_erase
    have hm_bound : 2 * (n + 1) + 1 ≤ m := by
      have h := two_card_add_one_le_max hmem hmax hodd
      rw [hn] at h
      omega
    have hterm := factor_pow_four_le (k := n + 1) (by omega) hm_bound
    have hprod : (∏ x ∈ S, factor x) = factor m * ∏ x ∈ S.erase m, factor x :=
      (Finset.mul_prod_erase S factor hmem).symm
    have hprod_nonneg : (0 : ℚ) ≤ (∏ x ∈ S.erase m, factor x) ^ 4 := by positivity
    have hterm_nonneg : (0 : ℚ) ≤ factor m ^ 4 := by positivity
    rw [hprod, mul_pow]
    calc factor m ^ 4 * (∏ x ∈ S.erase m, factor x) ^ 4
        ≤ (((n + 1 : ℕ) : ℚ) + 1) / ((n + 1 : ℕ) : ℚ) * ((n : ℚ) + 1) := by
          apply mul_le_mul hterm ih' hprod_nonneg
          apply div_nonneg <;> positivity
      _ = (n : ℚ) + 2 := by
          field_simp
          push_cast
          ring
      _ = ((n + 1 : ℕ) : ℚ) + 1 := by push_cast; ring

/-- List form, as delegated: for a list of pairwise distinct odd
naturals `x ≥ 3`, the fourth power of the product of the rationals
`3x/(3x-1)` is at most `length + 1`. -/
theorem list_prod_factor_pow_four_le (l : List ℕ) (hnodup : l.Nodup)
    (hodd : ∀ x ∈ l, Odd x ∧ 3 ≤ x) :
    ((l.map factor).prod) ^ 4 ≤ (l.length : ℚ) + 1 := by
  have h := prod_factor_pow_four_le l.toFinset (fun x hx => by
    rw [List.mem_toFinset] at hx
    exact hodd x hx)
  rw [List.toFinset_card_of_nodup hnodup] at h
  rwa [List.prod_toFinset factor hnodup] at h

end UnifiedB15SuffixProduct
