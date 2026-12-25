import Mathlib

/-!
# Sum of a function taking each value at most `q` times

If `u : ι → ℕ` takes each value at most `q` times on `s` (`|s|=l`), then
`l² ≤ 2 q Σ_s u + l q`, i.e. `Σ u ≥ l(l - q)/(2q)`. (Rossi n-5f80078fa9 §3: a nonconstant
polynomial on a progression takes each multiple of `d` at most `r - 1` times, so the sum is at
least about `d l²/(2(r-1))`.) Generalizes `DistinctSumLower` (`q = 1`).
-/

namespace CollatzConjecture.FiberSumLower

open Finset

theorem lt_count {ι : Type*} {s : Finset ι} {u : ι → ℕ} {q : ℕ}
    (hq : ∀ v, (s.filter (fun i => u i = v)).card ≤ q) (j : ι) :
    (s.filter (fun i => u i < u j)).card ≤ q * u j := by
  classical
  calc (s.filter (fun i => u i < u j)).card
      ≤ ((range (u j)).biUnion (fun v => s.filter (fun i => u i = v))).card := by
        apply card_le_card
        intro i hi
        rw [mem_filter] at hi
        rw [mem_biUnion]
        exact ⟨u i, mem_range.2 hi.2, mem_filter.2 ⟨hi.1, rfl⟩⟩
    _ ≤ ∑ v ∈ range (u j), (s.filter (fun i => u i = v)).card := card_biUnion_le
    _ ≤ ∑ _v ∈ range (u j), q := sum_le_sum (fun v _ => hq v)
    _ = q * u j := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

theorem fiber_sum {ι : Type*} (s : Finset ι) (u : ι → ℕ) (q : ℕ)
    (hq : ∀ v, (s.filter (fun i => u i = v)).card ≤ q) :
    s.card * s.card ≤ 2 * (q * ∑ i ∈ s, u i) + s.card * q := by
  classical
  set A := ∑ j ∈ s, ∑ i ∈ s, (if u i < u j then 1 else 0) with hA
  set B := ∑ j ∈ s, ∑ i ∈ s, (if u j < u i then 1 else 0) with hB
  set C := ∑ j ∈ s, ∑ i ∈ s, (if u i = u j then 1 else 0) with hC
  have htri : ∀ i j, (if u i < u j then 1 else 0) + (if u j < u i then 1 else 0)
      + (if u i = u j then 1 else 0) = (1 : ℕ) := by
    intro i j; split_ifs <;> omega
  have hrow : ∀ j ∈ s, (∑ i ∈ s, (if u i < u j then 1 else 0)) +
      (∑ i ∈ s, (if u j < u i then 1 else 0)) + (∑ i ∈ s, (if u i = u j then 1 else 0))
      = s.card := by
    intro j _
    rw [← sum_add_distrib, ← sum_add_distrib, sum_congr rfl (fun i _ => htri i j)]
    simp
  have htot : s.card * s.card = A + B + C := by
    rw [hA, hB, hC, ← sum_add_distrib, ← sum_add_distrib, sum_congr rfl hrow]
    simp
  have hBA : B = A := by rw [hB, hA, sum_comm]
  have hAle : A ≤ q * ∑ i ∈ s, u i := by
    rw [hA, mul_sum]
    apply sum_le_sum
    intro j _
    rw [← card_filter]
    exact lt_count hq j
  have hCle : C ≤ s.card * q := by
    rw [hC]
    calc ∑ j ∈ s, ∑ i ∈ s, (if u i = u j then 1 else 0) ≤ ∑ _j ∈ s, q := by
          apply sum_le_sum
          intro j _
          rw [← card_filter]
          exact hq (u j)
      _ = s.card * q := by rw [sum_const, smul_eq_mul]
  omega

end CollatzConjecture.FiberSumLower
