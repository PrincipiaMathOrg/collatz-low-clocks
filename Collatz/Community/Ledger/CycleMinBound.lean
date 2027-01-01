import Mathlib
import Collatz.Community.Ledger.CycleMinBoundB
import Collatz.Community.Ledger.CycleMinBoundC

/-!
# Every element of a nontrivial positive cycle is at least `2^20`

`min_ge`: if `T^p x = x`, `p ≥ 1` and `x > 2`, then `2^20 ≤ T^i x` for all `i`.
Proof: take the cycle minimum `y` (`exists_cycle_min`). If `y < 1024`, `small_1024` sends it to
`≤ 2`, so the whole cycle is `{1, 2}`. Otherwise `y` lies in `surv 1024 20` (`mem_surv`), and if
`y < 2^20` the certificate `okMin` makes it drop below itself, contradicting minimality.
-/

namespace CollatzConjecture.CycleMinBound

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastSieve
  CollatzConjecture.FastSieveChunk CollatzConjecture.CycleMinSieve

theorem okMin_all : (surv 1024 20).all okMin = true :=
  all_of_mod okMin _ (fun r => r) 3 (by norm_num) (by
    intro j hj
    interval_cases j
    exacts [m0, m1, m2])

theorem min_ge {p x : ℕ} (hp : 1 ≤ p) (hx : shortcutStep^[p] x = x) (hnt : 2 < x) :
    ∀ i, 2 ^ 20 ≤ shortcutStep^[i] x := by
  obtain ⟨i0, -, hmin⟩ := exists_cycle_min hp hx
  have hyc : shortcutStep^[p] (shortcutStep^[i0] x) = shortcutStep^[i0] x := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hx]
  have e := back hx hp i0
  generalize shortcutStep^[i0] x = y at hmin hyc e
  have hy2 : 2 < y := by
    by_contra h
    push_neg at h
    have := small_inv ((p - 1) * i0) y h
    omega
  have hyN : 2 ^ 20 ≤ y := by
    by_contra hlt
    push_neg at hlt
    have hy1024 : 1024 ≤ y := by
      by_contra h
      push_neg at h
      have hs := small_1024
      rw [List.all_eq_true] at hs
      obtain ⟨n, hn⟩ := hits_spec 120 y (hs y (List.mem_range.mpr h))
      have h1 := back hyc hp n
      have h2 := small_inv ((p - 1) * n) _ hn
      omega
    have hm : y % 2 ^ 20 ∈ surv 1024 20 := mem_surv hy1024 hmin 20
    rw [Nat.mod_eq_of_lt hlt] at hm
    have hall := okMin_all
    rw [List.all_eq_true] at hall
    have hk := hall y hm
    simp only [okMin, Bool.or_eq_true, decide_eq_true_eq] at hk
    rcases hk with h | h
    · omega
    · obtain ⟨n, hn⟩ := dropBy_spec _ _ _ h
      have := hmin (n + 1)
      rw [Function.iterate_succ_apply] at this
      omega
  intro i
  have : shortcutStep^[i] x = shortcutStep^[i + (p - 1) * i0] y := by
    rw [Function.iterate_add_apply, ← e]
  rw [this]
  exact le_trans hyN (hmin _)

end CollatzConjecture.CycleMinBound
