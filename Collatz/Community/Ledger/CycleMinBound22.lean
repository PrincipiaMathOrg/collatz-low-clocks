import Mathlib
import Collatz.Community.Ledger.CycleMinBound22a
import Collatz.Community.Ledger.CycleMinBound22b
import Collatz.Community.Ledger.CycleMinBound22c
import Collatz.Community.Ledger.CycleMinBound22d
import Collatz.Community.Ledger.CycleMinBound22e
import Collatz.Community.Ledger.CycleMinBound22f
import Collatz.Community.Ledger.CycleMinBound22g
import Collatz.Community.Ledger.CycleMinBound22h
import Collatz.Community.Ledger.CycleMinBound22i
import Collatz.Community.Ledger.CycleMinBound22j
import Collatz.Community.Ledger.CycleMinBound22k

/-!
# Every element of a nontrivial positive cycle is at least `2^22`

`min_ge22`: if `T^p x = x`, `p ≥ 1` and `x > 2`, then `2^22 ≤ T^i x` for all `i`. Same proof as
`CycleMinBound.min_ge`, with the certificate `okMin22_all` on `surv 1024 22` (chunks 22a–k and `k15`).
-/

namespace CollatzConjecture.CycleMinBound22

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastSieve
  CollatzConjecture.FastSieveChunk CollatzConjecture.CycleMinSieve CollatzConjecture.CycleMinBound

theorem k15 : ((surv 1024 10).filter fun r => r % 17 = 15).all
    (fun r => (grow 1024 10 [r] 12).all okMin22) = true := by decide +kernel

theorem okMin22_all : (surv 1024 22).all okMin22 = true := by
  rw [show (22 : ℕ) = 10 + 12 from rfl, surv_eq, grow_all]
  exact all_of_mod _ _ (fun r => r) 17 (by norm_num) (by
    intro j hj
    interval_cases j
    exacts [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16])

theorem min_ge22 {p x : ℕ} (hp : 1 ≤ p) (hx : shortcutStep^[p] x = x) (hnt : 2 < x) :
    ∀ i, 2 ^ 22 ≤ shortcutStep^[i] x := by
  obtain ⟨i0, -, hmin⟩ := exists_cycle_min hp hx
  have hyc : shortcutStep^[p] (shortcutStep^[i0] x) = shortcutStep^[i0] x := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hx]
  have e := back hx hp i0
  generalize shortcutStep^[i0] x = y at hmin hyc e
  have hy2 : 2 < y := by
    by_contra h
    push Not at h
    have := small_inv ((p - 1) * i0) y h
    omega
  have hyN : 2 ^ 22 ≤ y := by
    by_contra hlt
    push Not at hlt
    have hy1024 : 1024 ≤ y := by
      by_contra h
      push Not at h
      have hs := small_1024
      rw [List.all_eq_true] at hs
      obtain ⟨n, hn⟩ := hits_spec 120 y (hs y (List.mem_range.mpr h))
      have h1 := back hyc hp n
      have h2 := small_inv ((p - 1) * n) _ hn
      omega
    have hm : y % 2 ^ 22 ∈ surv 1024 22 := mem_surv hy1024 hmin 22
    rw [Nat.mod_eq_of_lt hlt] at hm
    have hall := okMin22_all
    rw [List.all_eq_true] at hall
    have hk := hall y hm
    simp only [okMin22, Bool.or_eq_true, decide_eq_true_eq] at hk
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

end CollatzConjecture.CycleMinBound22
