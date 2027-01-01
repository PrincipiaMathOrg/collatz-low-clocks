import Mathlib
import Collatz.Community.Ledger.CycleMinBound24a
import Collatz.Community.Ledger.CycleMinBound24b
import Collatz.Community.Ledger.CycleMinBound24c
import Collatz.Community.Ledger.CycleMinBound24d
import Collatz.Community.Ledger.CycleMinBound24e
import Collatz.Community.Ledger.CycleMinBound24f
import Collatz.Community.Ledger.CycleMinBound24g
import Collatz.Community.Ledger.CycleMinBound24h
import Collatz.Community.Ledger.CycleMinBound24i
import Collatz.Community.Ledger.CycleMinBound24j
import Collatz.Community.Ledger.CycleMinBound24k
import Collatz.Community.Ledger.CycleMinBound24l
import Collatz.Community.Ledger.CycleMinBound24m
import Collatz.Community.Ledger.CycleMinBound24n
import Collatz.Community.Ledger.CycleMinBound24o
import Collatz.Community.Ledger.CycleMinBound24p
import Collatz.Community.Ledger.CycleMinBound24q
import Collatz.Community.Ledger.CycleMinBound24r
import Collatz.Community.Ledger.CycleMinBound24s
import Collatz.Community.Ledger.CycleMinBound24t
import Collatz.Community.Ledger.CycleMinBound24u
import Collatz.Community.Ledger.CycleMinBound24v
import Collatz.Community.Ledger.CycleMinBound24w
import Collatz.Community.Ledger.CycleMinBound24x
import Collatz.Community.Ledger.CycleMinBound24y
import Collatz.Community.Ledger.CycleMinBound24z
import Collatz.Community.Ledger.CycleMinBound24za
import Collatz.Community.Ledger.CycleMinBound24zb
import Collatz.Community.Ledger.CycleMinBound24zc

/-!
# Every element of a nontrivial positive cycle is at least `2^24`

`min_ge24`: as `CycleMinBound22.min_ge22`, with the certificate `okMin24_all` on `surv 1024 24`.
-/

namespace CollatzConjecture.CycleMinBound24

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastSieve
  CollatzConjecture.FastSieveChunk CollatzConjecture.CycleMinSieve CollatzConjecture.CycleMinBound

theorem okMin24_all : (surv 1024 24).all okMin24 = true := by
  rw [show (24 : ℕ) = 12 + 12 from rfl, surv_eq, grow_all]
  exact all_of_mod _ _ gidx 29 (by norm_num) (by
    intro j hj
    interval_cases j
    exacts [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28])

theorem min_ge24 {p x : ℕ} (hp : 1 ≤ p) (hx : shortcutStep^[p] x = x) (hnt : 2 < x) :
    ∀ i, 2 ^ 24 ≤ shortcutStep^[i] x := by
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
  have hyN : 2 ^ 24 ≤ y := by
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
    have hm : y % 2 ^ 24 ∈ surv 1024 24 := mem_surv hy1024 hmin 24
    rw [Nat.mod_eq_of_lt hlt] at hm
    have hall := okMin24_all
    rw [List.all_eq_true] at hall
    have hk := hall y hm
    simp only [okMin24, Bool.or_eq_true, decide_eq_true_eq] at hk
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

end CollatzConjecture.CycleMinBound24
