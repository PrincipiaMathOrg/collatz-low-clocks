import Mathlib
import Collatz.Community.Ledger.CycleMinBound26_00
import Collatz.Community.Ledger.CycleMinBound26_01
import Collatz.Community.Ledger.CycleMinBound26_02
import Collatz.Community.Ledger.CycleMinBound26_03
import Collatz.Community.Ledger.CycleMinBound26_04
import Collatz.Community.Ledger.CycleMinBound26_05
import Collatz.Community.Ledger.CycleMinBound26_06
import Collatz.Community.Ledger.CycleMinBound26_07
import Collatz.Community.Ledger.CycleMinBound26_08
import Collatz.Community.Ledger.CycleMinBound26_09
import Collatz.Community.Ledger.CycleMinBound26_10
import Collatz.Community.Ledger.CycleMinBound26_11
import Collatz.Community.Ledger.CycleMinBound26_12
import Collatz.Community.Ledger.CycleMinBound26_13
import Collatz.Community.Ledger.CycleMinBound26_14
import Collatz.Community.Ledger.CycleMinBound26_15
import Collatz.Community.Ledger.CycleMinBound26_16
import Collatz.Community.Ledger.CycleMinBound26_17
import Collatz.Community.Ledger.CycleMinBound26_18
import Collatz.Community.Ledger.CycleMinBound26_19
import Collatz.Community.Ledger.CycleMinBound26_20
import Collatz.Community.Ledger.CycleMinBound26_21
import Collatz.Community.Ledger.CycleMinBound26_22
import Collatz.Community.Ledger.CycleMinBound26_23
import Collatz.Community.Ledger.CycleMinBound26_24
import Collatz.Community.Ledger.CycleMinBound26_25
import Collatz.Community.Ledger.CycleMinBound26_26
import Collatz.Community.Ledger.CycleMinBound26_27
import Collatz.Community.Ledger.CycleMinBound26_28
import Collatz.Community.Ledger.CycleMinBound26_29
import Collatz.Community.Ledger.CycleMinBound26_30
import Collatz.Community.Ledger.CycleMinBound26_31
import Collatz.Community.Ledger.CycleMinBound26_32
import Collatz.Community.Ledger.CycleMinBound26_33
import Collatz.Community.Ledger.CycleMinBound26_34
import Collatz.Community.Ledger.CycleMinBound26_35
import Collatz.Community.Ledger.CycleMinBound26_36
import Collatz.Community.Ledger.CycleMinBound26_37
import Collatz.Community.Ledger.CycleMinBound26_38
import Collatz.Community.Ledger.CycleMinBound26_39
import Collatz.Community.Ledger.CycleMinBound26_40
import Collatz.Community.Ledger.CycleMinBound26_41
import Collatz.Community.Ledger.CycleMinBound26_42
import Collatz.Community.Ledger.CycleMinBound26_43
import Collatz.Community.Ledger.CycleMinBound26_44
import Collatz.Community.Ledger.CycleMinBound26_45
import Collatz.Community.Ledger.CycleMinBound26_46
import Collatz.Community.Ledger.CycleMinBound26_47
import Collatz.Community.Ledger.CycleMinBound26_48
import Collatz.Community.Ledger.CycleMinBound26_49
import Collatz.Community.Ledger.CycleMinBound26_50
import Collatz.Community.Ledger.CycleMinBound26_51
import Collatz.Community.Ledger.CycleMinBound26_52
import Collatz.Community.Ledger.CycleMinBound26_53
import Collatz.Community.Ledger.CycleMinBound26_54
import Collatz.Community.Ledger.CycleMinBound26_55
import Collatz.Community.Ledger.CycleMinBound26_56
import Collatz.Community.Ledger.CycleMinBound26_57
import Collatz.Community.Ledger.CycleMinBound26_58
import Collatz.Community.Ledger.CycleMinBound26_59
import Collatz.Community.Ledger.CycleMinBound26_60
import Collatz.Community.Ledger.CycleMinBound26_61
import Collatz.Community.Ledger.CycleMinBound26_62
import Collatz.Community.Ledger.CycleMinBound26_63
import Collatz.Community.Ledger.CycleMinBound26_64
import Collatz.Community.Ledger.CycleMinBound26_65

/-!
# Every element of a nontrivial positive cycle is at least `2^26`

`min_ge26`: as `CycleMinBound24.min_ge24`, with the certificate `okMin26_all` on `surv 1024 26`.
-/

namespace CollatzConjecture.CycleMinBound26

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastSieve
  CollatzConjecture.FastSieveChunk CollatzConjecture.CycleMinSieve CollatzConjecture.CycleMinBound

theorem okMin26_all : (surv 1024 26).all okMin26 = true := by
  rw [show (26 : ℕ) = 14 + 12 from rfl, surv_eq, grow_all]
  exact all_of_mod _ _ gidx 66 (by norm_num) (by
    intro j hj
    interval_cases j
    exacts [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39, k40, k41, k42, k43, k44, k45, k46, k47, k48, k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59, k60, k61, k62, k63, k64, k65])

theorem min_ge26 {p x : ℕ} (hp : 1 ≤ p) (hx : shortcutStep^[p] x = x) (hnt : 2 < x) :
    ∀ i, 2 ^ 26 ≤ shortcutStep^[i] x := by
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
  have hyN : 2 ^ 26 ≤ y := by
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
    have hm : y % 2 ^ 26 ∈ surv 1024 26 := mem_surv hy1024 hmin 26
    rw [Nat.mod_eq_of_lt hlt] at hm
    have hall := okMin26_all
    rw [List.all_eq_true] at hall
    have hk := hall y hm
    simp only [okMin26, Bool.or_eq_true, decide_eq_true_eq] at hk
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

end CollatzConjecture.CycleMinBound26
