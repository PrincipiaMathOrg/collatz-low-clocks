import Collatz.Community.Ledger.RegistryTransferNumerics
import Collatz.Community.Ledger.RegistrySplicePrice
import Collatz.Community.Ledger.RegistryRowZeroWordCount

namespace CollatzConjecture.RegistryHeightWordBridge
open RegistryPhysicalWords RegistryBallotWords RegistrySplicePrice RegistryTransferNumerics
open RegistryRowZeroWordCount RegistryEndpointCounts

theorem slope_eq_height (w : List Bool) : slope w=height w.length (w.count true) := rfl

theorem strict_pass (s : ℚ) (w : List Bool) : Strict s w ↔ Pass (strictGate s) w := by
  constructor
  · intro h i pos hi
    have bound := h i pos hi
    apply decide_eq_true
    simpa only [slope_eq_height,List.length_take,Nat.min_eq_left hi] using bound
  · intro h i pos hi
    have bound := of_decide_eq_true (h i pos hi)
    simpa only [slope_eq_height,List.length_take,Nat.min_eq_left hi] using bound

theorem weak_pass (s : ℚ) (w : List Bool) (base : 1 ≤ s) :
    Weak s w ↔ Pass (weakGate s) w := by
  constructor
  · intro h i _ hi
    apply decide_eq_true
    simpa only [slope_eq_height,List.length_take,Nat.min_eq_left hi] using h i hi
  · intro h i hi
    by_cases z : i=0
    · subst i;simpa using base
    · have bound := of_decide_eq_true (h i (by omega) hi)
      simpa only [slope_eq_height,List.length_take,Nat.min_eq_left hi] using bound

def fixed : List Bool := [true,true,true,false,true,true]

@[simp] theorem fixed_length : fixed.length=6 := rfl
@[simp] theorem fixed_ones : fixed.count true=5 := by decide
theorem fixed_slope : slope fixed=headStart := by rw [slope_eq_height,fixed_length,fixed_ones];rfl

theorem fixed_strict : Strict 1 fixed := by
  intro i pos hi
  rw [fixed_length] at hi
  interval_cases i <;> decide +kernel

theorem den_of_price {m : ℕ} {w : List Bool} (len : w.length=m) (head : w.take 6=fixed)
    (keep : Strict 1 w) (endp : 32 ≤ slope w) : Denominator m w := by
  refine ⟨len,head.trans six_bits.symm,?_,?_⟩
  · intro i hi
    by_cases iz : i=0
    · subst i;simp
    · have s := keep i (by omega) (by omega)
      rw [one_mul,slope_eq_height,height,List.length_take,Nat.min_eq_left (by omega)] at s
      have e := (lt_div_iff₀ (by positivity)).mp s
      simp only [one_mul] at e
      exact_mod_cast e.le
  · rw [slope_eq_height,height,len] at endp
    have e := (le_div_iff₀ (by positivity)).mp endp
    rw [pow_add]
    norm_num
    exact_mod_cast (by simpa only [mul_comm] using e : (2:ℚ)^m*32 ≤ 3^(w.count true))

end CollatzConjecture.RegistryHeightWordBridge
