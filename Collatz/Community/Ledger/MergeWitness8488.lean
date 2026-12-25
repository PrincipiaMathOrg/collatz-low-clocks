import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witnesses for `τ = 84` (length 650) and `τ = 88` (length 687)

Witnesses from n-358d48dcfe and n-60b6a08eb1, checked by `decide +kernel`, fed into `MergeExtension.J_ge_W`:

* `J84_ge`: `W_{H-650} ≤ J_H(84)` for `H ≥ 650` (`o = o' = 411`).
* `J88_ge`: `W_{H-687} ≤ J_H(88)` for `H ≥ 687` (`o = o' = 434`).
-/

namespace CollatzConjecture.MergeWitness8488

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 84` merging pair (length 650, `o = 411`). -/
def a84 : ℕ :=
  3430429091732952258079823509495683017441863108843978922482276969501623284638288974326562766944384013370960445575265678110603847435270589903639904360494647202699492802003739328552755976117343634587

/-- Common value `T^650(a84) = T^650(a84 + 84)`. -/
def X84 : ℕ :=
  9176708889766759270396858388320131556520520174874199059481200672354735996660277653350717795579574377919354578032274870993830887944667252731236990549487122647372353448404961540721617247645973634334

theorem merge84 :
    shortcutStep^[650] a84 = X84 ∧ shortcutStep^[650] (a84 + 84) = X84 ∧
      odd 650 a84 = 411 ∧ odd 650 (a84 + 84) = 411 := by
  decide +kernel

theorem a84_mem : a84 ∈ A 650 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a84_add_mem : a84 + 84 ∈ A 650 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J84_ge {H : ℕ} (hH : 650 ≤ H) : W (H - 650) ≤ J H 84 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge84
  exact J_ge_W hH a84_mem a84_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

/-- Seed of the `τ = 88` merging pair (length 687, `o = 434`). -/
def a88 : ℕ :=
  181336592527148995709783444654332614303687441716625762894257540661209848243927734223752030361526135104714707105749392479746885461236903588352167723804390839336423845678224268963237148782849463763453743821479

/-- Common value `T^687(a88) = T^687(a88 + 88)`. -/
def X88 : ℕ :=
  332279063579102839600219506251870464236787055359099372762846022430491789796327654940021277481396059019569840738148359202564129942128536054369965991144716290071459797809402867135358767705270753602253901843233

theorem merge88 :
    shortcutStep^[687] a88 = X88 ∧ shortcutStep^[687] (a88 + 88) = X88 ∧
      odd 687 a88 = 434 ∧ odd 687 (a88 + 88) = 434 := by
  decide +kernel

theorem a88_mem : a88 ∈ A 687 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a88_add_mem : a88 + 88 ∈ A 687 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J88_ge {H : ℕ} (hH : 687 ≤ H) : W (H - 687) ≤ J H 88 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge88
  exact J_ge_W hH a88_mem a88_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness8488
