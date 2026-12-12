import Collatz.Community.Ledger.OriginalRowZeroPrimitiveChains

/-! # Physical row-zero transfer for one primitive balance

The child's first twelve ordinary source steps depend only on its class
26 modulo 1024. Full-horizon survival then passes from parent to child.
-/
namespace CollatzConjecture.OriginalPrimitiveRowTransfer
open Function FullHorizonOccupancy
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (Primitive RowLive)
open OriginalSinglePairReduction (upper)
open TriplingMersenneSupport (S)
open private first_source from Collatz.Community.Ledger.OriginalRowZeroPrimitiveChains
local notation "T" => shortcutStep
set_option Elab.async false

private theorem form {x : ℕ} (res : x%1024=26) : rowSource x=103+2^12*(x/1024) := by
  have eq:=Nat.mod_add_div x 1024
  unfold rowSource
  omega

private theorem numerical {p c : ℕ} (bal : Primitive p c) (res : c%1024=26) :
    167+6561*(c/1024)=6*p-1 := by
  have eq:=Nat.mod_add_div c 1024
  change 2187*c+482=2048*p at bal
  omega

private theorem data : T^[12] 103=167 ∧ shortcutSlope 12 103=6561 ∧
    ∀ j : Fin 13, 2^j.val ≤ shortcutSlope j.val 103 := by decide +kernel

private theorem visit {p c : ℕ} (bal : Primitive p c) (pos : 0<p) (res : c%1024=26) :
    T^[12] (rowSource c)=T^[1] (rowSource p) := calc
  _ = T^[12] (103+2^12*(c/1024)) := congrArg (T^[12]) (form res)
  _ = T^[12] 103+shortcutSlope 12 103*(c/1024) := shortcutIterate_add_pow 12 103 (c/1024)
  _ = 167+6561*(c/1024) := congrArg₂ (·+·) data.1 (congrArg (·*(c/1024)) data.2.1)
  _ = 6*p-1 := numerical bal res
  _ = _ := (first_source pos).symm

private theorem initial {c : ℕ} (res : c%1024=26) (i : ℕ) (hi : i≤12) :
    rowSource c≤T^[i] (rowSource c) := by
  have whole : 103+2^12*(c/1024) ≡ 103 [MOD 2^12] :=
    Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl 103)
  have near : rowSource c ≡ 103 [MOD 2^12] := (congrArg (· % 2^12) (form res)).trans whole
  exact prefix_no_drop (near.of_dvd (pow_dvd_pow 2 hi)) (data.2.2 ⟨i,Nat.lt_succ_of_le hi⟩)

theorem transfer {p c : ℕ} (bal : Primitive p c) (sm : c<p) (lo : 154≤c)
    (pp : p%144=10) (cp : c%144=10) (res : c%1024=26) (old : RowLive p) :
    RowLive c ∧ S p ∧ S c ∧ T^[11] (upper c)=upper p := by
  have hit:=visit bal ((Nat.zero_le c).trans_lt sm) res
  have source_le : rowSource c≤rowSource p := Nat.sub_le_sub_right (Nat.mul_le_mul_left 4 sm.le) 1
  have time:=Nat.add_le_add (by decide : 1≤12) (Nat.size_le_size source_le)
  obtain ⟨young,parent,child,_⟩:=OriginalRowZeroInheritedCallback.row_zero lo sm pp cp old hit (initial res) time
  exact ⟨young,parent,child,OriginalRowZeroInheritedCallback.direct_upper (by decide : 1≤12) hit⟩

#print axioms transfer
end CollatzConjecture.OriginalPrimitiveRowTransfer
