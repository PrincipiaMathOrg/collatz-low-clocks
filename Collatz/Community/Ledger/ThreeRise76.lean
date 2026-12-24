import Collatz.Community.Ledger.ThreeRise76Low
import Collatz.Community.Ledger.ThreeRise76Lower
import Collatz.Community.Ledger.ThreeRise76Middle
import Collatz.Community.Ledger.ThreeRise76Upper
import Collatz.Community.Ledger.ThreeRise76High
import Collatz.Community.Ledger.ThreeRise76Top

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CollatzConjecture.ThreeRise76
attribute [local irreducible] checkSlices checkTree
theorem finite_certificate : checkTree arithmeticLeaf 4 0 []=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨rfl,?_⟩
  apply List.all_eq_true.mpr
  intro p hp
  have hp' : 1≤p ∧ p<76 := by simpa only [List.mem_range'_1] using hp
  rcases hp' with ⟨hpLo,hpHi⟩
  interval_cases p <;> first
    | exact band_1
    | exact band_2
    | exact band_3
    | exact band_4
    | exact band_5
    | exact band_6
    | exact band_7
    | exact band_8
    | exact band_9
    | exact band_10
    | exact band_11
    | exact band_12
    | exact band_13
    | exact band_14
    | exact band_15
    | exact band_16
    | exact band_17
    | exact band_18
    | exact band_19
    | exact band_20
    | exact band_21
    | exact band_22
    | exact band_23
    | exact band_24
    | exact band_25
    | exact band_26
    | exact band_27
    | exact band_28
    | exact band_29
    | exact band_30
    | exact band_31
    | exact band_32
    | exact band_33
    | exact band_34
    | exact band_35
    | exact band_36
    | exact band_37
    | exact band_38
    | exact band_39
    | exact band_40
    | exact band_41
    | exact band_42
    | exact band_43
    | exact band_44
    | exact band_45
    | exact band_46
    | exact band_47
    | exact band_48
    | exact band_49
    | exact band_50
    | exact band_51
    | exact band_52
    | exact band_53
    | exact band_54
    | exact band_55
    | exact band_56
    | exact band_57
    | exact band_58
    | exact band_59
    | exact band_60
    | exact band_61
    | exact band_62
    | exact band_63
    | exact band_64
    | exact band_65
    | exact band_66
    | exact band_67
    | exact band_68
    | exact band_69
    | exact band_70
    | exact band_71
    | exact band_72
    | exact band_73
    | exact band_74
    | exact band_75

#print axioms finite_certificate
end CollatzConjecture.ThreeRise76

set_option maxHeartbeats 4000000
namespace CollatzConjecture.ThreeRise76
open Finset HeavyCyclic HercherFloor HercherThreeRise ThreeRiseArithmetic ActualTrueTrough

/-- Every valid three-run integer path starting with x+1 at most 2^76
has a total of at most 87 rises. No convergence/table/Growth input remains. -/
theorem universal {a b c e f g x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z) (r3 : Run c g z u)
    (hx : x+1≤2^76) : a+b+c≤87 :=
  sound_of_certificate finite_certificate r1 r2 r3 hx

/-- The formerly assumed (3,76,87) table entry, on every actual cycle phase. -/
theorem of_height (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j : ℕ) (hh : height w s j≤76) :
    (∑ i∈range 3,rise w s (j+i))≤87 :=
  of_height_of_certificate finite_certificate w ha hd hi s j hh

/-- The previous 119-entry input is now supplied by the 118 remaining
entries, with the seventh actual row proved rather than assumed. -/
theorem remaining_of_pending (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (pending : PendingRows w) : Paper206DischargedRows.RemainingRows w :=
  remaining_of_pending_of_certificate finite_certificate w ha hd hi pending

/-- Direct substitution into the original canonical full-table interface. -/
theorem riseRows_of_pending (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (pending : PendingRows w) : Paper206Prefix.RiseRows w :=
  Paper206DischargedRows.riseRows_of_remaining w ha hd hi
    (remaining_of_pending w ha hd hi pending)

#print axioms universal
#print axioms of_height
#print axioms remaining_of_pending
#print axioms riseRows_of_pending
end CollatzConjecture.ThreeRise76
