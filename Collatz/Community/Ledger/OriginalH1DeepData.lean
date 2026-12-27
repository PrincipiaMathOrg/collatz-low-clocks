import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.HeavyLockRawGraphData
namespace CollatzConjecture.OriginalH1DeepData
open HeavyLockRawGraphData (Book)
def table : Book:=(.branch 1234 (.branch 703 (.branch 702 (.leaf ⟨163,7953,8192,240562,2239488⟩) (.leaf ⟨702,1820,2048,52362802,214990848⟩)) (.branch 1156 (.leaf ⟨703,1137,2048,124026418,214990848⟩) (.leaf ⟨1156,4004,8192,11464498,26873856⟩))) (.branch 1895 (.branch 1731 (.leaf ⟨1234,2708,16384,3529522,26873856⟩) (.leaf ⟨1731,21,32,15013810,17915904⟩)) (.branch 2778 (.leaf ⟨1895,1160,2048,1506610,53747712⟩) (.branch 4388 (.leaf ⟨2778,2493,16384,2043442,26873856⟩) (.leaf ⟨4388,5808,8192,2180530,4478976⟩)))))
def target : ℕ × ℕ:=(509530258,603979776)
abbrev bad:=HeavyLockRawGraphData.bad table
theorem address (q : ℕ) : 2^20 ∣ 37+243*q ↔ (82+576*q)%target.2=target.1%target.2 :=by
  change 1048576 ∣ 37+243*q ↔ (82+576*q)%603979776=509530258%603979776
  have inv : Nat.Coprime 1048576 243 := by decide +kernel
  have ref : 37+243*884601 ≡ 0 [MOD 1048576] := by decide +kernel
  constructor
  · intro div
    have eq := ((Nat.modEq_zero_iff_dvd.mpr div).trans ref.symm).add_left_cancel' 37
    have h : q ≡ 884601 [MOD 1048576] :=eq.cancel_left_of_coprime inv
    have big:=h.mul_left' 576
    exact big.add_left 82
  · intro hit
    have big : 82+576*q ≡ 82+576*884601 [MOD 576*1048576] :=hit
    have h := (big.add_left_cancel' 82).cancel_left_div_gcd (by decide : 0<576*1048576)
    exact Nat.modEq_zero_iff_dvd.mp (((h.mul_left 243).add_left 37).trans ref)
#print axioms address
end CollatzConjecture.OriginalH1DeepData
