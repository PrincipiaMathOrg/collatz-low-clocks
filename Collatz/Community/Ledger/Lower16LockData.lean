import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.HeavyLockRawGraphData
namespace CollatzConjecture.Lower16LockData
open HeavyLockRawGraphData (Book)
def table : Book:=(.branch 1234 (.branch 703 (.branch 702 (.leaf ⟨163,273,512,240562,2239488⟩) (.leaf ⟨702,28,128,52362802,214990848⟩)) (.branch 1156 (.leaf ⟨703,113,128,124026418,214990848⟩) (.leaf ⟨1156,420,512,11464498,26873856⟩))) (.branch 1895 (.branch 1731 (.leaf ⟨1234,660,1024,3529522,26873856⟩) (.leaf ⟨1731,1,2,15013810,17915904⟩)) (.branch 2778 (.leaf ⟨1895,8,128,1506610,53747712⟩) (.branch 4388 (.leaf ⟨2778,445,1024,2043442,26873856⟩) (.leaf ⟨4388,176,512,2180530,4478976⟩)))))
def target : ℕ × ℕ:=(18796690,37748736)
abbrev bad:=HeavyLockRawGraphData.bad table
theorem address (q : ℕ) : 2^16 ∣ 37+243*q ↔ (82+576*q)%target.2=target.1%target.2 :=by
  change 65536 ∣ 37+243*q ↔ (82+576*q)%37748736=18796690%37748736
  have inv : Nat.Coprime 65536 243 := by decide +kernel
  have ref : 37+243*32633 ≡ 0 [MOD 65536] := by decide +kernel
  constructor
  · intro div
    have eq := ((Nat.modEq_zero_iff_dvd.mpr div).trans ref.symm).add_left_cancel' 37
    have h : q ≡ 32633 [MOD 65536] :=eq.cancel_left_of_coprime inv
    have big:=h.mul_left' 576
    exact big.add_left 82
  · intro hit
    have big : 82+576*q ≡ 82+576*32633 [MOD 576*65536] :=hit
    have h := (big.add_left_cancel' 82).cancel_left_div_gcd (by decide : 0<576*65536)
    exact Nat.modEq_zero_iff_dvd.mp (((h.mul_left 243).add_left 37).trans ref)
#print axioms address
end CollatzConjecture.Lower16LockData
