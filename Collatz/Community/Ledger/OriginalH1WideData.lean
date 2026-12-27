import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.HeavyLockRawGraphData
namespace CollatzConjecture.OriginalH1WideData
open HeavyLockRawGraphData (Book)
def table : Book:=(.branch 1234 (.branch 703 (.branch 702 (.leaf ⟨163,785,1024,240562,2239488⟩) (.leaf ⟨702,28,256,52362802,214990848⟩)) (.branch 1156 (.leaf ⟨703,113,256,124026418,214990848⟩) (.leaf ⟨1156,932,1024,11464498,26873856⟩))) (.branch 1895 (.branch 1731 (.leaf ⟨1234,660,2048,3529522,26873856⟩) (.leaf ⟨1731,1,4,15013810,17915904⟩)) (.branch 2778 (.leaf ⟨1895,136,256,1506610,53747712⟩) (.branch 4388 (.leaf ⟨2778,445,2048,2043442,26873856⟩) (.leaf ⟨4388,688,1024,2180530,4478976⟩)))))
def target : ℕ × ℕ:=(56545426,75497472)
abbrev bad:=HeavyLockRawGraphData.bad table
theorem address (q : ℕ) : 2^17 ∣ 37+243*q ↔ (82+576*q)%target.2=target.1%target.2 :=by
  change 131072 ∣ 37+243*q ↔ (82+576*q)%75497472=56545426%75497472
  have inv : Nat.Coprime 131072 243 := by decide +kernel
  have ref : 37+243*98169 ≡ 0 [MOD 131072] := by decide +kernel
  constructor
  · intro div
    have eq := ((Nat.modEq_zero_iff_dvd.mpr div).trans ref.symm).add_left_cancel' 37
    have h : q ≡ 98169 [MOD 131072] :=eq.cancel_left_of_coprime inv
    have big:=h.mul_left' 576
    exact big.add_left 82
  · intro hit
    have big : 82+576*q ≡ 82+576*98169 [MOD 576*131072] :=hit
    have h := (big.add_left_cancel' 82).cancel_left_div_gcd (by decide : 0<576*131072)
    exact Nat.modEq_zero_iff_dvd.mp (((h.mul_left 243).add_left 37).trans ref)
#print axioms address
end CollatzConjecture.OriginalH1WideData
