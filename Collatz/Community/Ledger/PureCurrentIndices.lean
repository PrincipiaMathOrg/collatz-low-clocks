import Collatz.Community.Ledger.PureCurrentCylinder
import Collatz.Community.Ledger.HeightThreeDyadicCover
namespace CollatzConjecture.PureCurrentIndices
open MixedLateSquare HeightThreeDyadicCover

def centre (t : ℕ) := (source t-244)/576

theorem shape (t : ℕ) : source t=244+576*centre t := by
  have md (u : ℕ) : 2^(exponent u)%576=256 := by
    induction u with
    | zero => decide +kernel
    | succ u ih =>
      have e : exponent (u+1)=exponent u+66 := by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
      rw [e,pow_add,Nat.mul_mod,ih];decide +kernel
  have b : source t=2^(exponent t)-12 := by
    unfold source MixedBundleTrajectory.B exponent;rw [Nat.mul_one]
  have e:=Nat.mod_add_div (2^(exponent t)) 576
  rw [md t] at e
  have rep : source t=244+576*(2^(exponent t)/576) := by rw [b,←e];omega
  unfold centre;rw [rep];simp

/-- Each tested base lies below the floor of every large-period mask. -/
theorem outside {t : ℕ} (small : t<192) (n : ℕ) (large : 256≤n) : ¬accepts n (centre t) := by
  intro yes
  have low:=yes.1
  have a : exponent t<98*n := by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
  have size:=Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) a
  have b : source t≤2^(exponent t) := by unfold source MixedBundleTrajectory.B exponent;rw [Nat.mul_one];exact Nat.sub_le ..
  have shape':=shape t
  have md:=Nat.mod_le (centre t) (2^(100*n))
  omega

#print axioms shape
#print axioms outside
end CollatzConjecture.PureCurrentIndices
