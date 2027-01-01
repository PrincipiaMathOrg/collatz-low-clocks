import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic
namespace CollatzConjecture.WalletLeastStaticArithmetic

set_option exponentiation.threshold 1200
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

private theorem pick {q L X D Z A:ℕ} (cop:Nat.Coprime q L) (small:D≤X)
    (eq:q*Z=L*X+5) (ref:q*A=L*D+5) : ∃ s,X=D+q*s :=by
  have div : q∣L*(X-D) :=by
    refine ⟨Z-A,?_⟩
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  obtain ⟨s,hs⟩:=cop.dvd_of_dvd_mul_left div
  exact ⟨s,by omega⟩

theorem first {U W:ℕ} (pos:0<W) (shell:3^130*U=5+2^240*W) :
    ∃ s : ℕ, 3^15*(174211419538+220150628352*s)+54653182968762362=2^221*W :=by
  have small:76126952179≤2^196*W :=(by decide +kernel : 76126952179≤2^196).trans (Nat.le_mul_of_pos_right _ pos)
  have eq:3^23*(3^107*U)=2^44*(2^196*W)+5 :=by norm_num at shell ⊢;linarith only [shell]
  obtain ⟨s,hs⟩:=pick (q:=3^23) (L:=2^44) (by decide +kernel) small eq
    (by decide +kernel : 3^23*14225560708847=2^44*76126952179+5)
  refine ⟨s,?_⟩
  norm_num at hs ⊢
  linarith only [hs]

theorem unit {U W:ℕ} (pos:0<W) (shell:3^130*U=5+2^240*W) :
    ∃ s : ℕ, 3^16*(456942477106+463856467968*s)+9745786751631027858331214=2^249*W :=by
  have small:567280595511335≤2^215*W :=(by decide +kernel : 567280595511335≤2^215).trans (Nat.le_mul_of_pos_right _ pos)
  have eq:3^19*(3^111*U)=2^25*(2^215*W)+5 :=by norm_num at shell ⊢;linarith only [shell]
  obtain ⟨s,hs⟩:=pick (q:=3^19) (L:=2^25) (by decide +kernel) small eq
    (by decide +kernel : 3^19*16377363190175=2^25*567280595511335+5)
  refine ⟨s,?_⟩
  norm_num at hs ⊢
  linarith only [hs]


#print axioms first
#print axioms unit
end CollatzConjecture.WalletLeastStaticArithmetic
