import Collatz.Community.Ledger.WalletCalledSisterCore
namespace CollatzConjecture.WalletCalledSisterDense
open WalletWholeCalledExit (B O Y)
open WalletCalledSisterCore (D F L M Z)
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible every)
open Row314CommonRank (parent Paid)
open Row314SmallerTransfers (Meets)
local notation "T" =>shortcutStep
private def lower₁ : Arm := ⟨122772455,129140163,by decide +kernel⟩
private def lower₂ : Arm := ⟨9944568593,10460353203,by decide +kernel⟩
private def upper₁ : Arm := ⟨2416530168341,2541865828329,by decide +kernel⟩
private def upper₂ : Arm := ⟨268503351977,282429536481,by decide +kernel⟩
private theorem lower : Compatible lower₁ lower₂ := ⟨4,0,by decide +kernel⟩
private theorem upper : Compatible upper₁ upper₂ := ⟨0,2,by decide +kernel⟩

/-- Every arithmetic progression has a purely dyadic refinement with two
fixed synchronous normalized meetings. Each used physical helper is book729_13[8]. -/
theorem meetings (d s m : ℕ) (odd : Odd m) :
    ∃ k r j₁ j₂ : ℕ,r<2^k ∧ ∀ n,let v:=s+2^d*m*(r+2^k*n)
      T^[j₁] (L v)=T^[j₁] (M v) ∧ T^[j₂] (Y v)=T^[j₂] (Z v) :=by
  obtain ⟨a,b,br,low⟩:=every lower d s m odd
  obtain ⟨c,e,er,high⟩:=every upper (d+a) (s+2^d*m*b) m odd
  refine ⟨a+c,b+2^a*e,a+d,c+(d+a),?_,?_⟩
  · rw [pow_add]
    have bnd:=Nat.mul_le_mul_left (2^a) (show e+1≤2^c by omega)
    rw [Nat.mul_add,Nat.mul_one] at bnd;omega
  intro n
  dsimp only
  have low' :=low (e+2^c*n)
  have high':=high n
  dsimp only at low' high'
  change T^[a+d] (L (s+2^d*m*(b+2^a*(e+2^c*n))))=
    T^[a+d] (M (s+2^d*m*(b+2^a*(e+2^c*n)))) at low'
  change T^[c+(d+a)] (Y (s+2^d*m*b+2^(d+a)*m*(e+2^c*n)))=
    T^[c+(d+a)] (Z (s+2^d*m*b+2^(d+a)*m*(e+2^c*n))) at high'
  have eq₁ : b+2^a*e+2^(a+c)*n=b+2^a*(e+2^c*n) :=by rw [pow_add];ring
  rw [eq₁]
  refine ⟨low',?_⟩
  have eq₂ : s+2^d*m*(b+2^a*(e+2^c*n))=s+2^d*m*b+2^(d+a)*m*(e+2^c*n) :=by rw [pow_add];ring
  rwa [eq₂]

theorem priced {tariff : ℕ→ℕ} (d s m : ℕ) (odd : Odd m)
    (cheap : ∀ t,tariff (D (s+2^d*m*t))<tariff (O (s+2^d*m*t))) :
    ∃ k r : ℕ,r<2^k ∧ ∀ n h,let v:=s+2^d*m*(r+2^k*n)
      parent h=O v → Paid tariff h :=by
  obtain ⟨k,r,j₁,j₂,small,w⟩:=meetings d s m odd
  refine ⟨k,r,small,?_⟩
  intro n h
  dsimp only
  intro adr
  exact WalletCalledSisterCore.buy adr (cheap _) ⟨j₁,j₁,(w n).1⟩ ⟨j₂,j₂,(w n).2⟩

#print axioms meetings
#print axioms priced
end CollatzConjecture.WalletCalledSisterDense
