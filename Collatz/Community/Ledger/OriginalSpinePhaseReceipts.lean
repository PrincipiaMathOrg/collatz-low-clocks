import Collatz.Community.Ledger.OriginalWholeSpineExit
namespace CollatzConjecture.OriginalSpinePhaseReceipts
open OriginalWholeSpinePrice (gate)
open OriginalWholeSpineExit (passes)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 50000

private theorem phase_ok {H v r : ℕ} (eq : v%2^H=r)
    (checked : 0<r ∧ ThreeHeightSixGateCertificates.endpoint (OriginalWholeSpineExit.first r (2^H)) H=
      ThreeHeightSixGateCertificates.endpoint (OriginalWholeSpineExit.second r (2^H)) H) :
    passes H v=true :=by
  apply decide_eq_true
  rw [eq]
  exact checked
theorem cofactor {k s w : ℕ} (shape : 2+27*k=2^(s+8)*w) (phase : (3^(s+5)*w)%256=147) :
    shortcutStep^[8+(s+13)] (gate k)=shortcutStep^[8+(s+13)] (9*gate k-1) :=by
  apply OriginalWholeSpineExit.merged shape
  exact phase_ok (H:=8) phase (by decide_cbv)

def a (z : ℕ):=26623+36864*z
private theorem residue (z : ℕ) : 3^(a z-3)%16384=10417 :=by
  induction z with
  | zero=>decide +kernel
  | succ z ih=>
    have e : a (z+1)-3=(a z-3)+36864 :=by unfold a;omega
    rw [e,pow_add,Nat.mul_mod,ih,show (3:ℕ)^36864%16384=1 by decide +kernel]

theorem pure_test (z : ℕ) : passes 14 (3^(a z-3))=true :=
  phase_ok (H:=14) (residue z) (by decide_cbv)

theorem pure {k z : ℕ} (power : 2+27*k=2^(a z)) :
    shortcutStep^[14+(a z+5)] (gate k)= shortcutStep^[14+(a z+5)] (9*gate k-1) :=by
  let s:=a z-8
  have tall : 8≤a z :=by unfold a;omega
  have good : s+8=a z :=by dsimp [s];omega
  have base : 2+27*k=2^(s+8)*1 :=by rw [good,Nat.mul_one];exact power
  have pos : s+5=a z-3 :=by dsimp [s];omega
  have hit : passes 14 (3^(s+5)*1)=true :=by
    rw [Nat.mul_one,pos]
    exact pure_test z
  have exit:=OriginalWholeSpineExit.merged base hit
  rwa [show s+13=a z+5 by omega] at exit
#print axioms cofactor
#print axioms pure
end CollatzConjecture.OriginalSpinePhaseReceipts
