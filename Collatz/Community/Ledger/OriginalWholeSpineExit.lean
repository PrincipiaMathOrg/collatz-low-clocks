import Collatz.Community.Ledger.OriginalWholeSpinePrice
import Collatz.Community.Ledger.OriginalSparseEvenCriterion
namespace CollatzConjecture.OriginalWholeSpineExit
open Function
open OriginalWholeSpinePrice (gate)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem odd_run (j z : ℕ) (pos : 0<z) : shortcutStep^[j] (2^j*z-1)=3^j*z-1 :=by
  induction j generalizing z with
  | zero=>simp
  | succ j ih=>
    have xp : 0<2^j*z :=Nat.mul_pos (Nat.two_pow_pos _) pos
    have e : 2^(j+1)*z=2*(2^j*z) :=by rw [pow_succ];ring
    have one : shortcutStep (2*(2^j*z)-1)=3*(2^j*z)-1 :=by
      unfold shortcutStep
      split <;> simp_all [Nat.even_iff] <;> omega
    rw [iterate_succ_apply,e,one,show 3*(2^j*z)=2^j*(3*z) by ring,ih (3*z) (by omega),pow_succ]
    congr 1;ring

theorem thirteen {k : ℕ} (depth : 256∣2+27*k) :
    shortcutStep^[13] (9*gate k-1)=243*((2+27*k)/256)-1 :=by
  let z:=k/256
  let f : Form:=⟨10+288*218,288*256⟩
  have addr : k=218+256*z :=by dsimp [z];omega
  have form : value f z=gate k :=by change 10+288*218+(288*256)*z=10+288*k;omega
  have out:=endpoint_value (upper f) 13 z (by decide +kernel)
  rw [upper_value _ _ (by decide +kernel),form] at out
  rw [out]
  rw [show endpoint (upper f) 13=⟨5588,6561⟩ by decide_cbv]
  change 5588+6561*z=243*((2+27*k)/256)-1
  omega

theorem exits {k s w : ℕ} (shape : 2+27*k=2^(s+8)*w) :
    let v:=3^(s+5)*w
    shortcutStep^[s+13] (gate k)=27*v-1 ∧ shortcutStep^[s+13] (9*gate k-1)=v-1 :=by
  have wp : 0<w :=by
    by_contra! zero
    have e : w=0 :=by omega
    simp [e] at shape
  have two : 2+27*k=256*(2^s*w) :=by rw [shape,pow_add];ring
  have lt : 1+27*k=2^(s+8)*w-1 :=by omega
  have low:=(OriginalSparseEvenCriterion.five k).1
  change shortcutStep^[5] (gate k)=1+27*k at low
  have hc:=thirteen (k:=k) (show 256∣2+27*k from ⟨_,two⟩)
  have up : 243*((2+27*k)/256)-1=2^s*(243*w)-1 :=by rw [two];simp;ring
  rw [up] at hc
  constructor
  · rw [show s+13=(s+8)+5 by omega,iterate_add_apply,low,lt,odd_run _ _ wp]
    rw [pow_add,pow_add];congr 1;ring
  · rw [iterate_add_apply,hc,odd_run _ _ (by omega),pow_add];congr 1;ring

def first (r M : ℕ) : Form:=⟨27*r-1,27*M⟩
def second (r M : ℕ) : Form:=⟨r-1,M⟩
def passes (H v : ℕ):=let M:=2^H;let r:=v%M;decide (0<r ∧ endpoint (first r M) H=endpoint (second r M) H)
theorem meets {H v : ℕ} (hit : passes H v=true) :
    shortcutStep^[H] (27*v-1)=shortcutStep^[H] (v-1) :=by
  let M:=2^H
  let r:=v%M
  let z:=v/M
  obtain ⟨pos,eq⟩ : 0<r ∧ endpoint (first r M) H=endpoint (second r M) H :=of_decide_eq_true hit
  have sum : r+M*z=v :=Nat.mod_add_div _ _
  have l : value (first r M) z=27*v-1 :=by
    change 27*r-1+(27*M)*z=27*v-1
    rw [←sum,Nat.mul_add,←Nat.mul_assoc];omega
  have u : value (second r M) z=v-1 :=by change r-1+M*z=v-1;omega
  have a:=endpoint_value (first r M) H z (show 2^H∣27*M from dvd_mul_left _ _)
  have b:=endpoint_value (second r M) H z (show 2^H∣M from dvd_refl _)
  rw [l,eq] at a;rw [u] at b
  exact a.trans b.symm

theorem merged {k s w H : ℕ} (shape : 2+27*k=2^(s+8)*w) (hit : passes H (3^(s+5)*w)=true) :
    shortcutStep^[H+(s+13)] (gate k)= shortcutStep^[H+(s+13)] (9*gate k-1) :=by
  obtain ⟨a,b⟩:=exits shape
  conv_lhs=>rw [iterate_add_apply,a]
  conv_rhs=>rw [iterate_add_apply,b]
  exact meets hit
#print axioms exits
#print axioms merged
end CollatzConjecture.OriginalWholeSpineExit
