import Collatz.Community.Ledger.OriginalWholeSpineExit
import Collatz.Community.Ledger.OriginalEveryH1Clock
namespace CollatzConjecture.OriginalH1PostExit
open OriginalEveryH1Clock (buyer lower higher)
open ThreeHeightSixGateCertificates (Form value endpoint)
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open OriginalWholeSpineExit (odd_run)
open Function
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem halves (j x : ℕ) : shortcutStep^[j] (2^j*x)=x :=by
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [pow_succ,show 2^j*2*x=2*(2^j*x) by ring,iterate_succ_apply]
    have step (n : ℕ) : shortcutStep (2*n)=n :=by simp [shortcutStep]
    rw [step,ih]
theorem exits {q s w : ℕ} (shape : 37+243*q=2^(s+6)*w) :
    let v:=3^(s+3)*w
    shortcutStep^[s+12] (value buyer q)=9*v-1 ∧
    shortcutStep^[s+12] (9*value buyer q-1)=v-1 :=by
  have wp : 0<w :=by
    by_contra! zero
    have e : w=0:=by omega
    simp [e] at shape
  have high : 37+243*q=64*(2^s*w) :=by rw [shape,pow_add];ring
  have pl : 0<2^s*w :=Nat.mul_pos (Nat.two_pow_pos _) wp
  have l : lower q=2^2*(2^(s+4)*(3*w)-1) :=by
    unfold lower;rw [pow_add];rw [show 2^s*2^4*(3*w)=48*(2^s*w) by ring];omega
  have r : higher q=2^6*(2^s*(27*w)-1) :=by
    unfold higher;rw [show 2^s*(27*w)=27*(2^s*w) by ring];omega
  obtain ⟨lo,hi⟩:=OriginalEveryH1Clock.six q
  constructor
  · rw [show s+12=((s+4)+2)+6 by omega,iterate_add_apply,lo,iterate_add_apply,l,halves,odd_run _ _ (by omega)]
    rw [pow_add,pow_add];congr 1;ring
  · rw [show s+12=(s+6)+6 by omega,iterate_add_apply,hi,iterate_add_apply,r,halves,odd_run _ _ (by omega)]
    rw [pow_add];congr 1;ring

def first (r M : ℕ) : Form:=⟨9*r-1,9*M⟩
def second (r M : ℕ) : Form:=⟨r-1,M⟩
def passes (H v : ℕ):=let M:=2^H;let r:=v%M;decide (0<r ∧ endpoint (first r M) H=endpoint (second r M) H)
theorem meets {H v : ℕ} (hit : passes H v=true) :
    shortcutStep^[H] (9*v-1)=shortcutStep^[H] (v-1) :=by
  let M:=2^H
  let r:=v%M
  let z:=v/M
  obtain ⟨pos,eq⟩ : 0<r ∧ endpoint (first r M) H=endpoint (second r M) H :=of_decide_eq_true hit
  have sum : r+M*z=v :=Nat.mod_add_div _ _
  have l : value (first r M) z=9*v-1 :=by
    change 9*r-1+(9*M)*z=9*v-1
    rw [←sum,Nat.mul_add,←Nat.mul_assoc];omega
  have u : value (second r M) z=v-1 :=by change r-1+M*z=v-1;omega
  have a:=endpoint_value (first r M) H z (show 2^H∣9*M from dvd_mul_left _ _)
  have b:=endpoint_value (second r M) H z (show 2^H∣M from dvd_refl _)
  rw [l,eq] at a;rw [u] at b
  exact a.trans b.symm


theorem merged {q s w H : ℕ} (shape : 37+243*q=2^(s+6)*w) (hit : passes H (3^(s+3)*w)=true) :
    shortcutStep^[H+(s+12)] (value buyer q)=shortcutStep^[H+(s+12)] (9*value buyer q-1) :=by
  obtain ⟨a,b⟩:=exits shape
  conv_lhs=>rw [iterate_add_apply,a]
  conv_rhs=>rw [iterate_add_apply,b]
  exact meets hit
#print axioms exits
#print axioms merged
end CollatzConjecture.OriginalH1PostExit
