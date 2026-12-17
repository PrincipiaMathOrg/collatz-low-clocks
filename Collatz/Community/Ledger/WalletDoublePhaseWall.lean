import Collatz.Community.Ledger.WalletClockPaddingCore
namespace CollatzConjecture.WalletDoublePhaseWall
open WalletClockPaddingCore (repeat2 phase cycle persist)
local notation "T" =>shortcutStep
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
def point (k : ℕ) :=4+57*2^(190+2*k)
def O (t : ℕ) :=23186861362+36691771392*t
def C (t : ℕ) :=1923211028885266+3043362286338048*t
def L (p : ℕ) :=1100+2*p
private theorem parity (D x v : ℕ) : T^[D] (x+2^(D+1)*v)%2=T^[D] x%2 :=by
  rw [pow_succ,Nat.mul_assoc,shortcutIterate_add_pow]
  rw [show shortcutSlope D x*(2*v)=2*(shortcutSlope D x*v) by ring,Nat.add_mul_mod_self_left]
private theorem clock {a u b v : ℕ} (h : T^[214] a=b) (unit : b=1 ∨ b=2)
    (s : shortcutSlope 214 a*u=v) (k : ℕ) :
    T^[214+2*k] (a+2^(214+2*k)*(u*57))=b+v*(57*3^k) :=by
  rw [Nat.add_comm 214 (2*k),Function.iterate_add_apply,pow_add,Nat.mul_comm (2^(2*k)) (2^214),
    Nat.mul_assoc,shortcutIterate_add_pow,h]
  rw [show shortcutSlope 214 a*(2^(2*k)*(u*57))=2^(2*k)*(v*57) by rw [←s];ring,repeat2 b unit];ring
private theorem compare {x a u b v e : ℕ} (anchor : T^[214] a=b) (unit : b=1 ∨ b=2)
    (s : shortcutSlope 214 a*u=v) (quote : T^[1100] (b+57*v)=e) (ue : e=1 ∨ e=2)
    {p k w : ℕ} (pe : 3^k=1+2^(L p+1)*w) (addr : x=a+2^(214+2*k)*(u*57)) :
    T^[L p+(214+2*k)] x%2=e%2 :=by
  rw [Function.iterate_add_apply,addr,clock anchor unit s,pe,
    show b+v*(57*(1+2^(L p+1)*w))=(b+57*v)+2^(L p+1)*(57*v*w) by ring,parity]
  rw [show L p=2*p+1100 by unfold L;omega,Function.iterate_add_apply,quote,cycle e ue]

private theorem cert0 {p k w : ℕ} (pe : 3^k=1+2^(L p+1)*w) :
    T^[L p+(214+2*k)] (O (point k))%2=2%2 :=by
  apply compare (a:=169953946930) (u:=2187) (b:=1) (v:=66555937033867822607895549241096482953017615834735226163) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) pe
  unfold O point;rw [pow_add,pow_add];ring_nf <;> omega
private theorem cert1 {p k w : ℕ} (pe : 3^k=1+2^(L p+1)*w) :
    T^[L p+(214+2*k)] (9*O (point k)-1)%2=1%2 :=by
  apply compare (a:=1529585522369) (u:=19683) (b:=2) (v:=2465034704958067503996131453373943813074726512397600969) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) pe
  unfold O point;rw [pow_add,pow_add];ring_nf <;> omega
private theorem cert2 {p k w : ℕ} (pe : 3^k=1+2^(L p+1)*w) :
    T^[L p+(214+2*k)] (C (point k))%2=1%2 :=by
  apply compare (a:=14096660174237458) (u:=181398528) (b:=2) (v:=31162907875025445976444921089566894624549628996236338176) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) pe
  unfold C point;rw [pow_add,pow_add];ring_nf <;> omega
private theorem cert3 {p k w : ℕ} (pe : 3^k=1+2^(L p+1)*w) :
    T^[L p+(214+2*k)] (9*C (point k)-1)%2=2%2 :=by
  apply compare (a:=126869941568137121) (u:=1632586752) (b:=1) (v:=280466170875229013788004289806102051620946660966127043584) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) pe
  unfold C point;rw [pow_add,pow_add];ring_nf <;> omega
theorem size (k : ℕ) : (9*C (point k)-1).log2 < 214+2*k+37 :=by
  have power : 0<(2:ℕ)^(2*k):=by positivity
  apply (Nat.log2_lt (by unfold C;omega)).mpr
  rw [show 214+2*k+37=251+2*k by omega,pow_add]
  unfold C point;rw [pow_add];omega

/-- Every fixed padding admits cofinal parameters whose owner and terminal both avoid
synchronized contact throughout the padded physical size horizon. -/
theorem cofinal (padding lower : ℕ) : ∃ k ≥ lower,∀ j ≤ max 768 (9*C (point k)-1).log2 + padding,
    T^[j] (O (point k))≠T^[j] (9*O (point k)-1) ∧
    T^[j] (C (point k))≠T^[j] (9*C (point k)-1) :=by
  obtain ⟨k,ge,w,pe⟩:=phase 0 0 (L padding) lower
  simp only [Nat.zero_add,pow_zero] at pe
  have h0:=cert0 pe;have h1:=cert1 pe;have h2:=cert2 pe;have h3:=cert3 pe
  have so : T^[L padding+(214+2*k)] (O (point k))≠T^[L padding+(214+2*k)] (9*O (point k)-1) :=by
    intro h;rw [h] at h0;omega
  have sc : T^[L padding+(214+2*k)] (C (point k))≠T^[L padding+(214+2*k)] (9*C (point k)-1) :=by
    intro h;rw [h] at h2;omega
  refine ⟨k,ge,?_⟩;intro j bound
  have z:=size k
  have cap : j ≤ L padding+(214+2*k):=by unfold L;omega
  exact ⟨persist so j cap,persist sc j cap⟩
#print axioms cofinal
end CollatzConjecture.WalletDoublePhaseWall
