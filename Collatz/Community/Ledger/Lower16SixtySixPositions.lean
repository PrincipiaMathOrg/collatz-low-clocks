import Collatz.Community.Ledger.Lower16DutyCutoff
namespace CollatzConjecture.Lower16SixtySixPositions
open Lower16DutyEndpoints (X b lower upper)
open Lower16DutyContraction (period steps1 steps2)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 16000
set_option maxRecDepth 16000
def x (j w : ℕ):=2+3^44*(3^j*w)
def y (j w : ℕ):=1+3^41*(3^j*w)
theorem first125 {t v : ℕ} (hit : X t=66+2^75*v) :
    shortcutStep^[125] (b t)=2+3^44*v ∧ shortcutStep^[125] (9*b t-1)=1+3^41*v :=by
  constructor
  · rw [show 125=75+50 by decide,Function.iterate_add_apply,lower,hit,
      show 9*(66+2^75*v)-7=587+(9*2^75)*v by omega]
    exact lift (i:=75) (j:=0) (b:=587) (n:=2) (bs:=9*2^75) (ns:=3^44) (by decide +kernel) v
  · rw [show 125=75+50 by decide,Function.iterate_add_apply,upper,hit,
      show 2187*(66+2^75*v)-1777=142565+(2187*2^75)*v by omega]
    exact lift (i:=75) (j:=0) (b:=142565) (n:=1) (bs:=2187*2^75) (ns:=3^41) (by decide +kernel) v
theorem positions (t j w : ℕ) (hit : X t=66+2^75*(4^j*w)) :
    shortcutStep^[125+2*j] (b t)=x j w ∧ shortcutStep^[125+2*j] (9*b t-1)=y j w :=by
  obtain ⟨l,u⟩:=first125 hit
  rw [Nat.add_comm 125,Function.iterate_add_apply,Function.iterate_add_apply,l,u,
    show 3^44*(4^j*w)=4^j*(3^44*w) by ring,show 3^41*(4^j*w)=4^j*(3^41*w) by ring,
    period 2 steps2,period 1 steps1]
  dsimp [x,y];constructor <;> ring
theorem separated {t j w : ℕ} (hit : X t=66+2^75*(4^j*w)) (pos : 0<w) {i : ℕ} (early : i≤125+2*j) :
    shortcutStep^[i] (b t)≠shortcutStep^[i] (9*b t-1) :=by
  intro eq
  have late : shortcutStep^[125+2*j] (b t)=shortcutStep^[125+2*j] (9*b t-1) :=by
    have sum : 125+2*j=(125+2*j-i)+i :=by omega
    rw [sum,Function.iterate_add_apply (m:=125+2*j-i) (n:=i),Function.iterate_add_apply (m:=125+2*j-i) (n:=i),eq]
  have p:=positions t j w hit
  rw [p.1,p.2] at late
  have sm:=Nat.mul_le_mul_right (3^j*w) (by decide : (3:ℕ)^41≤3^44)
  dsimp [x,y] at late
  omega
#print axioms positions
#print axioms separated
end CollatzConjecture.Lower16SixtySixPositions
