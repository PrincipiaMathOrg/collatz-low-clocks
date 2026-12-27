import Collatz.Community.Ledger.OriginalAffineClockWindow
namespace CollatzConjecture.OriginalAllGateWindows
def gate (t : ℕ):=1+9*t
def failures (p n lo : ℕ):=OriginalAffineClockWindow.bad gate p n lo 1 9 8 81

theorem count {p n lo : ℕ} (room : p^2*3^(20*n)≤4^(20*n)) (size : (2:ℕ)^(20*n) ≤ lo) :
    (failures p n lo).card≤10*p*2^(19*n) :=
  OriginalAffineClockWindow.count room (by intro v;unfold gate;omega) (by decide) (by decide)
    (by intro t;unfold gate;omega) (by intro t;unfold gate;omega)

theorem prices {p n lo v : ℕ} (inBlock : v<2^(20*n)) (hit : v∉failures p n lo) :
    p^2*shortcutStep^[20*n] (gate (lo+v))<gate (lo+v) ∧
    p^2*shortcutStep^[20*n] (9*gate (lo+v)-1)<gate (lo+v) :=by
  have e : 9*gate (lo+v)-1=8+81*(lo+v) :=by unfold gate;omega
  rw [e];exact OriginalAffineClockWindow.prices inBlock hit

theorem variable_bound {n lo : ℕ} (size : (2:ℕ)^(60*n) ≤ lo) :
    (failures (2^n) (3*n) lo).card≤10*2^(58*n) :=by
  have eq : 20*(3*n)=60*n :=by omega
  have val : (2^n)^2*3^(20*(3*n))≤4^(20*(3*n)) :=by
    rw [eq]
    have w:=Nat.pow_le_pow_left (by decide +kernel : (2:ℕ)^2*3^60≤4^60) n
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm 2 n,pow_mul] at w
    exact w
  have terms:=count (p:=2^n) (n:=3*n) (lo:=lo) val (by rwa [eq])
  have combine : 10*2^n*2^(19*(3*n))=10*2^(58*n) :=by
    rw [Nat.mul_assoc,←pow_add];congr 2;omega
  simpa only [combine] using terms
#print axioms variable_bound
#print axioms prices
end CollatzConjecture.OriginalAllGateWindows
