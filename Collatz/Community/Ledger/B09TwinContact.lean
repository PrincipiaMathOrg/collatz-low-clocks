import Collatz.Community.Ledger.B09RankReturn

/-! Two earlier addresses at depth three. -/
namespace CollatzConjecture.B09TwinContact
open AdjacentSmoothTransport B09BottomDescent B09TritEscape
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

set_option exponentiation.threshold 8192
omit inv in
private theorem ix {j q X : ℕ} (scale : 48341+59049*j=2^3*q) (eq : 2048*X=729*q+209) :
    ∃ n, X=1236136+1594323*n := by
  have f : 16384*X=729*48341+1672+1594323*(27*j) := by
    rw [show 16384*X=8*(2048*X) by ring,eq,show 8*(729*q+209)=729*(2^3*q)+1672 by ring,←scale];ring
  have r : X+1594323*(933*X)=1236136+1594323*(2006898+90790*27*j) := by
    rw [show X+1594323*(933*X)=90790*(16384*X) by ring,f];ring
  have m := congrArg (fun n : ℕ => n%1594323) r
  change (X+1594323*(933*X))%1594323=(1236136+1594323*(2006898+90790*27*j))%1594323 at m
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at m
  have d := Nat.mod_add_div X 1594323
  rw [m] at d
  exact ⟨X/1594323,d.symm⟩

private theorem rowL {n H : ℕ} (paid : Paid P H) (price : 74084500+95551488*n<H) :
    P (3472711+4478976*n) ↔ P (11125223+14348907*n) := by
  have p := paid (74084500+95551488*n) (by positivity)
    (by unfold Bottom; right;left;omega) price
  rw [show 9*(74084500+95551488*n)-1=666760499+2^17*6561*n by omega,
    show 74084500+95551488*n=74084500+2^6*1492992*n by ring,
    nf inv 6 74084500 1492992 3472711 4478976 n (by decide +kernel),
    nf inv 17 666760499 6561 11125223 14348907 n (by decide +kernel)] at p
  exact p

private theorem rowR {n H : ℕ} (paid : Paid P H) (price : 29267947+37748736*n<H) :
    P (7416815+9565938*n) ↔ P (39556345+51018336*n) := by
  have p := paid (29267947+37748736*n) (by positivity)
    (by unfold Bottom; left;omega) price
  rw [show 9*(29267947+37748736*n)-1=263411522+2^17*2592*n by omega,
    show 29267947+37748736*n=29267947+2^21*18*n by ring,
    nf inv 21 29267947 18 7416815 9565938 n (by decide +kernel),
    nf inv 17 263411522 2592 39556345 51018336 n (by decide +kernel)] at p
  exact p

theorem twin {j q X : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^3*q) (eq : 2048*X=729*q+209) :
    P (32*X-7) ↔ P q := by
  obtain ⟨n,h⟩ := ix scale eq
  have dq : q=3472711+4478976*n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<729 by decide)
    suffices e : 729*q+209=729*(3472711+4478976*n)+209 from Nat.add_right_cancel e
    rw [←eq,h];ring
  have price : 74084500+95551488*n<b9 j := by
    unfold b9
    rw [dq] at scale
    linarith only [scale,Nat.zero_le n]
  have l := rowL inv (n:=n) paid price
  have r := rowR inv (n:=n) paid (by clear * - price;omega)
  have turn := odd_label inv (x:=7416815+9565938*n) (y:=11125223+14348907*n)
    (by clear * - n;omega) (by ring)
  rw [show 32*X-7=39556345+51018336*n by clear * - h;omega,dq]
  exact r.symm.trans (turn.trans l.symm)
#print axioms twin
end CollatzConjecture.B09TwinContact
