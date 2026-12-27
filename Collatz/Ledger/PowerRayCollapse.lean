import Collatz.Ledger.PowerRayLift

/-!
# A common period of four forces a common period of one

The odd indices have two cycles modulo 16 under multiplication by
three. Three comparisons in each cycle suffice. A separate comparison
with the center 2 handles the other parity of the dyadic exponent.
-/
namespace CollatzConjecture.PowerRayCollapse
open PowerRayLift (F stretch meet promote reach)
open PowerPairTransfer (Inv)
open PowerRayUniversal (Period two)
open PowerSixShort (turn)
open ThreeHeightSixGateCertificates (Form endpoint value)
set_option maxRecDepth 72000
set_option maxHeartbeats 11500000

variable {P : ℕ → Prop} {x r j k s d n p b : ℕ}

theorem gate (inv : Inv P) (p : 2^j∣1024)
    (e : endpoint ⟨1+r,1024⟩ j=endpoint ⟨1+b*r,b*1024⟩ j)
    (n : ℕ) : F P (r+1024*n) ↔ F P (b*(r+1024*n)) := by
  have z := meet inv ⟨1+r,1024⟩ ⟨1+b*r,b*1024⟩ j n p (dvd_mul_of_dvd_right p b) e
  unfold F
  unfold value at z
  dsimp only at z
  simp only [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
  exact z

theorem edge (inv : Inv P) (h : Period P s) (f : 3^s ∣ x)
    (o : x%2=1) (a : x%16≠7) (z : x%16≠11) : F P x ↔ F P (3*x) := by
  have m : x%16=1 ∨ x%16=3 ∨ x%16=9 ∨ x%16=5 ∨ x%16=13 ∨ x%16=15 := by omega
  rcases m with m|m|m|m|m|m
  · exact promote (r:=49) h f m (by decide) (by decide)
      (gate (j:=7) inv (by decide) (by decide +kernel))
  · exact promote (r:=99) h f m (by decide) (by decide)
      (gate (j:=8) inv (by decide) (by decide +kernel))
  · exact promote (r:=473) h f m (by decide) (by decide)
      (gate (j:=10) inv (by decide) (by decide +kernel))
  · exact promote (r:=5) h f m (by decide) (by decide)
      (gate (j:=5) inv (by decide) (by decide +kernel))
  · exact promote (r:=45) h f m (by decide) (by decide)
      (gate (j:=6) inv (by decide) (by decide +kernel))
  have q := promote (r:=237) (b:=27) h (dvd_mul_of_dvd_right f 3)
    (show 3*x%16=237%16 by omega) (by decide) (by decide)
    (gate (j:=9) inv (by decide) (by decide +kernel))
  rw [show 27*(3*x)=81^1*x by ring] at q
  exact (stretch h f 1).trans q.symm

theorem threeOdd (inv : Inv P) (h : Period P s) (f : 3^s ∣ x) (o : x%2=1) :
    F P x ↔ F P (3*x) := by
  by_cases b : x%16=7 ∨ x%16=11
  · have j:=edge inv h (dvd_mul_of_dvd_right f 3) (by omega) (by omega) (by omega)
    have k:=edge inv h (dvd_mul_of_dvd_right f 9) (by omega) (by omega) (by omega)
    have l:=edge inv h (dvd_mul_of_dvd_right f 27) (by omega) (by omega) (by omega)
    rw [show 3*(3*x)=9*x by ring] at j
    rw [show 3*(9*x)=27*x by ring] at k
    rw [show 3*(27*x)=81^1*x by ring] at l
    exact (stretch h f 1).trans (j.trans (k.trans l)).symm
  exact edge inv h f o (by omega) (by omega)

theorem second (inv : Inv P) (p : 2^j∣1024)
    (e : endpoint ⟨2+r,1024⟩ j=endpoint ⟨1+r,1024⟩ j)
    (n : ℕ) : P (2+(r+1024*n)) ↔ F P (r+1024*n) := by
  have z := meet inv ⟨2+r,1024⟩ ⟨1+r,1024⟩ j n p p e
  unfold F
  simp only [←Nat.add_assoc]
  exact z

theorem a2 (inv : Inv P) (u : ℕ) : F P (2*u) ↔ P (2+3*u) :=
  turn inv (x:=1+2*u) (y:=2+3*u) (by omega) (by omega)

theorem useSecond (inv : Inv P) (h : Period P s) (f : 3^s ∣ x)
    (li : 3*x%16=r%16) (o : r%2=1) (small : r < 1024)
    (z : ∀ n : ℕ, P (2+(r+1024*n)) ↔ F P (r+1024*n)) :
    F P (2*x) ↔ F P (3*x) := by
  obtain ⟨d,a⟩:=reach li o
  have p : 81^d*(3*x)=r+1024*((81^d*(3*x))/1024) := by omega
  have l:=stretch h (dvd_mul_of_dvd_right f 2) d
  have m:=stretch h (dvd_mul_of_dvd_right f 3) d
  rw [show 81^d*(2*x)=2*(81^d*x) by ring,a2 inv (81^d*x),
      show 3*(81^d*x)=81^d*(3*x) by ring] at l
  refine l.trans (Iff.trans ?_ m.symm)
  rw [p]
  exact z _

theorem twiceOdd (inv : Inv P) (h : Period P s) (f : 3^s ∣ x) (o : x%2=1) :
    F P (2*x) ↔ F P x := by
  refine Iff.trans ?_ (threeOdd inv h f o).symm
  have e : 3*x%16=1 ∨ 3*x%16=3 ∨ 3*x%16=5 ∨ 3*x%16=7 ∨
      3*x%16=9 ∨ 3*x%16=11 ∨ 3*x%16=13 ∨ 3*x%16=15 := by omega
  rcases e with e|e|e|e|e|e|e|e
  · exact useSecond (r:=1) inv h f e (by decide) (by decide)
      (second (j:=4) inv (by decide) (by decide +kernel))
  · exact useSecond (r:=3) inv h f e (by decide) (by decide)
      (second (j:=3) inv (by decide) (by decide +kernel))
  · exact useSecond (r:=21) inv h f e (by decide) (by decide)
      (second (j:=5) inv (by decide) (by decide +kernel))
  · exact useSecond (r:=471) inv h f e (by decide) (by decide)
      (second (j:=10) inv (by decide) (by decide +kernel))
  · exact useSecond (r:=585) inv h f e (by decide) (by decide)
      (second (j:=10) inv (by decide) (by decide +kernel))
  · exact useSecond (r:=11) inv h f e (by decide) (by decide)
      (second (j:=3) inv (by decide) (by decide +kernel))
  · exact useSecond (r:=13) inv h f e (by decide) (by decide)
      (second (j:=6) inv (by decide) (by decide +kernel))
  · exact useSecond (r:=367) inv h f e (by decide) (by decide)
      (second (j:=9) inv (by decide) (by decide +kernel))

theorem dyadic (inv : Inv P) (h : Period P s) (f : 3^s ∣ x)
    (o : x%2=1) (k : ℕ) : F P (2^k*x) ↔ F P x := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => exact twiceOdd inv h f o
    | k+2 =>
      rw [show 2^(k+2)*x=4*(2^k*x) by ring]
      have t : F P (4*(2^k*x)) ↔ F P (3*(2^k*x)) := two inv _
      rw [show 3*(2^k*x)=2^k*(3*x) by ring] at t
      exact t.trans ((ih k (by omega) (dvd_mul_of_dvd_right f 3) (by omega)).trans
        (threeOdd inv h f o).symm)

theorem double (inv : Inv P) (h : Period P s) (f : 3^s ∣ x) :
    F P (2*x) ↔ F P x := by
  by_cases hx : x=0
  · simp [hx]
  obtain ⟨k,u,ou,rfl⟩:=Nat.exists_eq_two_pow_mul_odd hx
  have cop : (3^s).Coprime (2^k) :=
    (Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide)))
  have e:=cop.dvd_of_dvd_mul_left f
  have a:=Nat.odd_iff.mp ou
  rw [show 2*(2^k*u)=2^(k+1)*u by ring]
  exact (dyadic inv h e a _).trans (dyadic inv h e a _).symm

theorem triple (inv : Inv P) (h : Period P s) (f : 3^s ∣ x) :
    F P (3*x) ↔ F P x := by
  have t : F P (4*x) ↔ F P (3*x) := two inv _
  rw [show 4*x=2*(2*x) by ring] at t
  exact t.symm.trans ((double inv h (dvd_mul_of_dvd_right f 2)).trans (double inv h f))

theorem one_period (inv : Inv P) (h : Period P s) (n : ℕ) :
    P (1+3^(s+1)*n) ↔ P (1+3^s*n) := by
  rw [show 3^(s+1)*n=3*(3^s*n) by ring]
  exact triple inv h (dvd_mul_right _ _)

#print axioms gate
#print axioms edge
#print axioms threeOdd
#print axioms second
#print axioms a2
#print axioms useSecond
#print axioms twiceOdd
#print axioms dyadic
#print axioms double
#print axioms triple
#print axioms one_period
end CollatzConjecture.PowerRayCollapse
