import Collatz.Community.Ledger.Row314RelayPhase
import Collatz.Community.Ledger.Row314RelayAim

/-!
Conditional ascent from a single congruence class of descending calls.
At level p a unit can always reach its shifted label. One positive
change of exponent at a higher level forces a two-sided period there.
-/
namespace CollatzConjecture.Row314RelayElevate
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F AtE exchange)
open Row314RelayPositive (double_pow pair_pow unit_pow)
open Row314RelayPhase (Near clock2 clock6 clock13 offsets binary)
set_option maxHeartbeats 12500000
set_option maxRecDepth 52000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {p q v x y z n r k : ℕ}

def Falling (P : ℕ → Prop) (p : ℕ) :=
  ∀ v, 3^p ∣ v → F P (6*v) → F P v
def Stable (P : ℕ → Prop) (q : ℕ) :=
  ∀ v, 3^q ∣ v → AtE P v

theorem lower (i : Inv P) (d : Falling P p) (m : 3^p ∣ v) :
    F P (27*v) → F P (6*v) := by
  have a:=exchange i (9*v)
  rw [show 4*(9*v)=6*(6*v) by omega,show 3*(9*v)=27*v by omega] at a
  exact fun t => d _ (dvd_mul_of_dvd_right m 6) (a.mpr t)

theorem reduce (i : Inv P) (d : Falling P p) (m : 3^p ∣ v) :
    F P (27*v) → F P v :=
  fun t => d _ m (lower i d m t)

theorem descend (i : Inv P) (d : Falling P p) (m : 3^p ∣ v) (r : ℕ) :
    F P (8^r*v) → F P v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Nat.mul_assoc]
    have e:=exchange i (2*(8^r*v))
    rw [show 4*(2*(8^r*v))=8*(8^r*v) by omega,
        show 3*(2*(8^r*v))=6*(8^r*v) by omega] at e
    exact fun t => ih (d _ (dvd_mul_of_dvd_right m _) (e.mp t))

theorem scale (i : Inv P) (p r x : ℕ) :
    P (1+4194304*(8^r*(2^(2*p)*x))) ↔ F P (8^r*(3^p*x)) := by
  have a:=pair_pow i (11+p) (8^r*x)
  rw [show 2*(11+p)=22+2*p by omega,pow_add 2 22,pow_add 3 11,
      Nat.mul_assoc (2^22),Nat.mul_assoc (3^11),
      Nat.mul_left_comm (2^(2*p)) (8^r) x,Nat.mul_left_comm (3^p) (8^r) x] at a
  exact a

theorem lifted (i : Inv P) (d : Falling P p) (u : x%3≠0) :
    P x → F P (3^p*x) := by
  obtain ⟨k,w,b,e⟩:=Row314RelayAim.turn_to (y:=1) (unit_pow u (2*p)) (by decide) 35 (16+p)
  have a : 1+129140163*(3^p*w)=2^k*(2^(2*p)*x) := by
    rw [e,show 16+p+1=17+p by omega,pow_add 3 17,Nat.mul_assoc (3^17)] <;> rfl
  have t : Near (3^p*w) := by
    unfold Near
    rw [a]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) b) _
  intro z
  have m : 3^p ∣ 3^p*w := dvd_mul_right _ _
  have j : F P (729*(3^p*w)) := by
    unfold F
    rw [show 1+177147*(729*(3^p*w))=2^k*(2^(2*p)*x) by rw [←a];ring]
    exact (double_pow i k _).mpr ((double_pow i (2*p) _).mpr z)
  rw [show 729*(3^p*w)=27*(27*(3^p*w)) by ring] at j
  have w2 : F P (162*(3^p*w)) := by
    rw [show 162*(3^p*w)=6*(27*(3^p*w)) by ring]
    exact lower i d (dvd_mul_of_dvd_right m 27) j
  have w6:=reduce i d (dvd_mul_of_dvd_right m 27) j
  have w13:=reduce i d m w6
  have last (r : ℕ) : P (1+4194304*(8^r*(2^(2*p)*x))) → F P (3^p*x) :=
    fun f => descend i d (dvd_mul_right _ _) r ((scale i p r x).mp f)
  rcases offsets b with ⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩
  · rw [binary 2] at a
    exact last r ((clock2 i t a).mp w2)
  · rw [binary 6] at a
    exact last r ((clock6 i t a).mp w6)
  rw [binary 13] at a
  exact last r ((clock13 i t a).mp w13)

theorem identify (i : Inv P) (a : Stable P q) (u : x%3≠0) :
    P x ↔ F P (3^q*x) := by
  have d : Falling P q := fun v h => (a v h).mpr
  refine ⟨lifted i d u,?_⟩
  let C : ℕ → Prop := fun n => ¬P n
  have j : Inv C := fun n => not_congr (i n)
  have g : Falling C q :=
    fun v m h z => h ((a _ m).mp z)
  exact fun h => Classical.byContradiction fun b => lifted j g u b h

def Raise (P : ℕ → Prop) (q k : ℕ) :=
  ∀ v, F P (3^q*v) → F P (3^k*(3^q*v))

theorem drop_all (i : Inv P) (d : Falling P p) (m : 3^p ∣ v) (r : ℕ) :
    F P (27^r*v) → F P v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact fun t => ih (reduce i d (dvd_mul_of_dvd_right m _) t)

theorem climb (a : Raise P q k) (m : 3^q ∣ v) : F P v → F P (3^k*v) := by
  obtain ⟨u,rfl⟩:=m
  exact a u

theorem combine (i : Inv P) (d : Falling P p) (l : p≤ q)
    (a : Raise P q k) (f : 0< k) : Stable P q := by
  intro v m
  have m0 : 3^p ∣ v:=dvd_trans (pow_dvd_pow 3 l) m
  refine ⟨?_,d v m0⟩
  intro z
  have z1:=climb a m z
  have m1:=dvd_mul_of_dvd_right m (3^k)
  have z2:=climb a m1 z1
  have z3:=climb a (dvd_mul_of_dvd_right m1 (3^k)) z2
  have e : 3^k*(3^k*(3^k*v))=27^(k-1)*(27*v) := by
    rw [←Nat.mul_assoc (27^(k-1)),←pow_succ,Nat.sub_add_cancel f,
        show (27:ℕ)=3^3 by decide,←pow_mul,Nat.mul_comm 3 k,pow_mul]
    ring
  rw [e] at z3
  exact lower i d m0 (drop_all i d (dvd_mul_of_dvd_right m0 27) _ z3)

theorem terminal (i : Inv P) (d : Falling P p) (l : p≤2*q)
    (a : Raise P (2*q) k) (f : 0< k) (u : x%3≠0) :
    P x ↔ F P (9^q*x) := by
  have r:=identify i (combine i d l a f) u
  rw [pow_mul 3 2] at r
  exact r

#print axioms lower
#print axioms reduce
#print axioms descend
#print axioms scale
#print axioms lifted
#print axioms identify
#print axioms drop_all
#print axioms climb
#print axioms combine
#print axioms terminal
end CollatzConjecture.Row314RelayElevate
