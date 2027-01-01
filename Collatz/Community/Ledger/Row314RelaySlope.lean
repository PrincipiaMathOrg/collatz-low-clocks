import Collatz.Community.Ledger.Row314RelayBeam
import Collatz.Community.Ledger.Row314RelayElevate

/-!
A one-sided rule on the 20 gate supplies all forward jumps above a
threshold. A positive shift on a normalized pair gives both directions
at a new level. Only then can reverse jumps be used at that level.
-/
namespace CollatzConjecture.Row314RelaySlope
open Row314CriticalTransfer (Inv)
open Row314RelayInterval (Contact contact)
open Row314RelayLattice (AtE F to_two exchange)
open Row314RelayStride (first second)
open Row314RelayElevate (Stable Falling identify lifted Raise combine)
open ThreeHeightSixGateCertificates (Form value)
set_option maxRecDepth 46000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 8192

structure Step where
  base : Form
  out : Form
  clock : ℕ
  grade : ℕ
  rev : Bool

def raised (z : Step) : Form :=
  ⟨1+177147*(3^z.grade*z.base.constant),177147*(3^z.grade*z.base.slope)⟩

def Good (p q : ℕ) (x : Form) (z : Step) : Prop :=
  z.base.constant%3≠0 ∧ z.base.slope%3=0 ∧ p≤ z.grade ∧
  (z.rev=true → q≠0 ∧ q≤ z.grade) ∧
  Contact z.base (if z.rev then z.out else x) z.clock 0 ∧
  Contact (raised z) (if z.rev then x else z.out) z.clock 0

instance (p q : ℕ) (x : Form) (z : Step) : Decidable (Good p q x z) := by
  unfold Good
  infer_instance

def check (p q : ℕ) (y : Form) : List Step → Form → Bool
  | [], x => decide (x.constant=y.constant ∧ x.slope=y.slope)
  | z::zs, x => decide (Good p q x z) && check p q y zs z.out

variable {P : ℕ → Prop} {p q k : ℕ} {x y : Form} {z : Step} {zs : List Step}

theorem above (h : Stable P p) (m : p≤ q) : Stable P q :=
  fun _ w => h _ (dvd_trans (pow_dvd_pow 3 m) w)

theorem restrictRule (h : Falling P p) (m : p≤ q) : Falling P q :=
  fun _ w => h _ (dvd_trans (pow_dvd_pow 3 m) w)

theorem one (i : Inv P) (h : Falling P p) (d : q≠0 → Stable P q)
    (a : Good p q x z) (t : ℕ) : P (value x t) → P (value z.out t) := by
  obtain ⟨r,m,l,o,a,b⟩:=a
  have u : value z.base t%3≠0 := by
    unfold value
    rwa [Nat.add_mod,Nat.mul_mod,m,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  have j : P (value (raised z) t) ↔ F P (3^z.grade*value z.base t) := by
    unfold F
    rw [show value (raised z) t=1+177147*(3^z.grade*value z.base t) by
      simp only [raised,value,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]]
  have s:=contact i a t
  have v:=contact i b t
  cases e : z.rev with
  | false =>
    simp only [e,Bool.false_eq_true,if_false] at s v
    exact fun w => v.mp (j.mpr (lifted i (restrictRule h l) u (s.mpr w)))
  | true =>
    simp only [e,if_true] at s v
    have c:=identify i (above (d (o e).1) (o e).2) u
    exact fun w => s.mp (c.mpr (j.mp (v.mpr w)))

theorem path (i : Inv P) (h : Falling P p) (d : q≠0 → Stable P q)
    (a : check p q y zs x=true) (t : ℕ) : P (value x t) → P (value y t) := by
  induction zs generalizing x with
  | nil =>
    simp only [check,decide_eq_true_eq] at a
    rw [show value x t=value y t by unfold value;rw [a.1,a.2]]
    exact fun w => w
  | cons z zs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at a
    exact fun w => ih a.2 (one i h d a.1 t w)

theorem trits (i : Inv P) (h : Falling P p) (m : p≤ q) (l : 0< k)
    (a : ∀ t, P (1+3^(11+q)*t) → P (1+3^(11+q+k)*t)) : Stable P q := by
  apply combine i h m _ l
  intro t w
  have z:=a t ((first q t).mp w)
  rw [pow_add 3 (11+q),Nat.mul_assoc] at z
  rw [Nat.mul_left_comm]
  exact (first q _).mpr z

theorem bits (i : Inv P) (h : Falling P p) (m : p≤ q)
    (a : ∀ t, P (1+3^(11+q)*t) → P (2+3^(12+q+k)*t)) : Stable P q := by
  have f (v : ℕ) (r : 3^q ∣ v) : F P v → F P (2*(3^k*v)) := by
    obtain ⟨x,rfl⟩:=r
    intro w
    have z:=a x ((first q x).mp w)
    rw [pow_add 3 (12+q),Nat.mul_assoc] at z
    rw [Nat.mul_left_comm (3^k) (3^q),Nat.mul_left_comm 2 (3^q)]
    exact (second i q _).mpr z
  apply combine i h m (k:=k+k+1) _ (by omega)
  intro t w
  let v:=3^q*t
  have r : 3^q ∣ v:=dvd_mul_right _ _
  have z:=f _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right r (3^k)) 2) (f v r w)
  have e:=exchange i (3^k*(3^k*v))
  rw [show 2*(3^k*(2*(3^k*v)))=4*(3^k*(3^k*v)) by ring] at z
  change F P (3^(k+k+1)*v)
  rw [pow_succ',pow_add,Nat.mul_assoc,Nat.mul_assoc]
  exact e.mp z

def route20 : List Step :=
  [⟨⟨19,3298534883328⟩,⟨2,282429536481⟩,40,2,false⟩]

private theorem ok20 : check 2 0 ⟨2,282429536481⟩ route20 ⟨1,3486784401⟩=true := by
  decide +kernel

theorem level20 (i : Inv P) (h : Falling P 2) : Stable P 9 := by
  apply bits (k:=3) i h (by decide)
  exact fun t => path (q:=0) i h (by simp) ok20 t

def route18 : List Step :=
  [⟨⟨19,206158430208⟩,⟨10,94143178827⟩,36,2,false⟩,
   ⟨⟨59963,633318697598976⟩,⟨722,7625597484987⟩,46,2,false⟩,
   ⟨⟨11173,118747255799808⟩,⟨2153,22876792454961⟩,42,2,false⟩,
   ⟨⟨67861,722204136308736⟩,⟨4701152,50031545098999707⟩,24,2,false⟩,
   ⟨⟨59509,633318697598976⟩,⟨2,3486784401⟩,46,9,true⟩]

private theorem ok18 : check 2 9 ⟨2,3486784401⟩ route18 ⟨1,387420489⟩=true := by
  decide +kernel

theorem level18 (i : Inv P) (h : Falling P 2) (b : Stable P 9) : Stable P 7 := by
  apply bits (k:=1) i h (by decide)
  exact fun t => path i h (fun _ => b) ok18 t

def route16 : List Step :=
  [⟨⟨19,12884901888⟩,⟨17,10460353203⟩,32,2,false⟩,
   ⟨⟨5221,3522410053632⟩,⟨8239772,5559060566555523⟩,29,3,false⟩,
   ⟨⟨29335,19791209299968⟩,⟨2,387420489⟩,41,7,true⟩]

private theorem ok16 : check 2 7 ⟨2,387420489⟩ route16 ⟨1,43046721⟩=true := by
  decide +kernel

theorem level16 (i : Inv P) (h : Falling P 2) (b : Stable P 7) : Stable P 5 := by
  apply bits (k:=1) i h (by decide)
  exact fun t => path i h (fun _ => b) ok16 t

def route15 : List Step :=
  [⟨⟨19,1811939328⟩,⟨37,3486784401⟩,26,2,false⟩,
   ⟨⟨153553,14843406974976⟩,⟨19169243,1853020188851841⟩,39,2,false⟩,
   ⟨⟨19,1836660096⟩,⟨13,1162261467⟩,7,5,true⟩,
   ⟨⟨2081,206158430208⟩,⟨230924,22876792454961⟩,36,2,false⟩,
   ⟨⟨2963,293534171136⟩,⟨2,129140163⟩,27,5,true⟩]

private theorem ok15 : check 2 5 ⟨2,129140163⟩ route15 ⟨1,14348907⟩=true := by
  decide +kernel

theorem level15 (i : Inv P) (h : Falling P 2) (b : Stable P 5) : Stable P 4 := by
  apply bits (k:=1) i h (by decide)
  exact fun t => path i h (fun _ => b) ok15 t

theorem four (i : Inv P) (h : Falling P 2) : Stable P 4 :=
  level15 i h (level16 i h (level18 i h (level20 i h)))

#print axioms above
#print axioms restrictRule
#print axioms one
#print axioms path
#print axioms trits
#print axioms bits
#print axioms level20
#print axioms level18
#print axioms level16
#print axioms level15
#print axioms four
end CollatzConjecture.Row314RelaySlope
