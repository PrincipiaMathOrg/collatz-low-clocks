import Collatz.Community.Ledger.Row314RelayBeam
import Collatz.Community.Ledger.Row314RelayElevate

/-!
A short downward propagation of a full trit level. At a unit y one may
replace P y by P (1 + 3^k y) at any available high grade. Two paths
to the same constant with different grades supply a period. The input
is restricted to multiples of 81. All levels down to zero follow.
-/
namespace CollatzConjecture.Row314RelayRung
open Row314CriticalTransfer (Inv)
open Row314RelayInterval (Contact contact)
open Row314RelayLattice (AtE F to_two exchange)
open Row314RelayStride (Period every)
open Row314RelayElevate (Stable identify)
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

def Good (p : ℕ) (x : Form) (z : Step) : Prop :=
  z.base.constant%3≠0 ∧ z.base.slope%3=0 ∧ p≤ z.grade ∧
  Contact z.base (if z.rev then z.out else x) z.clock 0 ∧
  Contact (raised z) (if z.rev then x else z.out) z.clock 0

instance (p : ℕ) (x : Form) (z : Step) : Decidable (Good p x z) := by
  unfold Good
  infer_instance

def check (p : ℕ) (y : Form) : List Step → Form → Bool
  | [], x => decide (x.constant=y.constant ∧ x.slope=y.slope)
  | z::zs, x => decide (Good p x z) && check p y zs z.out

variable {P : ℕ → Prop} {p q k : ℕ} {x y : Form} {z : Step} {zs : List Step}

theorem above (h : Stable P p) (m : p≤ q) : Stable P q :=
  fun _ w => h _ (dvd_trans (pow_dvd_pow 3 m) w)

theorem one (i : Inv P) (h : Stable P p) (a : Good p x z) (t : ℕ) :
    P (value x t) ↔ P (value z.out t) := by
  obtain ⟨r,m,l,a,b⟩:=a
  have u : value z.base t%3≠0 := by
    unfold value
    rwa [Nat.add_mod,Nat.mul_mod,m,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  have j : P (value z.base t) ↔ P (value (raised z) t) := by
    have w:=identify i (above h l) u
    rw [show value (raised z) t=1+177147*(3^z.grade*value z.base t) by
      simp only [raised,value,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]]
    exact w
  have s:=contact i a t
  have v:=contact i b t
  cases e : z.rev with
  | false =>
    simp only [e,Bool.false_eq_true,if_false] at s v
    exact s.symm.trans (j.trans v)
  | true =>
    simp only [e,if_true] at s v
    exact v.symm.trans (j.symm.trans s)

theorem path (i : Inv P) (h : Stable P p) (a : check p y zs x=true) (t : ℕ) :
    P (value x t) ↔ P (value y t) := by
  induction zs generalizing x with
  | nil =>
    simp only [check,decide_eq_true_eq] at a
    rw [show value x t=value y t by unfold value;rw [a.1,a.2]]
  | cons z zs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at a
    exact (one i h a.1 t).trans (ih a.2)

theorem propagate (i : Inv P) (a : Period P p k) (l : 0< k) : Stable P p := by
  rintro _ ⟨v,rfl⟩
  exact every i a l v

theorem trits (i : Inv P) (l : 0< k)
    (w : ∀ t, P (1+3^(11+p)*t) ↔ P (1+3^(11+p+k)*t)) : Stable P p := by
  apply propagate (k:=k) i _ l
  intro t
  unfold F
  have e:=w t
  rw [pow_add 3 (11+p),pow_add 3 11] at e
  simp only [Nat.mul_assoc] at e
  exact e

theorem bit (i : Inv P)
    (w : ∀ t, P (1+531441*t) ↔ P (2+1594323*t)) : Stable P 1 := by
  have b (t : ℕ) : F P (3*t) ↔ F P (3*(2*t)) := by
    have f:=to_two i (3*t)
    rw [show 2*(3*t)=3*(2*t) by omega,show 531441*(3*t)=1594323*t by omega] at f
    have u : F P (3*t) ↔ P (1+531441*t) := by
      unfold F
      rw [show 177147*(3*t)=531441*t by omega]
    exact u.trans ((w t).trans f.symm)
  apply propagate (k:=1) i _ (by decide)
  intro v
  have w:=exchange i (3*v)
  rw [show 4*(3*v)=3*(2*(2*v)) by omega] at w
  exact (b v).trans ((b (2*v)).trans w)

def route1 : List Step :=
  [⟨⟨2,3538944⟩,⟨53207,94143178827⟩,17,1,false⟩,
   ⟨⟨3641,6442450944⟩,⟨668,1162261467⟩,31,1,true⟩,
   ⟨⟨110743,195689447424⟩,⟨4315417,7625597484987⟩,28,1,false⟩,
   ⟨⟨157679,278628139008⟩,⟨159833,282429536481⟩,19,1,true⟩,
   ⟨⟨36911,65229815808⟩,⟨12945086,22876792454961⟩,28,1,false⟩,
   ⟨⟨116657,206158430208⟩,⟨1,1594323⟩,36,1,true⟩]

private theorem ok1 : check 1 ⟨1,1594323⟩ route1 ⟨1,177147⟩=true := by
  decide +kernel

theorem lower1 (i : Inv P) (h : Stable P 1) : Stable P 0 := by
  apply trits (k:=2) i (by decide)
  exact fun t => path i h ok1 t

def route2 : List Step :=
  [⟨⟨805,2415919104⟩,⟨10457,31381059609⟩,28,2,false⟩,
   ⟨⟨43453,130459631616⟩,⟨2539907,7625597484987⟩,29,2,false⟩,
   ⟨⟨137333,412316860416⟩,⟨130,387420489⟩,37,2,true⟩,
   ⟨⟨19,56623104⟩,⟨2,1594323⟩,21,2,true⟩]

private theorem ok2 : check 2 ⟨2,1594323⟩ route2 ⟨1,531441⟩=true := by
  decide +kernel

theorem lower2 (i : Inv P) (h : Stable P 2) : Stable P 1 := by
  apply bit i
  exact fun t => path i h ok2 t

def route3 : List Step :=
  [⟨⟨1,28311552⟩,⟨269347,7625597484987⟩,20,3,false⟩,
   ⟨⟨10921,309237645312⟩,⟨65441054,1853020188851841⟩,35,3,false⟩,
   ⟨⟨410,11609505792⟩,⟨5,129140163⟩,16,3,true⟩,
   ⟨⟨287,8153726976⟩,⟨89471,2541865828329⟩,25,3,false⟩,
   ⟨⟨14513,412316860416⟩,⟨14,387420489⟩,37,3,true⟩,
   ⟨⟨174001,4947802324992⟩,⟨21721925,617673396283947⟩,39,3,false⟩,
   ⟨⟨55055,1565515579392⟩,⟨125,3486784401⟩,31,3,true⟩,
   ⟨⟨448043,12524124635136⟩,⟨2455211,68630377364883⟩,34,3,false⟩,
   ⟨⟨265507,7421703487488⟩,⟨1,14348907⟩,38,3,true⟩]

private theorem ok3 : check 3 ⟨1,14348907⟩ route3 ⟨1,1594323⟩=true := by
  decide +kernel

theorem lower3 (i : Inv P) (h : Stable P 3) : Stable P 2 := by
  apply trits (k:=2) i (by decide)
  exact fun t => path i h ok3 t

def route4 : List Step :=
  [⟨⟨85,12884901888⟩,⟨16769,2541865828329⟩,32,4,false⟩,
   ⟨⟨696221,105553116266496⟩,⟨1358045,205891132094649⟩,45,4,false⟩,
   ⟨⟨1721,260919263232⟩,⟨26,3486784401⟩,30,4,true⟩,
   ⟨⟨261613,39582418599936⟩,⟨4082404,617673396283947⟩,42,4,false⟩,
   ⟨⟨3449,521838526464⟩,⟨71,10460353203⟩,31,5,true⟩,
   ⟨⟨700985,105553116266496⟩,⟨12306026,1853020188851841⟩,45,4,false⟩,
   ⟨⟨6161,927712935936⟩,⟨1,43046721⟩,35,4,true⟩]

private theorem ok4 : check 4 ⟨1,43046721⟩ route4 ⟨1,4782969⟩=true := by
  decide +kernel

theorem lower4 (i : Inv P) (h : Stable P 4) : Stable P 3 := by
  apply trits (k:=2) i (by decide)
  exact fun t => path i h ok4 t

theorem ground (i : Inv P) (h : Stable P 4) : Stable P 0 :=
  lower1 i (lower2 i (lower3 i (lower4 i h)))

theorem all_inputs (i : Inv P) (h : Stable P 4) (u : ℕ) : AtE P u :=
  ground i h u (by simp)

#print axioms above
#print axioms one
#print axioms path
#print axioms propagate
#print axioms trits
#print axioms bit
#print axioms lower1
#print axioms lower2
#print axioms lower3
#print axioms lower4
#print axioms ground
#print axioms all_inputs
end CollatzConjecture.Row314RelayRung
