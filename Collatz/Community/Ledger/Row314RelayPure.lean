import Collatz.Community.Ledger.Row314RelaySlope
import Collatz.Community.Ledger.Row314RelayRung

/-!
A one-direction tripling comparison at a fixed power, with odd parameter.
At a rotated unit the six-step and thirteen-step clocks have opposite
parity. One produces a power of four, so both the input and the output
of each invocation of the tripling comparison are odd parameters.
-/
namespace CollatzConjecture.Row314RelayPure
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (AtE F exchange)
open Row314RelayPositive (double_pow pair_pow unit_pow odd_change pow_mod_three)
open Row314RelayPhase (Near clock6 clock13)
open Row314RelayStride (first second)
open Row314RelayInterval (contact)
open Row314RelaySlope (Step Good raised check)
open ThreeHeightSixGateCertificates (Form value)
set_option maxRecDepth 54000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 8192

def Down (P : ℕ → Prop) (p : ℕ) :=
  ∀ x, x%2=1 → F P (3^p*(3*x)) → F P (3^p*x)

def Fixed (P : ℕ → Prop) (p : ℕ) :=
  ∀ x, x%2=1 → (F P (3^p*(3*x)) ↔ F P (3^p*x))

variable {P : ℕ → Prop} {x y v p q k : ℕ}

theorem odd (o : x%2=1) (j : ℕ) : 3^j*x%2=1 := by
  rw [Nat.mul_mod,pow_mod_three j,o]

theorem oddForm (i : Inv P) (p : ℕ) (o : x%2=1) :
    P (3^(10+p)*x) ↔ F P (3^p*x) := by
  apply (odd_change i (odd o (10+p))).trans
  rw [show 3*(3^(10+p)*x)=3^(11+p)*x by
    rw [show 11+p=10+p+1 by omega,pow_succ',Nat.mul_assoc]]
  exact (first p x).symm

def Trip (P : ℕ → Prop) (p : ℕ) :=
  ∀ t, t%2=1 → P (3^(11+p)*t) → P (3^(10+p)*t)

theorem trip_iff (i : Inv P) : Trip P p ↔ Down P p := by
  have e (t : ℕ) (o : t%2=1) : P (3^(11+p)*t) ↔ F P (3^p*(3*t)) := by
    rw [show 11+p=10+p+1 by omega,pow_succ,Nat.mul_assoc]
    exact oddForm i p (by omega)
  constructor
  · exact fun h t o v => (oddForm i p o).mp (h t o ((e t o).mpr v))
  exact fun h t o v => (oddForm i p o).mpr (h t o ((e t o).mp v))

theorem restrictRule (d : Down P p) (l : p≤ q) : Down P q := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le l
  intro x o
  rw [pow_add,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm (3^r) 3]
  exact d _ (odd o r)

theorem lower (d : Down P p) (o : x%2=1) (r : ℕ) :
    F P (3^p*(3^r*x)) → F P (3^p*x) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Nat.mul_assoc 3]
    exact fun w => ih (d _ (odd o r) w)

theorem shift (i : Inv P) (d : Down P p) (o : x%2=1) (r : ℕ) :
    P (1+2^(22+2*r)*(2^(2*p)*x)) → F P (3^p*x) := by
  have z:=pair_pow i (11+p+r) x
  rw [show 2*(11+p+r)=22+2*r+2*p by omega,pow_add 2 (22+2*r),
      Nat.mul_assoc,pow_add 3 (11+p),pow_add 3 11] at z
  simp only [Nat.mul_assoc] at z
  exact fun h => lower d o r (z.mp h)

theorem parity (l : 35≤ k) :
    (∃ r, k=6+(22+2*r)) ∨ (∃ r, k=13+(22+2*r)) := by
  by_cases e : k%2=0
  · exact .inl ⟨(k-28)/2,by omega⟩
  exact .inr ⟨(k-35)/2,by omega⟩

theorem lifted (i : Inv P) (d : Down P p) (o : x%2=1) (u : x%3≠0) :
    P x → F P (3^p*x) := by
  obtain ⟨k,w,b,e⟩:=Row314RelayAim.turn_to (y:=1) (unit_pow u (2*p)) (by decide) 35 (16+p)
  have a : 1+129140163*(3^p*w)=2^k*(2^(2*p)*x) := by
    rw [e,show 16+p+1=17+p by omega,pow_add 3 17,Nat.mul_assoc (3^17)]
    rfl
  have t : Near (3^p*w) := by
    unfold Near
    rw [a]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) b) _
  have z : w%2=1 := by
    obtain ⟨v,r⟩:=Row314RelayPhase.residue t
    have m : 3^p*w%2=1 := by
      rw [r,Nat.add_mod,Nat.mul_mod,show (131072:ℕ)%2=0 by decide,zero_mul]
      rfl
    rwa [Nat.mul_mod,pow_mod_three,one_mul,Nat.mod_mod] at m
  intro j
  have top : F P (3^p*(3^6*w)) := by
    unfold F
    rw [show 1+177147*(3^p*(3^6*w))=2^k*(2^(2*p)*x) by
        rw [←a,show (3:ℕ)^6=729 by decide];ring]
    exact (double_pow i k _).mpr ((double_pow i (2*p) _).mpr j)
  rcases parity b with ⟨r,rfl⟩|⟨r,rfl⟩
  · have h : F P (27*(3^p*w)) := by
      rw [Nat.mul_left_comm 27 (3^p)]
      apply lower (x:=27*w) d (odd z 3) 3
      rw [show 3^3*(27*w)=3^6*w by ring]
      exact top
    rw [pow_add 2 6,Nat.mul_assoc] at a
    exact shift i d o r ((clock6 i t a).mp h)
  have h:=lower d z 6 top
  rw [pow_add 2 13,Nat.mul_assoc] at a
  exact shift i d o r ((clock13 i t a).mp h)

theorem identify (i : Inv P) (b : Fixed P p) (o : x%2=1) (u : x%3≠0) :
    P x ↔ F P (3^p*x) := by
  refine ⟨lifted i (fun v h => (b v h).mp) o u,?_⟩
  let C : ℕ → Prop:=fun v => ¬P v
  have j : Inv C:=fun v => not_congr (i v)
  have d : Down C p:=fun v h f w => f ((b v h).mpr w)
  exact fun w => Classical.byContradiction fun f => lifted j d o u f w

theorem higher (b : Fixed P p) (l : p≤ q) : Fixed P q := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le l
  intro x o
  rw [pow_add,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm (3^r) 3]
  exact b _ (odd o r)

def oddStep (z : Step) := z.base.constant%2=1 ∧ z.base.slope%2=0

instance (z : Step) : Decidable (oddStep z) := by
  unfold oddStep
  infer_instance

def which : List Step → Bool
  | [] => true
  | z::zs => decide (oddStep z) && which zs

variable {a b : Form} {z : Step} {zs : List Step}

theorem one (i : Inv P) (h : Down P p) (d : q≠0 → Fixed P q)
    (g : Good p q a z) (od : oddStep z) (t : ℕ) : P (value a t) → P (value z.out t) := by
  obtain ⟨r,m,l,o,a,b⟩:=g
  have u : value z.base t%3≠0 := by
    unfold value
    rwa [Nat.add_mod,Nat.mul_mod,m,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  have ov : value z.base t%2=1 := by
    unfold value
    rw [Nat.add_mod,Nat.mul_mod,od.1,od.2,zero_mul]
    rfl
  have j : P (value (raised z) t) ↔ F P (3^z.grade*value z.base t) := by
    unfold F
    rw [show value (raised z) t=1+177147*(3^z.grade*value z.base t) by
      simp only [raised,value,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]]
  have s:=contact i a t
  have v:=contact i b t
  cases e : z.rev with
  | false =>
    simp only [e,Bool.false_eq_true,ite_false] at s v
    exact fun w => v.mp (j.mpr (lifted i (restrictRule h l) ov u (s.mpr w)))
  | true =>
    simp only [e,ite_true] at s v
    have c:=identify i (higher (d (o e).1) (o e).2) ov u
    exact fun w => s.mp (c.mpr (j.mp (v.mpr w)))

theorem path (i : Inv P) (h : Down P p) (d : q≠0 → Fixed P q)
    (g : check p q b zs a=true) (od : which zs=true) (t : ℕ) : P (value a t) → P (value b t) := by
  induction zs generalizing a with
  | nil =>
    simp only [check,decide_eq_true_eq] at g
    rw [show value a t=value b t by unfold value;rw [g.1,g.2]]
    exact fun w => w
  | cons z zs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at g
    simp only [which,Bool.and_eq_true,decide_eq_true_eq] at od
    exact fun w => ih g.2 od.2 (one i h d g.1 od.1 t w)

theorem completeRise (h : Down P p) (m : p≤ q) (l : 0< k)
    (r : Row314RelayElevate.Raise P q k) : Fixed P q := by
  have d:=restrictRule h m
  intro x o
  refine ⟨d x o,fun w => ?_⟩
  have z:=r x w
  rw [Nat.mul_left_comm (3^k) (3^q),show k=k-1+1 by omega,pow_succ 3 (k-1),Nat.mul_assoc (3^(k-1))] at z
  exact lower d (show 3*x%2=1 by omega) (k-1) z

theorem trits (_i : Inv P) (h : Down P p) (m : p≤ q) (l : 0< k)
    (a : ∀ t, P (1+3^(11+q)*t) → P (1+3^(11+q+k)*t)) : Fixed P q := by
  apply completeRise h m l
  intro t w
  have z:=a t ((first q t).mp w)
  rw [pow_add 3 (11+q),Nat.mul_assoc] at z
  rw [Nat.mul_left_comm]
  exact (first q _).mpr z

theorem bits (i : Inv P) (h : Down P p) (m : p≤ q)
    (a : ∀ t, P (1+3^(11+q)*t) → P (2+3^(12+q+k)*t)) : Fixed P q := by
  have f (v : ℕ) (r : 3^q ∣ v) : F P v → F P (2*(3^k*v)) := by
    obtain ⟨x,rfl⟩:=r
    intro w
    have z:=a x ((first q x).mp w)
    rw [pow_add 3 (12+q),Nat.mul_assoc] at z
    rw [Nat.mul_left_comm (3^k) (3^q),Nat.mul_left_comm 2 (3^q)]
    exact (second i q _).mpr z
  apply completeRise h m (k:=k+k+1) (by omega)
  intro t w
  let v:=3^q*t
  have r : 3^q ∣ v:=dvd_mul_right _ _
  have z:=f _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right r (3^k)) 2) (f v r w)
  have e:=exchange i (3^k*(3^k*v))
  rw [show 2*(3^k*(2*(3^k*v)))=4*(3^k*(3^k*v)) by ring] at z
  change F P (3^(k+k+1)*v)
  rw [pow_succ',pow_add,Nat.mul_assoc,Nat.mul_assoc]
  exact e.mp z

def route24 : List Step :=
  [⟨⟨5309,13510798882111488⟩,⟨1,2541865828329⟩,52,4,false⟩]

private theorem ok24 : check 4 0 ⟨1,2541865828329⟩ route24 ⟨1,282429536481⟩=true := by
  decide +kernel

theorem level24 (i : Inv P) (h : Down P 4) : Fixed P 13 := by
  apply trits (k:=2) i h (by decide) (by decide)
  exact fun t => path (q:=0) i h (by simp) ok24 (by decide +kernel) t

def route20 : List Step :=
  [⟨⟨7445,422212465065984⟩,⟨10892,617673396283947⟩,47,6,false⟩,
   ⟨⟨1448851,82170781731127296⟩,⟨1929296627,109418989131512359209⟩,34,5,false⟩,
   ⟨⟨238225,13510798882111488⟩,⟨2,10460353203⟩,52,14,true⟩]

private theorem ok20 : check 4 13 ⟨2,10460353203⟩ route20 ⟨1,3486784401⟩=true := by
  decide +kernel

theorem level20 (i : Inv P) (h : Down P 4) (b : Fixed P 13) : Fixed P 9 := by
  apply bits (k:=0) i h (by decide)
  exact fun t => path (q:=13) i h (fun _ => b) ok20 (by decide +kernel) t

def route18 : List Step :=
  [⟨⟨5645,26388279066624⟩,⟨44045,205891132094649⟩,43,4,false⟩,
   ⟨⟨361285,1688849860263936⟩,⟨2,1162261467⟩,49,10,true⟩]

private theorem ok18 : check 4 9 ⟨2,1162261467⟩ route18 ⟨1,387420489⟩=true := by
  decide +kernel

theorem level18 (i : Inv P) (h : Down P 4) (b : Fixed P 9) : Fixed P 7 := by
  apply bits (k:=0) i h (by decide)
  exact fun t => path (q:=9) i h (fun _ => b) ok18 (by decide +kernel) t

def route17 : List Step :=
  [⟨⟨427973,158329674399744⟩,⟨135237761,50031545098999707⟩,44,4,false⟩,
   ⟨⟨12695,4696546738176⟩,⟨2,387420489⟩,31,7,true⟩]

private theorem ok17 : check 4 7 ⟨2,387420489⟩ route17 ⟨1,129140163⟩=true := by
  decide +kernel

theorem level17 (i : Inv P) (h : Down P 4) (b : Fixed P 7) : Fixed P 6 := by
  apply bits (k:=0) i h (by decide)
  exact fun t => path (q:=7) i h (fun _ => b) ok17 (by decide +kernel) t

def route16 : List Step :=
  [⟨⟨1543855,211106232532992⟩,⟨365889013,50031545098999707⟩,46,7,false⟩,
   ⟨⟨1760533,240734712102912⟩,⟨26,3486784401⟩,24,6,true⟩,
   ⟨⟨349649,50096498540544⟩,⟨12933173,1853020188851841⟩,36,6,false⟩,
   ⟨⟨736709,105553116266496⟩,⟨1,129140163⟩,45,6,true⟩]

private theorem ok16 : check 6 6 ⟨1,129140163⟩ route16 ⟨1,43046721⟩=true := by
  decide +kernel

theorem six (i : Inv P) (h : Down P 4) : Fixed P 6 :=
  level17 i h (level18 i h (level20 i h (level24 i h)))

theorem restore (i : Inv P) (b : Fixed P 6) :
    ∀ t, P (1+3^16*t) → P (1+3^17*t) :=
  fun t => path (p:=6) (q:=6) i (fun x o => (b x o).mp)
    (fun _ => b) ok16 (by decide +kernel) t

theorem five (i : Inv P) (b : Fixed P 6) : Row314RelayElevate.Stable P 5 := by
  let C : ℕ → Prop:=fun x => ¬P x
  have j : Inv C:=fun v => not_congr (i v)
  have d : Fixed C 6:=fun x o => not_congr (b x o)
  apply Row314RelayRung.trits (k:=1) i (by decide)
  exact fun t => ⟨restore i b t,fun u => Classical.byContradiction fun f => restore j d t f u⟩

def route5 : List Row314RelayRung.Step :=
  [⟨⟨548554,59373627899904⟩,⟨462242339,50031545098999707⟩,41,5,false⟩,
   ⟨⟨2082791,225434243432448⟩,⟨2612,282429536481⟩,35,5,true⟩,
   ⟨⟨548201,59373627899904⟩,⟨51327209,5559060566555523⟩,41,5,false⟩,
   ⟨⟨1949159,211106232532992⟩,⟨98,10460353203⟩,46,5,true⟩,
   ⟨⟨1560277,169075682574336⟩,⟨461704889,50031545098999707⟩,33,6,false⟩,
   ⟨⟨7792586,844424930131968⟩,⟨290,31381059609⟩,48,5,true⟩,
   ⟨⟨3695974,400771988324352⟩,⟨1384193222,150094635296999121⟩,39,7,false⟩,
   ⟨⟨7787402,844424930131968⟩,⟨4,387420489⟩,48,5,true⟩,
   ⟨⟨736709,79164837199872⟩,⟨17244230,1853020188851841⟩,43,5,false⟩,
   ⟨⟨699298,75144747810816⟩,⟨11,1162261467⟩,35,5,true⟩,
   ⟨⟨340630,37572373905408⟩,⟨453584468,50031545098999707⟩,34,7,false⟩,
   ⟨⟨717706,79164837199872⟩,⟨287,31381059609⟩,43,5,true⟩,
   ⟨⟨1079119,118747255799808⟩,⟨151554361,16677181699666569⟩,42,5,false⟩,
   ⟨⟨5335,587068342272⟩,⟨32,3486784401⟩,28,5,true⟩,
   ⟨⟨32135,3522410053632⟩,⟨152146181,16677181699666569⟩,29,7,false⟩,
   ⟨⟨361111,39582418599936⟩,⟨1,43046721⟩,42,5,true⟩]

private theorem ok5 : Row314RelayRung.check 5 ⟨1,43046721⟩ route5 ⟨1,14348907⟩=true := by
  decide +kernel

theorem lower5 (i : Inv P) (h : Row314RelayElevate.Stable P 5) : Row314RelayElevate.Stable P 4 := by
  apply Row314RelayRung.trits (k:=1) i (by decide)
  exact fun t => Row314RelayRung.path i h ok5 t

theorem all_inputs (i : Inv P) (d : Down P 4) (t : ℕ) : AtE P t :=
  Row314RelayRung.all_inputs i (lower5 i (five i (six i d))) t

theorem of_tripling (i : Inv P) (h : Trip P 4) (t : ℕ) : AtE P t :=
  all_inputs i ((trip_iff i).mp h) t

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ t : ℕ, t%2=1 → ReachesOne (3^15*t) → ReachesOne (3^14*t) := by
  constructor
  · intro a t o _
    apply collatz_of_open_steps a.1 a.2
    omega
  intro h
  have i:=OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  apply Row314RelayCenters.period_iff.mpr
  exact fun t => (Row314RelayCenters.period i t).mp (of_tripling i h t)

theorem reverse_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ t : ℕ, t%2=1 → ReachesOne (3^14*t) → ReachesOne (3^15*t) := by
  constructor
  · intro a t o _
    apply collatz_of_open_steps a.1 a.2
    omega
  intro h
  let C : ℕ → Prop:=fun x => ¬ReachesOne x
  have i:=OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  have j : Inv C:=fun v => not_congr (i v)
  have d : Trip C 4:=fun x o f z => f (h x o z)
  apply Row314RelayCenters.period_iff.mpr
  intro t
  apply (Row314RelayCenters.period i t).mp
  have a:=of_tripling j d t
  exact ⟨fun u => Classical.byContradiction fun f => a.mpr f u,
    fun u => Classical.byContradiction fun f => a.mp f u⟩

#print axioms odd
#print axioms oddForm
#print axioms trip_iff
#print axioms restrictRule
#print axioms lower
#print axioms shift
#print axioms parity
#print axioms lifted
#print axioms identify
#print axioms higher
#print axioms one
#print axioms path
#print axioms completeRise
#print axioms trits
#print axioms bits
#print axioms level24
#print axioms level20
#print axioms level18
#print axioms level17
#print axioms six
#print axioms restore
#print axioms five
#print axioms lower5
#print axioms all_inputs
#print axioms of_tripling
#print axioms open_steps_iff
#print axioms reverse_iff
end CollatzConjecture.Row314RelayPure
