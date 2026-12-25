import Collatz.Community.Ledger.OriginalRowZeroTemplateRealization
import Collatz.Community.Ledger.OriginalTerminatingPairSlope

/-! # The signed clock test on Fable's seeds and distinct physical completions

Fable supplied the eight initial pairs and their one-tick upper-source
returns. Their terminating lower clocks do not balance at those exact
seeds. Translations along the primitive upper rays give cofinally many
genuine, strictly cheaper original pairs with fixed lower and upper
ordinary contacts. The ninety-four-tick source word has a lower contact
inside the child's own wallet.
-/
namespace CollatzConjecture.OriginalRowZeroDistinctDefects

open Function
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open OriginalRowZeroInheritedCallback (rowSource Sample samples)
open OriginalRowZeroTemplateRealization (Ray Certified Step)
open OriginalTerminatingPairSlope (Uniform signed criterion)
local notation "T" => shortcutStep
set_option Elab.async false

structure Reading where
  parentTime : ℕ
  childTime : ℕ
  observed : ℤ
  required : ℤ
deriving DecidableEq

/-- The signed convention is time minus twice the number of odd steps.
The order is the order in Fable's original table. -/
def readings : List Reading :=
  [⟨139,77,16,-4⟩,⟨79,63,4,-3⟩,⟨78,68,2,-10⟩,⟨140,124,4,-8⟩,
   ⟨91,132,-11,-3⟩,⟨102,38,14,-27⟩,⟨72,72,0,-4⟩,⟨44,111,-19,-7⟩]

def sourceOdds (s : Sample) := shortcutOddCount s.joinClock (rowSource s.C)-1

private def Read (s : Sample) (a : Reading) : Prop :=
  T^[a.parentTime] s.B=1 ∧ T^[a.childTime] s.C=1 ∧
  signed a.childTime s.C-signed a.parentTime s.B=a.observed ∧
  ((s.joinClock-1:ℕ):ℤ)-2*(sourceOdds s:ℤ)=a.required ∧ a.observed≠a.required

private instance (s : Sample) (a : Reading) : Decidable (Read s a) := by unfold Read;infer_instance

set_option maxRecDepth 12000 in
private theorem measured : (samples.zip readings).all (fun x=>decide (Read x.1 x.2))=true := by decide +kernel

/-- None of the eight original anchors itself supports uniform ordinary
lower contact with the clock and odd-count differences of its source ray. -/
theorem original_no_uniform (s : Sample) (mem : s∈samples) :
    ¬Uniform s.B s.C (s.joinClock-1) (sourceOdds s) := by
  have orig : (samples.zip readings).map Prod.fst=samples := by decide +kernel
  have insideMap : s∈(samples.zip readings).map Prod.fst := by rw [orig];exact mem
  obtain ⟨⟨s',r⟩,inside,eqn⟩:=List.mem_map.mp insideMap
  change s'=s at eqn
  subst s'
  obtain ⟨parent,child,obs,need,fail⟩:=of_decide_eq_true (List.all_eq_true.mp measured _ inside)
  intro yes
  have eqn:=(criterion parent child).mp yes
  rw [obs,need] at eqn
  exact fail eqn

/-- The two fifteen-step templates have different original parity words. -/
inductive Branch
  | twelve | fifteenA | fifteenB | twentyTwo | thirtyOne | thirtySeven | ninetyFour
  deriving DecidableEq

def chart : Branch → Ray
  | .twelve => ⟨2646298,2478106,11,8,17⟩
  | .fifteenA => ⟨130710106,108802234,14,10,29⟩
  | .fifteenB => ⟨181090090,150738202,14,10,28⟩
  | .twentyTwo => ⟨157726231210,69157019674,21,15,14⟩
  | .thirtyOne => ⟨4016777566042,3710853532378,30,20,36⟩
  | .thirtySeven => ⟨1369218394491562,999456070839418,36,24,21⟩
  | .ninetyFour =>
    ⟨13334562761096253364138322003296712666673367152098199790294394397213076245466,
     3115251353341922568161046110733066924702884427074665204058855748369327276826,93,61,155⟩

private def originalIndex : Branch → ℕ
  | .twelve => 1 | .fifteenA => 0 | .fifteenB => 6 | .twentyTwo => 7
  | .thirtyOne => 3 | .thirtySeven => 2 | .ninetyFour => 5

def original (b : Branch) : Sample := samples[originalIndex b]'(by cases b <;> decide)

private def translation : Branch → ℕ
  | .twelve => 5 | .fifteenA => 46 | .fifteenB => 63 | .twentyTwo => 229
  | .thirtyOne => 24 | .thirtySeven => 101
  | .ninetyFour => 2184444446745147677753667626511869899816895602

/-- The new bases are literal translations on the original primitive
row-zero-compatible ray, retaining the entire original source word. -/
theorem primitive (b : Branch) : let f:=chart b;let s:=original b
    s∈samples ∧ f.delay+1=s.joinClock ∧ f.odds=shortcutOddCount s.joinClock (rowSource s.C) ∧
    f.b=s.B+16*3^(f.odds+1)*translation b ∧ f.c=s.C+9*2^(f.delay+4)*translation b ∧
    rowSource f.c ≡ rowSource s.C [MOD 2^(f.delay+1)] := by
  cases b <;> decide +kernel

def primitiveB (b : Branch) (v : ℕ) := (original b).B+2^4*(3^((chart b).odds+1)*v)
def primitiveC (b : Branch) (v : ℕ) := (original b).C+2^((chart b).delay+4)*(9*v)

def location (b : Branch) (v : ℕ) := translation b+2^((chart b).low-4)*v

theorem on_primitive (b : Branch) (v : ℕ) :
    (chart b).B v=primitiveB b (location b v) ∧ (chart b).C v=primitiveC b (location b v) := by
  let f:=chart b
  obtain ⟨_,_,_,hb,hc,_⟩:=primitive b
  have wide : 4≤f.low := by cases b <;> decide
  have p : 2^f.low=2^4*2^(f.low-4) := by rw [←pow_add];congr 1;omega
  have q : 2^(f.low+f.delay)=2^(f.delay+4)*2^(f.low-4) := by rw [←pow_add];congr 1;omega
  change f.b+f.bp*v=primitiveB b (location b v) ∧ f.c+f.cp*v=primitiveC b (location b v)
  change f.b=_ at hb;change f.c=_ at hc
  unfold Ray.bp Ray.cp primitiveB primitiveC location
  rw [p,q,hb,hc]
  change _=(original b).B+2^4*(3^(f.odds+1)*(translation b+2^(f.low-4)*v)) ∧
    _=(original b).C+2^(f.delay+4)*(9*(translation b+2^(f.low-4)*v))
  constructor <;> ring

def lowerForm : Branch → ℕ×ℕ
  | .twelve | .fifteenA | .fifteenB => (9,16)
  | .twentyTwo => (27,52)
  | .thirtyOne => (1,24)
  | .thirtySeven => (81,403)
  | .ninetyFour => (3^19,2324140963)

/-- The first common comparison clock eliminates the dyadic lag on the
whole primitive ray. The two fifteen-word variants and the twelve-word
share a lower equation; the remaining forms are genuinely different. -/
theorem after_four (b : Branch) (v : ℕ) :
    (lowerForm b).1*T^[(chart b).delay+4] (primitiveC b v)=
    T^[4] (primitiveB b v)+(lowerForm b).2 := by
  have seed : (lowerForm b).1*T^[(chart b).delay+4] (original b).C=
      T^[4] (original b).B+(lowerForm b).2 := by cases b <;> decide +kernel
  have gain : (lowerForm b).1*shortcutSlope ((chart b).delay+4) (original b).C*9=
      shortcutSlope 4 (original b).B*3^((chart b).odds+1) := by cases b <;> decide +kernel
  unfold primitiveC primitiveB
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow,Nat.mul_add,seed]
  calc
    _=T^[4] (original b).B+(lowerForm b).2+
      ((lowerForm b).1*shortcutSlope ((chart b).delay+4) (original b).C*9)*v := by ring
    _=_ := by rw [gain];ring

def longBase := (27*(chart .ninetyFour).b+2)/2^49

/-- On the long template, the two source trajectories literally reach
1+3^21*x and 1+x in the binary class used by the 106-step tail. -/
theorem long_heads (v : ℕ) : let f:=chart .ninetyFour;let x:=longBase+2^106*(3^65*v)
    2^49*x=27*f.B v+2 ∧ x ≡ 3942 [MOD 2^106] ∧
    T^[49] (f.B v)=1+3^21*x ∧ T^[142] (f.C v)=1+x := by
  let f:=chart .ninetyFour
  have parent : f.B v=f.b+2^49*(3^62*(2^106*v)) := by
    change f.b+(2^155*3^62)*v=_;ring
  have child : f.C v=f.c+2^142*(9*(2^106*v)) := by
    change f.c+(2^248*9)*v=_;ring
  have mass : 2^49*longBase=27*f.b+2 := by decide +kernel
  have residue : longBase ≡ 3942 [MOD 2^106] := by decide +kernel
  have lower : T^[49] f.b=1+3^21*longBase ∧ shortcutSlope 49 f.b=3^24 := by decide +kernel
  have upper : T^[142] f.c=1+longBase ∧ shortcutSlope 142 f.c=3^63 := by decide +kernel
  change 2^49*(longBase+2^106*(3^65*v))=27*f.B v+2 ∧ _ ∧ T^[49] (f.B v)=_ ∧ T^[142] (f.C v)=_
  rw [parent,child,shortcutIterate_add_pow,shortcutIterate_add_pow,lower.1,lower.2,upper.1,upper.2]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Nat.mul_add,mass];ring
  · change (longBase+2^106*(3^65*v))%2^106=3942%2^106
    rw [Nat.add_mul_mod_self_left];exact residue
  · ring
  · ring

/-- The terminating integer responsible for the long template's binary
connection. Both 106-step paths extend with the exact same slope. -/
theorem long_tail (v : ℕ) : T^[106] (1+3^21*(3942+2^106*v))=T^[106] (1+(3942+2^106*v)) := by
  have large : 1+3^21*(3942+2^106*v)=1+3^21*3942+2^106*(3^21*v) := by ring
  rw [large,show 1+(3942+2^106*v)=3943+2^106*v by omega,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show T^[106] (1+3^21*3942)=20 by decide +kernel,show T^[106] 3943=20 by decide +kernel,
    show shortcutSlope 106 (1+3^21*3942)=3^41 by decide +kernel,show shortcutSlope 106 3943=3^62 by decide +kernel]
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem long_checked : Certified (chart .ninetyFour) := by constructor <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem certified (b : Branch) : Certified (chart b) := by
  cases b <;> first | exact long_checked | (constructor <;> decide +kernel)

/-- The signed-clock criterion's uniform conclusion at every translated
seed follows directly from the balanced contact at its specified clocks. -/
theorem translated_uniform (b : Branch) : let f:=chart b
    Uniform f.b f.c f.delay (f.odds-1) := by
  apply OriginalTerminatingPairSlope.uniform_iff_aligned.mpr
  refine ⟨(chart b).low,(certified b).lower_hit,?_⟩
  cases b <;> decide +kernel

/-- Every displayed physical chart supports arbitrarily large genuine
row-zero parents and children in every additional ternary class. -/
theorem cofinal (b : Branch) (s r L : ℕ) :
    ∃ v>L, v ≡ r [MOD 3^s] ∧ Step (chart b) v := (certified b).cofinal s r L

/-- Refinement may prescribe the residue of the original primitive
parameter itself, since the binary stride acts invertibly modulo 3^s. -/
theorem primitive_cofinal (b : Branch) (s r L : ℕ) :
    ∃ v>L, location b v ≡ r [MOD 3^s] ∧ Step (chart b) v := by
  have cp : (3^s).Coprime (2^((chart b).low-4)) :=
    ((by decide : Nat.Coprime 3 2).pow_left s).pow_right _
  obtain ⟨z,_,addr⟩:=linear_class (p:=3^s) (a:=2^((chart b).low-4)) (b:=translation b) (t:=r)
    (by positivity) cp
  obtain ⟨v,large,near,step⟩:=cofinal b s z L
  exact ⟨v,large,(addr v).mpr near,step⟩

def firstWitness : Branch → ℕ
  | .twelve => 3 | .fifteenA | .fifteenB | .twentyTwo | .thirtyOne => 0
  | .thirtySeven => 32 | .ninetyFour => 4

set_option maxRecDepth 12000 in
theorem actual (b : Branch) : Step (chart b) (firstWitness b) := by
  apply (certified b).at_source
  cases b <;> decide +kernel

private theorem affordable {f : Ray} (base : 196609*T^[f.low] f.b<f.c)
    (slope : 196609*(shortcutSlope f.low f.b*3^(f.odds+1))≤f.cp) (v : ℕ) :
    196609*T^[f.low] (f.B v)<f.C v := by
  have form : f.B v=f.b+2^f.low*(3^(f.odds+1)*v) := by unfold Ray.B Ray.bp;ring
  rw [form,shortcutIterate_add_pow]
  change 196609*(_+_)<f.c+f.cp*v
  rw [Nat.mul_add]
  apply Nat.add_lt_add_of_lt_of_le base
  calc
    _=(196609*(shortcutSlope f.low f.b*3^(f.odds+1)))*v := by ring
    _≤_ := Nat.mul_le_mul_right _ slope

/-- Both lower arms of the ninety-four-step source template meet at 155
and 248 ticks, and their common value fits inside the child's own wallet. -/
theorem long_paid (v : ℕ) : let f:=chart .ninetyFour
    T^[155] (f.B v)=T^[248] (f.C v) ∧ 196609*T^[155] (f.B v)<f.C v :=
  ⟨(certified .ninetyFour).lower v,affordable (f:=chart .ninetyFour) (by decide +kernel) (by decide +kernel) v⟩

#print axioms original_no_uniform
#print axioms primitive
#print axioms translated_uniform
#print axioms cofinal
#print axioms actual
#print axioms long_paid
end CollatzConjecture.OriginalRowZeroDistinctDefects
