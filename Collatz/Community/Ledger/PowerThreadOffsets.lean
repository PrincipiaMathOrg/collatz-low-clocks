import Collatz.Community.Ledger.PowerThreadPair

/-!
# A displacement of four at a broader three-adic address

The lower and upper labels of a physical caller need not be in the same
component of a single affine comparison graph. Six genuine JointInterior
gates join U−4 to U at the same caller. The four remaining shortcut steps
are uniform on the whole class where 16 divides U.
-/
namespace CollatzConjecture.PowerThreadOffsets
open Function
open ThreeLowPairRank (Q)
open Row314CommonRank (Below parent)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Source rank Purchased)
open ThreeHeightSixGateCertificates (Form value Avoids endpoint upper)
open Row314FootInterior (Receipt)
open Row314JointInterior (Donors PathData b124416_6322 b4608_1202)
open AffineHelperChain (Hop chainOK chain_sound)
open PowerThreadPair (Marked price along)
open private mod_val avoids_at endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 500

variable {P : ℕ → Prop} {b x y : Form} {n t : ℕ}

/-- Price obligations refer to the actual buyer and the original book. -/
structure Ticket where
  hop : Hop
  gate : Form
  valid : ∀ c, c%gate.slope=gate.constant%gate.slope → Donors c

def ticket {rs : List Receipt} (path : PathData rs)
    (i : ℕ) (mem : i< rs.length) (h : Hop) : Ticket :=
  ⟨h,(rs[i]'mem).gate.form,fun _ e => ⟨rs,path,_,List.getElem_mem ..,e⟩⟩

def Fits (b : Form) (r : Ticket) :=
  r.hop.Valid ∧ r.hop.form.constant%2304=2098 ∧ r.hop.form.slope%2304=0 ∧
  Avoids r.hop.form.constant r.hop.form.slope 9437184 6010930 ∧
  r.hop.form.constant%r.gate.slope=r.gate.constant%r.gate.slope ∧
  r.hop.form.slope%r.gate.slope=0 ∧
  r.hop.form.constant<2^30*b.constant ∧ r.hop.form.slope≤2^30*b.slope

instance (b : Form) (r : Ticket) : Decidable (Fits b r) := by unfold Fits;infer_instance

def Route (b x y : Form) (rs : List Ticket) :=
  (rs.all fun r => decide (Fits b r))=true ∧ chainOK x (rs.map Ticket.hop) y=true

instance (b x y : Form) (rs : List Ticket) : Decidable (Route b x y rs) := by
  unfold Route;infer_instance

theorem charge {r : Ticket} (fit : Fits b r)
    (one : value b n%576=82) (off : ¬Marked (value b n)) :
    0< value r.hop.form n ∧ value r.hop.form n%9=1 ∧ old (value r.hop.form n)< old (value b n) := by
  obtain ⟨ok,lo,flat,safe,address,step,lt,le⟩:=fit
  have five:=mod_val _ n _ _ lo flat
  have good:=r.valid _ (mod_val _ n _ _ address step)
  have small : value r.hop.form n<2^30*value b n := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right n le)
  exact ⟨ok.1.trans_le (Nat.le_add_right ..),by omega,
    price off one five good (avoids_at safe n) small⟩

theorem use_route (inv : ∀ z, P z ↔ P (shortcutStep z))
    {rs : List Ticket} (cert : Route b x y rs)
    (one : value b n%576=82) (off : ¬Marked (value b n))
    (hyp : Below old P (value b n)) : P (value x n) ↔ P (value y n) := by
  have each : ∀ r∈rs, Fits b r :=
    fun r h => of_decide_eq_true (List.all_eq_true.mp cert.1 r h)
  refine chain_sound inv n _ _ _ ?_ cert.2 ?_
  · apply List.all_eq_true.mpr
    intro h hm
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hm
    exact decide_eq_true (each r hr).1
  intro h hm
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hm
  obtain ⟨p,q,lt⟩:=charge (each r hr) one off
  exact hyp _ p q lt

def B : Form := ⟨3512105790603346,20542695432781824⟩
def U : Form := ⟨316803749374880,1853020188851841⟩
def L : Form := ⟨2851233744373904,16677181699666569⟩
def D : Form := ⟨316803749374876,1853020188851841⟩

def book : List Ticket := [
  ticket .b124416_6322Path 0 (by decide) ⟨⟨2724856443199556132914,15937986879685052596224⟩,false,69,69⟩,
  ticket .b124416_6322Path 5 (by decide) ⟨⟨24523707988796005195570,143441881917165473366016⟩,true,69,69⟩,
  ticket .b124416_6322Path 4 (by decide) ⟨⟨32698277318394673594930,191255842556220631154688⟩,false,71,71⟩,
  ticket .b124416_6322Path 15 (by decide) ⟨⟨21798851545596449060146,127503895037480420769792⟩,false,72,72⟩,
  ticket .b4608_1202Path 2 (by decide) ⟨⟨588568991731104814539058,3442605166011971360784384⟩,true,72,72⟩,
  ticket .b4608_1202Path 21 (by decide) ⟨⟨3720337330448465000543026,21760664753063325144711168⟩,true,81,81⟩]

theorem six : Route B D U book := by decide +kernel

theorem labels : endpoint B 32=L ∧ endpoint (upper B) 32=U := by decide +kernel

theorem one (n : ℕ) : value B n%576=82 := by unfold value B;dsimp;omega

theorem free (n : ℕ) : ¬Marked (value B n) :=
  PowerThreadMask.unmarked Extra (by unfold value B;dsimp;omega)

theorem move (inv : ∀ z, P z ↔ P (shortcutStep z))
    (hyp : Below old P (value B n)) : P (value U n-4) ↔ P (value U n) := by
  rw [show value U n-4=value D n by unfold U D value;dsimp;omega]
  exact use_route inv six (one n) (free n) hyp

theorem both (n : ℕ) : shortcutStep^[32] (value B n)=value L n ∧
    shortcutStep^[32] (9*value B n-1)=value U n := by
  constructor
  · rw [endpoint_value B 32 n (by decide),labels.1]
  rw [←upper_value B n (by decide),endpoint_value (upper B) 32 n (by decide),labels.2]

theorem four (m : ℕ) :
    shortcutStep^[4] (12+16*m)=shortcutStep^[4] (128+144*m) := by
  rw [show 144*m=2^4*(9*m) by ring,show (16:ℕ)=2^4 by decide,
    shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[4] 12=8 by decide +kernel,
    show shortcutStep^[4] 128=8 by decide +kernel,
    show shortcutSlope 4 12=9 by decide +kernel,
    show shortcutSlope 4 128=1 by decide +kernel,one_mul]

theorem contact (t : ℕ) :
    shortcutStep^[4] (value L (16*t))=shortcutStep^[4] (value U (16*t)-4) := by
  let m:=19800234335929+1853020188851841*t
  rw [show value L (16*t)=128+144*m by unfold L value m;dsimp;omega,
      show value U (16*t)-4=12+16*m by unfold U value m;dsimp;omega]
  exact (four m).symm

theorem literal (t : ℕ) :
    Row314CertifiedBudgetRank.Supports old (value B (16*t)) (old (value B (16*t))) := by
  intro P inv hyp
  have low : P (value B (16*t)) ↔ P (value U (16*t)-4) := by
    rw [along inv 32 (value B (16*t)),(both _).1,along inv 4 (value L (16*t)),
      contact,←along inv 4 (value U (16*t)-4)]
  have hi : P (9*value B (16*t)-1) ↔ P (value U (16*t)) := by
    rw [along inv 32 (9*value B (16*t)-1),(both _).2]
  exact low.trans ((move inv hyp).trans hi.symm)

theorem paid (t : ℕ) :
    Row314CertifiedBudgetRank.Supports previous (value B (16*t)) (previous (value B (16*t))) :=
  fun P inv => (Row314PrepaidRank.step_iff inv _).mp (literal t P inv)

theorem entire (t : ℕ) (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    Below rank P (value B (16*t)) → Q P (value B (16*t)) :=
  (Row314CertifiedBudgetRank.step_iff (W:=previous) (M:=fun c => ¬Row314ResidualBuyerRank.Live c)
    inv _).mp (paid t P inv)

theorem embeds (v : ℕ) : PowerThreadPair.ray v=value B (6+9*v) ∧
    PowerThreadPair.upper v=value U (6+9*v) := by
  unfold PowerThreadPair.ray PowerThreadPair.upper value B U
  dsimp
  constructor <;> omega

theorem original {v : ℕ} (res : v%16=10) (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    Below rank P (PowerThreadPair.ray v) → Q P (PowerThreadPair.ray v) := by
  rw [(embeds v).1,show 6+9*v=16*(6+9*(v/16)) by omega]
  exact entire _ inv

def Cut (b : ℕ) := ∃ t, b=value B (16*t)

theorem prior {b : ℕ} (h : PowerThreadPair.Cut b) : Cut b := by
  obtain ⟨v,e,r⟩:=h
  refine ⟨6+9*(v/16),?_⟩
  rw [e,(embeds v).1,show 6+9*v=16*(6+9*(v/16)) by omega]

theorem exact_old (t : ℕ) :
    PowerThreadPair.Cut (value B (16*t)) ↔ t%288=6 := by
  constructor
  · rintro ⟨v,e,r⟩
    rw [(embeds v).1] at e
    have s : 16*t=6+9*v := by
      unfold value at e
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0< B.slope) (Nat.add_left_cancel e)
    omega
  intro r
  refine ⟨10+512*(t/288),?_,by omega⟩
  rw [(embeds _).1]
  have q : 16*t=6+9*(10+512*(t/288)) := by omega
  rw [q]

open Row314Ray40Expanded (caller)
def Remaining (P : ℕ → Prop) :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h=value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    ¬Cut (parent h) → Below rank P (parent h) → Q P (parent h)

theorem remaining (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    PowerThreadPair.Remaining P ↔ Remaining P := by
  constructor
  · intro f h a b c no
    exact f h a b c (fun g => no (prior g))
  intro f h a b c _
  by_cases hit : Cut (parent h)
  · obtain ⟨t,e⟩:=hit
    rw [e]
    exact entire t inv
  exact f h a b c hit

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  PowerThreadPair.open_steps_iff.trans (remaining invariant)

#print axioms charge
#print axioms use_route
#print axioms six
#print axioms labels
#print axioms one
#print axioms free
#print axioms move
#print axioms both
#print axioms four
#print axioms contact
#print axioms literal
#print axioms paid
#print axioms entire
#print axioms embeds
#print axioms original
#print axioms prior
#print axioms exact_old
#print axioms remaining
#print axioms open_steps_iff
end CollatzConjecture.PowerThreadOffsets
