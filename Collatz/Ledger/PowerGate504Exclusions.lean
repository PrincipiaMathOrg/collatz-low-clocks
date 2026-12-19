import Collatz.Ledger.PowerGate504Terminals

/-!
# Floor cases at original prices

Use the actual side-gate sizes for the H exception to Residual.
-/
namespace CollatzConjecture.PowerGate504Exclusions
open PowerGate504Price (Inv)
open Row314BatchRetainedShield (stock K)
open Row314PrepaidFrontier (old)
open Row314CommonRank (Below parent)
open ThreeRow224Closed (scale)
open private H from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 4096
variable {P : ℕ → Prop} {b h : ℕ}

namespace Eight
open private Form Gate Form.mk Form.constant Form.slope Gate.mk Gate.form Gate.clocks Gate.backwards
  Q value endpoint upper connects Gate.entry Gate.exit selected_gate_iff meeting_label
  selected sideGates
  from Collatz.Community.Ledger.Row314NonseedQuarterTransfer
open private focus parameter side_fee child_agreement before after others smaller
  from Collatz.Community.Ledger.Row314MiddleFloorEightAnchor

def saves (g : Gate) := decide
  (17*Form.constant (Gate.form g)<Form.constant (Gate.form focus) ∧
   17*Form.slope (Gate.form g)≤Form.slope (Gate.form focus))

theorem checked : others.all saves=true := by decide +kernel

theorem times (g : Gate) (mem : g∈others) (t : ℕ) :
    17*value (Gate.form g) t < value (Gate.form focus) t := by
  obtain ⟨x,y⟩:=of_decide_eq_true (List.all_eq_true.mp checked g mem)
  unfold value
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le x (Nat.mul_le_mul_right _ y)

/-- The full old-rank buyer pays H even if its stock price exceeds the caller's
by a factor up to seventeen. Only the original fourteen side calls are needed. -/
theorem pay (inv : Inv P) (below : Below old P b) (exception : H h)
    (lim : K*parent h≤17*old b) : ThreeLowPairRank.Q P (parent h) := by
  classical
  obtain ⟨j,e⟩:=exception
  rw [e] at lim ⊢
  let l := 29990+131072*j
  let t := parameter l
  have geq : value (Gate.form focus) t=8683214126995215154+398899581594900627456*l := by
    dsimp [t,parameter,value,focus]
    ring
  change Q P (8683214126995215154+398899581594900627456*l)
  change K*(8683214126995215154+398899581594900627456*l) ≤ 17*old b at lim
  rw [←geq] at lim ⊢
  have buy (d : Gate) (mem : d∈others) : Q P (value (Gate.form d) t) := by
    have sm := smaller mem t
    have ds : d∈sideGates := by
      rcases List.mem_append.mp mem with left | right
      · exact List.mem_of_mem_take left
      · exact List.mem_of_mem_drop right
    let x:=value (Gate.form d) t
    have low : stock x≤x :=
      (Row314MiddleRaise.weight_le Row314MiddleFootprints.Allowed scale x).trans_eq
        (side_fee ds l scale)
    have charge : old x≤K*x := by
      by_cases m : PowerThreadPair.Marked x
      · rw [show old x=x from Row314CostlyTerminalLift.at_discount m]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      rw [show old x=K*stock x from Row314CostlyTerminalLift.at_retained m]
      exact Nat.mul_le_mul_left K low
    apply below _ sm.1 sm.2.1
    apply charge.trans_lt
    have ltt := (Nat.mul_lt_mul_of_pos_left (times d mem t) (show 0<K from Nat.succ_pos _)).trans_le lim
    rw [Nat.mul_left_comm] at ltt
    exact lt_of_mul_lt_mul_left ltt (Nat.zero_le _)
  have anchor : Q P (value (Gate.form selected) t) := by
    have eq : value (Gate.form selected) t=19168884946+880602513408*(29990+131072*j) := by
      dsimp [value,selected,t,parameter,l]
      ring
    rw [eq]
    exact child_agreement inv j
  have split := selected_gate_iff inv (f:=Form.mk 25856146 11943936)
    (clock:=14) (before:=before) (after:=after) (selected:=focus)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t
    (fun d mem => by
      rcases List.mem_cons.mp mem with eq | rest
      · subst d; exact anchor
      · exact buy d (List.mem_append_left _ rest))
    (fun d mem => buy d (List.mem_append_right _ mem))
  apply split.mp
  have src : value (Form.mk 25856146 11943936 : Form) t=
      14750664850+19327352832*(1+81*l) := by
    dsimp [value,t,parameter]
    ring
  rw [src]
  exact meeting_label inv 31 _ _ (Row314DirectQuarterMeetings.ray4_subfamily_meet (1+81*l))

end Eight


open ThreeHeightSixGateCertificates (Form value Gate)
open Row314FootRank (CompanionBook Foot)
open Row314DirectChainPriceTable (batch)
open AffineHelperChain (Chain)
open Row314OwnerFloorDiscount (Floor)

def apart (f g : Form) : Bool :=
  let m:=Nat.gcd f.slope g.slope
  decide (f.constant%m≠g.constant%m)

theorem mod_at (f : Form) (z : ℕ) : value f z%f.slope=f.constant%f.slope := by
  simp [value,Nat.add_mod]

theorem disjoint {f g : Form} {x : ℕ} (test : apart f g=true)
    (a : x%f.slope=f.constant%f.slope) (b : x%g.slope=g.constant%g.slope) : False := by
  let m:=Nat.gcd f.slope g.slope
  have am:=congrArg (fun v => v%m) a
  have bm:=congrArg (fun v => v%m) b
  simp only [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _),m] at am
  simp only [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _),m] at bm
  exact (of_decide_eq_true test) (am.symm.trans bm)

def image : Form := ⟨82+288*1007,288*1728⟩

def base : ℕ := 3439853568
def four : List ℕ := [2110681890,2741056290,2749018914,3031692066]

def broad (c : Chain) := apart image c.caller &&
  decide (82944∣c.caller.slope ∧ base∣c.caller.slope ∧
    (c.caller.constant%82944=36658 → (16*c.caller.constant+2)%base∈four))

theorem check : batch.all broad=true := by decide +kernel

theorem marked {c : Chain} {z t : ℕ} (mem : c∈batch)
    (eq : value c.caller z=parent (127+288*t)) :
    (9*parent (226+512*t))%base∈four := by
  have ok:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp check c mem)
  obtain ⟨low,high,hit⟩:=of_decide_eq_true ok.2
  have cl : c.caller.constant%82944=36658 := by
    have rr:=congrArg (fun v => v%82944) (mod_at c.caller z)
    simp only [Nat.mod_mod_of_dvd _ low,eq] at rr
    unfold parent at rr
    omega
  have e : 9*parent (226+512*t)=16*value c.caller z+2 := by
    rw [eq]
    unfold parent
    ring
  obtain ⟨a,ha⟩:=high
  have big : 16*value c.caller z+2=16*c.caller.constant+2+base*(16*a*z) := by
    unfold value
    rw [ha]
    ring
  rw [e,big,Nat.add_mul_mod_self_left]
  exact hit cl

def lift9 (f : Form) : Form := ⟨9*f.constant,9*f.slope⟩
def clear (g : Gate) := four.all (fun a => apart (lift9 g.form) ⟨a,base⟩)

theorem clear_sound {x : ℕ} {g : Gate} (test : clear g=true)
    (eq : x%g.form.slope=g.form.constant%g.form.slope)
    (cl : 9*x%base∈four) : False := by
  have ht:=List.all_eq_true.mp test _ cl
  apply disjoint (x:=9*x) ht
  · exact (show (9*x)%(9*g.form.slope)=(9*g.form.constant)%(9*g.form.slope) by
      rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,eq])
  dsimp
  rw [Nat.mod_mod]


theorem all_clear {gs : List Gate} (tag : CompanionBook gs) : gs.all clear=true := by
  cases tag <;> decide +kernel

theorem not_legacy {c : Chain} {z t : ℕ} (mem : c∈batch)
    (eq : value c.caller z=parent (127+288*t)) (known : Foot (parent (226+512*t))) : False := by
  obtain ⟨gs,tag,g,hg,e⟩:=known
  exact clear_sound (List.all_eq_true.mp (all_clear tag) g hg) e (marked mem eq)


open Row314JointCheap (Known ExtraCheap)
open Row314JointInterior (PathData)
open Row314FootInterior (Receipt)
open Row314LocalizedFootprints (LowDonors)

def off (f : Form) : Bool := batch.all (fun c => apart f c.caller)

theorem paired {gs : List Gate} (tag : Known gs) :
    (gs.all fun g => off g.form)=true := by
  cases tag <;> decide +kernel

theorem joint {rs : List Receipt} (tag : PathData rs) :
    (rs.all fun r => off r.gate.form)=true := by
  cases tag <;> decide +kernel

theorem cheap {c : Chain} {z : ℕ} (mem : c∈batch)
    (low : ExtraCheap (value c.caller z)) : False := by
  obtain ⟨gs,tag,g,hg,e⟩:=low
  have ht : off g.form=true:=List.all_eq_true.mp (paired tag) g hg
  exact disjoint (List.all_eq_true.mp ht c mem) e (mod_at c.caller z)

theorem donor {c : Chain} {z : ℕ} (mem : c∈batch)
    (low : LowDonors (value c.caller z)) : False := by
  rcases low with p|j|d|v
  · exact cheap mem (Row314FootCallerCheap.called_in_original p)
  · obtain ⟨rs,tag,r,hr,e⟩:=j
    have ht : off r.gate.form=true:=List.all_eq_true.mp (joint tag) r hr
    exact disjoint (List.all_eq_true.mp ht c mem) e (mod_at c.caller z)
  · exact cheap mem (Row314DirectSupport.subset_cheap d)
  exact cheap mem (Row314VirtualLocalRays.donors_are_extraCheap v)


theorem no_batch (low : Floor (parent h)) : ¬Row314BatchPointed.BatchCovered h := by
  rintro ⟨c,mem,z,owner⟩
  rw [owner] at low
  rcases low with a|⟨t,e,f⟩|⟨t,e,_⟩
  · exact donor mem a
  · exact not_legacy mem e f
  have id : value c.caller z=value image t := by
    rw [e]
    unfold Row314StratifiedPrice.parent image value
    dsimp
    ring
  have guard:=(Bool.and_eq_true_iff.mp (List.all_eq_true.mp check c mem)).1
  exact disjoint guard (show value c.caller z%image.slope=image.constant%image.slope
    from id.symm ▸ mod_at image t) (mod_at c.caller z)

#print axioms Eight.checked
#print axioms Eight.times
#print axioms Eight.pay
#print axioms mod_at
#print axioms disjoint
#print axioms check
#print axioms marked
#print axioms clear_sound
#print axioms all_clear
#print axioms not_legacy
#print axioms paired
#print axioms joint
#print axioms cheap
#print axioms donor
#print axioms no_batch
end CollatzConjecture.PowerGate504Exclusions
