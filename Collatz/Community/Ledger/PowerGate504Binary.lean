import Collatz.Community.Ledger.PowerGate504Price
import Collatz.Community.Ledger.PowerGate504Paths
import Collatz.Community.Ledger.Row314CommonSparse

/-!
# Paying large terminal calls by an orbit identity

The check follows only those rebased references whose certified upper
bound can exceed the new price. The other branches use the original
proved bound. A primitive beyond the budget must pass both 50-clock
endpoint checks at its actual affine parameter.
-/
namespace CollatzConjecture.PowerGate504Terminals
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header header_bound)
open Row314GradedTerminalAudit (bounds_safe)
open Row314CommonRank (Guard Below parent)
open Row314BatchRetainedShield (stock K)
open Row314PrepaidFrontier (old)
open Row314OwnerFloorDiscount (Floor floor_mark)
open Row314CompFiveLocate (pick_spec)
open PowerThreadTernary (sub sub_value)
open PowerGate504Price (Inv)
open ThreeLowPairRank (Q)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Residual Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 95000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 4096

def rate : ℕ := 3247693308897526860517767135281905017862060243794656480922963349636025256982582267412432654696448

theorem gain : 303*rate < K ∧ K < 304*rate := by decide +kernel

def fits (r f : Form) (w : ℕ) : Bool :=
  decide (w*f.constant ≤ rate*r.constant ∧ w*f.slope ≤ rate*r.slope)

def fast (f : Form) : Bool :=
  decide (0<f.constant ∧ 2^50∣f.slope ∧ endpoint f 50=endpoint (upper f) 50)

def rebase (w : Form) (d : Claim) (e : Edge) : Form :=
  sub ⟨offset d.form e.gate.form,stride d.form e.gate.form⟩ w

def checkChild (go : ℕ → Form → Bool) (w : Form) (d : Claim) (e : Edge) (j : ℕ) : Bool :=
  match header j with
  | none => true
  | some x => if x.form=d.form then go j (rebase w d e) else true

def checkEdge (go : ℕ → Form → Bool) (r w : Form) (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => let f:=sub e.gate.form w; fits r f 1 || fast f
  | some k =>
    match (n.claims header)[k]? with
    | none => false
    | some d => n.deps.all (checkChild go w d e)

def check (r : Form) : ℕ → ℕ → Form → Bool
  | 0, _, _ => false
  | fuel+1, i, w =>
    match header i with
    | none => false
    | some d =>
      if fits r (sub d.form w) d.fee then true else
      match book.get i with
      | none => false
      | some n => n.edges.all (checkEdge (check r fuel) r w n)

def root : Form := ⟨3522610,26873856⟩
def unit : Form := ⟨0,1⟩

theorem checked : check root 20 4854 unit=true := by decide +kernel

variable {P : ℕ → Prop} {r f w : Form} {z u i k c : ℕ}

theorem within {v : ℕ} (ok : fits r f v=true) (z : ℕ) :
    v*value f z ≤ rate*value r z := by
  obtain ⟨a,b⟩:=of_decide_eq_true ok
  unfold value
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc v,←Nat.mul_assoc rate]
  exact Nat.add_le_add a (Nat.mul_le_mul_right _ b)

theorem shortcut (ok : fast f=true) (inv : Inv P) (z : ℕ) : Q P (value f z) := by
  obtain ⟨pos,dvd,e⟩:=of_decide_eq_true ok
  obtain ⟨l,h⟩:=endpoints_labels inv (k:=z) pos dvd
  rw [e] at l
  exact l.trans h.symm

theorem sound (inv : Inv P) (used : Used i u c) (atZ : u=value w z)
    (data : check r k i w=true) : c≤rate*value r z ∨ Q P c := by
  induction k generalizing i u c w with
  | zero => simp [check] at data
  | succ k ih =>
    rw [check] at data
    cases hd:header i with
    | none => simp [hd] at data
    | some d =>
      simp only [hd] at data
      by_cases fit : fits r (sub d.form w) d.fee=true
      · have b:=(Row314ActualTerminalBounds.bounds bounds_safe used hd).2.1
        have p:=within fit z
        rw [sub_value,←atZ] at p
        exact .inl (b.trans p)
      rw [ite_eq_right fit] at data
      cases used with
      | @primitive i u m e hit mem bare =>
        simp only [hit] at data
        have result:=List.all_eq_true.mp data e mem
        simp only [checkEdge,bare] at result
        rw [atZ,←sub_value]
        rcases Bool.or_eq_true_iff.mp result with ok|quick
        · exact .inl (by simpa only [one_mul] using within ok z)
        exact .inr (shortcut quick inv z)
      | @via i u m e t dst j c hit mem ref dep member index below =>
        simp only [hit] at data
        have result:=List.all_eq_true.mp data e mem
        simp only [checkEdge,ref,dep] at result
        have child:=List.all_eq_true.mp result j member
        simp only [checkChild,index,ite_true] at child
        apply ih below _ child
        rw [rebase,sub_value,←atZ]
        rfl

def ordinary (i : ℕ) : Bool :=
  match header i with
  | none => true
  | some d => decide (i=4854 ∨ d.fee≤rate)

set_option maxHeartbeats 200000000 in
theorem table : ((List.range 77).all fun j =>
    (List.range 64).all fun k => ordinary (64*j+k))=true := by decide +kernel

theorem standard {e : Claim} (hit : header i=some e) (small : i≠4854) : e.fee≤rate := by
  have size:=header_bound hit
  have block:=List.all_eq_true.mp table (i/64) (List.mem_range.mpr (by omega))
  have row:=List.all_eq_true.mp block (i%64) (List.mem_range.mpr (by omega))
  change ordinary (64*(i/64)+i%64)=true at row
  rw [Nat.div_add_mod,ordinary,hit] at row
  exact (of_decide_eq_true row : i=4854 ∨ e.fee≤rate).resolve_left small

theorem at_worst : (header 4854).map Claim.form = some root := by decide +kernel

/-- The same absolute bound is valid at every parameter of every claim. -/
theorem uniform {d : Claim} (inv : Inv P) (hit : header i=some d) (used : Used i u c) :
    c≤rate*value d.form u ∨ Q P c := by
  by_cases h : i=4854
  · subst i
    have eq:=at_worst
    rw [hit] at eq
    have e : d.form=root := Option.some.inj eq
    rw [e]
    exact sound (z:=u) inv used (by simp [unit,value]) checked
  exact .inl ((Row314ActualTerminalBounds.bounds bounds_safe used hit).2.1.trans
    (Nat.mul_le_mul_right _ (standard hit h)))

theorem floor_cash {h b : ℕ} (inv : Inv P) (lo : Below old P b)
    (gd : Guard h) (res : Residual h) (five : h%8=7) (floor : Floor (parent h))
    (size : rate*parent h < old b) : Q P (parent h) := by
  classical
  obtain ⟨w,picked,hit,physical,_⟩ := pick_spec (h/8)
  have eq : value w.claim.form w.parameter=parent h :=
    physical.trans (Row314OwnTwoLift.compFive_parent five).symm
  have paid := Row314CompFiveGraph.pay inv hit w.parameter (fun c used row safe _ => by
    rcases uniform inv hit used with bound|quick
    · have marked : PowerThreadPair.Marked c :=
        floor_mark (extra:=Extra) gd res five floor picked used
      have cheap : old c=c := Row314CostlyTerminalLift.at_discount marked
      rw [eq] at bound
      exact lo c (by omega) (by omega) (by rw [cheap];exact bound.trans_lt size)
    exact quick)
  simpa only [eq,Q] using paid

theorem factor {h b : ℕ} (inv : Inv P) (lo : Below old P b)
    (gd : Guard h) (res : Residual h) (five : h%8=7) (floor : Floor (parent h))
    (size : K*parent h ≤ 303*old b) : Q P (parent h) := by
  apply floor_cash inv lo gd res five floor
  have lim:=(Nat.mul_lt_mul_of_pos_right gain.1 (show 0<parent h by unfold parent;omega)).trans_le size
  rw [Nat.mul_assoc] at lim
  exact lt_of_mul_lt_mul_left lim (Nat.zero_le _)

#print axioms gain
#print axioms checked
#print axioms within
#print axioms shortcut
#print axioms sound
#print axioms table
#print axioms standard
#print axioms at_worst
#print axioms uniform
#print axioms floor_cash
#print axioms factor
end CollatzConjecture.PowerGate504Terminals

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

/-!
# Physical restrictions on a least orbit match of a Gate 504 comparison

The stock classification applies at the original rank. The interval
exclusion of small physical buyers requires the common sparse rank.
-/
namespace CollatzConjecture.PowerGate504Sparse
open PowerGate504Price (Block Pair Same X Y Inv target first_cost)
open PowerGate504Demand (D G)
open Row314BatchRetainedShield (stock K)
open Row314PrepaidFrontier (old)
open Row314CommonRank (Below Guard parent)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeRow224Closed (scale)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix protected_five_iff)
open Row314OwnThreeFourFive (Raised)
open Row314OwnOneFullGradeTable (grade)
open Row314OwnerFloorDiscount (Floor)
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private floor_old from Collatz.Community.Ledger.ThreeRow224Price
open ThreeHeightSixGateCertificates (value)
set_option maxHeartbeats 65000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 4096

variable {a b c h n u : ℕ} {P : ℕ → Prop}

theorem prior (c : ℕ) : c≤ThreeRow303Closed.weight c := by
  by_cases bottom : TriplingNineStackedThree.Bottom c
  · exact floor_old bottom
  have base : c≤TriplingNineStackedThree.rank c := by
    unfold TriplingNineStackedThree.rank
    split
    · apply Nat.le_mul_of_pos_left
      unfold TriplingNineStackedThree.weight
      split <;> decide
    exact (Nat.le_mul_of_pos_left c (by decide : 0<152)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<TriplingNineStackedThree.weight 5))
  have fac : 0<ThreeLowPairRank.factor ThreeRow303Closed.budget c := by
    unfold ThreeLowPairRank.factor
    split_ifs <;> decide
  change c≤ThreeLowPairRank.factor ThreeRow303Closed.budget c * ThreeHeightSixRank.W c
  rw [off_price c bottom]
  exact (base.trans (Nat.le_mul_of_pos_left _ (by decide +kernel : 0<cap))).trans
    (Nat.le_mul_of_pos_left _ fac)

theorem off (outside : ¬(Live c ∧ c%288=82)) : 2^65*c ≤ stock c := by
  classical
  change _ ≤ ThreeRow314Price.weight scale fee (Row314TariffBottom.ceiling Row314FootRank.high) c
  rw [ThreeRow314Price.at_protected outside]
  apply Nat.mul_le_mul (by decide +kernel)
  unfold Row224FourHeights.weight ThreeRow224Price.W
  split
  · exact Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<scale) _)
  exact (prior c).trans (Nat.le_mul_of_pos_left _ (by decide : 0<scale^4))

theorem owner (l : Live c) (r : c%288=82) : ∃ h, c=parent h ∧ Guard h := by
  rcases l.1 with ⟨k,e,_⟩|⟨i,e,_⟩|⟨h,e,g⟩
  · omega
  · omega
  refine ⟨h,e,?_⟩
  rw [e] at g
  exact g

theorem branch (g : Guard h) :
    parent h%576=82 ∨ parent h%4608=946 ∨ Raised (parent h) ∨ parent h%2304=2098 := by
  have own : ¬(64 ∣ 46+162*h) := fun f => g (.inl f)
  have comp : ¬(128 ∣ 56+216*h) := fun f => g (.inr (.inl f))
  have pos : h%2=0 ∨ h%16=3 ∨ h%8=5 ∨ h%16=1 ∨ h%32=9 ∨ h%8=7 := by
    by_cases skip : h%16=11
    · exact (comp (by omega)).elim
    by_cases skip : h%32=25
    · exact (own (by omega)).elim
    omega
  unfold Raised parent
  rcases pos with x|x|x|x|x|x <;> omega

theorem on_one (one : c%576=82) (lt : fee c<2^65) : Shield c ∧ fee c=2^30 := by
  delta fee at lt ⊢
  rw [Row314TwoFamilyPrice.off_six grade (by omega)] at lt ⊢
  by_cases held : Shield c
  · exact ⟨held,Row314FlexiblePrice.at_low grade one held⟩
  rw [Row314FlexiblePrice.at_grade grade one held] at lt
  have high:=Row314FootRank.factor_mono (a:=1)
    (Row314OwnOneFullGradeTable.positive (Row314FootRank.idx c))
  exact False.elim ((Nat.not_lt_of_ge (show 2^65 ≤ Row314FootRank.factor 1 by decide)) (high.trans_lt lt))

theorem on_six (six : c%4608=946) : 2^65 ≤ fee c := by
  by_cases called : CheapSix c
  · delta fee;rw [Row314TwoFamilyPrice.low_six grade six called];decide
  delta fee;rw [Row314TwoFamilyPrice.high_six grade six called];decide

theorem on_high (up : Raised c) : 2^65 ≤ fee c := by
  have dis:=up
  unfold Raised at dis
  delta fee;rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega),
    Row314StratifiedPrice.at_protected grade up,Row314FootRank.price,ite_eq_left up]
  have hp : 0<Row314CompSixRank.price c := by
    unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
    split_ifs <;> decide
  exact (by decide : 2^65 ≤ Row314FootRank.high).trans (Nat.le_mul_of_pos_right _ hp)

theorem on_five (five : c%2304=2098) (safe : ¬Raised c) (lt : fee c<2^65) :
    Floor c ∧ fee c=1 := by
  delta fee at lt ⊢
  rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)] at lt ⊢
  unfold Row314StratifiedPrice.price at lt ⊢
  rw [ite_eq_left ⟨five,safe⟩] at lt ⊢
  split at lt
  · exact (lt.not_ge (by decide)).elim
  next keep =>
    rw [ite_eq_right keep]
    split at lt
    next f => exact ⟨f,ite_eq_left f⟩
    split at lt <;> exact (lt.not_ge (by decide)).elim

def Ordinary (u : ℕ) := u%576=82 ∧ Shield u ∧ stock u=2^30*u
def UnitFloor (u : ℕ) := ∃ h, u=parent h ∧ Guard h ∧ h%8=7 ∧
    ¬Raised u ∧ Floor u ∧ stock u=u

theorem classify (u : ℕ) : 2^65*u ≤ stock u ∨ Ordinary u ∨ UnitFloor u := by
  by_cases big : 2^65*u ≤ stock u
  · exact .inl big
  have live : Live u ∧ u%288=82 := Classical.byContradiction (fun h => big (off h))
  have eq : stock u=fee u*u := ThreeRow314Price.at_open314 live.1 live.2
  have lt : fee u<2^65 := lt_of_not_ge (fun ge =>
    big ((Nat.mul_le_mul_right u ge).trans_eq eq.symm))
  obtain ⟨h,e,gd⟩:=owner live.1 live.2
  rcases branch gd with one|six|up|five
  · rw [←e] at one
    obtain ⟨held,low⟩:=on_one one lt
    exact .inr (.inl ⟨one,held,by rw [eq,low]⟩)
  · exact (lt.not_ge (on_six (e ▸ six))).elim
  · exact (lt.not_ge (on_high (e ▸ up))).elim
  have safe : ¬Raised u := fun hit => lt.not_ge (on_high hit)
  have h5 : h%8=7 := by unfold parent at five;omega
  obtain ⟨low,unit⟩:=on_five (e ▸ five) safe lt
  exact .inr (.inr ⟨h,e,gd,h5,safe,low,by rw [eq,unit,one_mul]⟩)


open Row314CompFiveData (header header_bound)
open Row314EnvelopePaths (Claim)
open Row314OwnerFloorDiscount (floor_mark)
open private Residual Extra H from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open Row314CompFiveLocate (pick pick_spec)
open Row314TwoFamilyIndependentFootprints (Checked)
open Row314PaidCrossed (PaidCrossed)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open Row314CentreZeroChains
open PowerGate504Price (aligned contraction literal_pair)
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

open private source4775 from Collatz.Community.Ledger.Row314TwoFamilyLegacy

def exceptional (h : ℕ) := Row314BatchPointed.BatchCovered h ∨ H h

theorem no_centre {h : ℕ} (ph : h%8=7) : ¬Row314CentreZeroConcrete.Covered h := by
  rintro (⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩) <;>
    simp only [Single.hh,Centre.hh,Sub1.hh,Sub2.hh,Sub3.hh,Sub4.hh,Sub5.hh,Sub6.hh,Sub7.hh,Sub8.hh,Sub9.hh,Sub10.hh,Sub11.hh,Sub12.hh,Sub13.hh] at ph <;> omega


theorem no_checked (five : h%8=7) (nr : ¬Raised (parent h)) (low : Floor (parent h)) :
    ¬Checked h := by
  have odd : h%2=1 := by omega
  rintro (c|s|i|⟨v,rfl,d⟩)
  · have := cheap_even c;omega
  · have := splice_even s;omega
  · have := interior_even i;omega
  have addr : parent (7+8*v) = 2098+2304*v := by unfold parent;omega
  rw [addr] at low nr
  have keep : Keep (2098+2304*v) := (protected_five_iff _).mpr (.inl low)
  have fee1 := Row314StratifiedPrice.at_floor grade (by omega) nr keep low
  rcases d with (d|d)|d <;> cases d <;> omega

theorem residual (five : h%8=7) (nr : ¬Raised (parent h)) (low : Floor (parent h))
    (clear : ¬exceptional h) (avoid : ¬PaidCrossed stock h) : Residual h := by
  have ns : h%32768≠20871 := by unfold Raised parent at nr;omega
  have six : ¬Row314CompSixCuts.Six h := by
    rintro ⟨t,e|e|e|e|e|e⟩
    · omega
    · omega
    · apply avoid
      left
      have keep : Keep (parent h) := (protected_five_iff _).mpr (.inl low)
      rw [e] at keep ⊢
      exact source4775 t keep
    · omega
    · omega
    omega
  refine ⟨.inr ⟨five,(protected_five_iff _).mpr (.inl low)⟩,ns,six,
    fun hit => avoid (.inl hit),?_⟩
  rintro ((c|z|d)|e|x)
  · exact no_checked five nr low c
  · exact no_centre five z
  · exact clear (.inl d)
  · exact clear (.inr e)
  exact avoid (.inr x)

theorem cheaper (inv : Inv P) (five : h%8=7) (price : stock (parent h)=parent h)
    (no : ¬Q P (parent h)) (flag : PaidCrossed stock h) :
    ∃ u, 0<u ∧ u%9=1 ∧ stock u<stock (parent h) ∧ Same (parent h) u := by
  have a : parent h%2304=2098 := by unfold parent;omega
  rcases flag with (merged|reduced|⟨u,p,r,lt,l,m⟩|⟨_,all⟩)|⟨u,p,r,lt,l,m⟩
  · obtain ⟨i,e⟩:=merged
    exact (no (meet_labels inv ⟨i,i,e⟩)).elim
  · exact contraction reduced
  · exact ⟨u,p,r,lt,aligned (.inl ⟨l,m⟩)⟩
  · have ev : (h-1)%2=0 := by unfold parent at a;omega
    have addr : parent (h-1)%576=82 := by unfold parent;omega
    have lt:=all _ (Row314OwnOneTwinVariableClock.own1_live ev)
      (by unfold parent;omega) (by unfold parent at a ⊢;omega)
    rw [price] at lt
    have absurd := (oneLower _ addr).trans_lt lt
    unfold parent at a absurd
    omega
  exact ⟨u,p,r,lt,aligned (.inr ⟨l,m⟩)⟩

theorem least (inv : Inv P) (m : Block n a (parent h))
    (no : ¬Q P (parent h)) (five : h%8=7) (price : stock (parent h)=parent h) :
    ¬PaidCrossed stock h := by
  intro flag
  obtain ⟨u,p,r,lt,eq⟩:=cheaper inv five price no flag
  have same:=aligned m.shared
  have fail : ¬Q P a := fun g => no ((same _ inv).mp g)
  exact lt.not_ge (m.least u p r (literal_pair inv fail
    (fun F i => (same _ i).trans (eq _ i))))

theorem rare (inv : Inv P) (below : Below old P (D n)) (m : Block n a (parent h))
    (no : ¬Q P (parent h)) (gd : Guard h) (five : h%8=7)
    (nr : ¬Raised (parent h)) (low : Floor (parent h)) (price : stock (parent h)=parent h) :
    exceptional h := by
  by_contra clear
  have res:=residual five nr low clear (least inv m no five price)
  apply no
  apply PowerGate504Terminals.factor inv below gd res five low
  have small:=(m.span.2.trans (target n m.selected).2.2.2)
  rw [price] at small
  rw [first_cost,PowerGate504Price.L,Nat.mul_assoc,←Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)


def Main (n u : ℕ) : Prop := Ordinary u ∧ D n ≤ u ∧ u < 6*D n

/-- A minimum comparison equal in stock to its own input would have to be
one of two named exceptions. The first is disjoint, the second affordable. -/
theorem no_floor (inv : Inv P) (below : Below old P (D n)) (m : Block n a u)
    (no : ¬Q P u) (floor : UnitFloor u) : False := by
  obtain ⟨h,rfl,gd,five,nr,low,price⟩:=floor
  rcases rare inv below m no gd five nr low price with bad|anchor
  · exact PowerGate504Exclusions.no_batch low bad
  apply no
  apply PowerGate504Exclusions.Eight.pay inv below anchor
  have small:=m.span.2.trans (target n m.selected).2.2.2
  rw [price] at small
  rw [first_cost,PowerGate504Price.L,Nat.mul_assoc,←Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem narrow (inv : Inv P) (below : Below old P (D n)) (m : Block n a u)
    (no : ¬Q P u) : 2^35*u<6*D n ∨ Main n u := by
  have lo := m.span.1
  have hi := m.span.2.trans (target n m.selected).2.2.2
  rcases classify u with big|first|floor
  · left
    omega
  · right
    rw [first.2.2] at lo hi
    exact ⟨first,by omega,by omega⟩
  exact (no_floor inv below m no floor).elim

open PowerGate504Price (parity minimum)
open PowerGate504Demand (A InChart Left)
open PowerThreadLine (Separated)
open Row314ResidualBuyerRank (rank)
open Row314ExternalBudget (previous)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def Load (W : ℕ → ℕ) (test : ℕ → ℕ → Prop) (P : ℕ → Prop) (n : ℕ) :=
  Below W P (D n) →
    (∀ u, Block n (value X n) u → test n u → Q P (value Y n) → Q P u) ∧
    (∀ u, Block n (value Y n) u → test n u → Q P (value X n) → Q P u)

theorem transfer {W : ℕ → ℕ} {test : ℕ → ℕ → Prop} (inv : Inv P) (n : ℕ)
    (earlier : Below W P (D n) → Below old P (D n))
    (cut : Below W P (D n) → ∀ {a u}, Block n a u → ¬Q P u → test n u) :
    (Below W P (D n) → Q P (D n)) ↔ Load W test P n := by
  constructor
  · intro pay lo
    have both:=(parity inv (earlier lo)).mp (pay lo)
    exact ⟨fun _ m _ q => (aligned m.shared P inv).mp (both.mpr q),
      fun _ m _ q => (aligned m.shared P inv).mp (both.mp q)⟩
  intro solve lo
  apply (parity inv (earlier lo)).mpr
  constructor
  · intro x
    by_contra y
    obtain ⟨u,m,no⟩:=minimum inv (earlier lo) (.inr rfl) y
    exact no ((solve lo).2 u m (cut lo m no) x)
  intro y
  by_contra x
  obtain ⟨u,m,no⟩:=minimum inv (earlier lo) (.inl rfl) x
  exact no ((solve lo).1 u m (cut lo m no) y)

def Original (n u : ℕ) := 2^35*u<6*D n ∨ Main n u

theorem original (inv : Inv P) (n : ℕ) :
    (Below old P (D n) → Q P (D n)) ↔ Load old Original P n :=
  transfer inv n id (fun lo _ _ m no => narrow inv lo m no)

def AtOld (P : ℕ → Prop) :=
  (∀ h, Separated h → ¬InChart (parent h) → Below rank P (parent h) → Q P (parent h)) ∧
  (∀ n, Below rank P (A n) → Q P (A n)) ∧ ∀ n, Load old Original P n

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ AtOld ReachesOne := by
  rw [PowerGate504Price.open_steps_iff]
  unfold AtOld PowerGate504Price.Remaining
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun k => (PowerGate504Price.step invariant k).symm.trans (original invariant k)


open Row314CommonSparse (cost Needed interval protected_at earlier)
open Row314CriticalTransfer (Valid)
open PowerGate504Price (L)

theorem protectedD (n : ℕ) : cost (D n)=1729*old (D n) :=
  protected_at (by unfold D G;omega)

theorem small_value {z : ℕ} (inv : Inv P) (lo : Below cost P (D n)) (pos : 0<z)
    (fit : 1917*z≤D n) : P z ↔ P 1 := by
  apply interval inv lo pos
  rw [protectedD,first_cost]
  change 1917*(L*(1729*z)) ≤ 1729*(L*D n)
  calc
    _ = 1729*(L*(1917*z)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fit)

theorem tiny (inv : Inv P) (lo : Below cost P (D n)) (pos : 0<u)
    (fit : 2^35*u<6*D n) : Q P u :=
  (small_value inv lo pos (by omega)).trans
    (small_value (z:=9*u-1) inv lo (by omega) (by omega)).symm

theorem step (inv : Inv P) (n : ℕ) :
    (Below cost P (D n) → Q P (D n)) ↔ Load cost Main P n := by
  apply transfer inv n (earlier (protectedD n))
  intro lo a u m no
  exact (narrow inv (earlier (protectedD n) lo) m no).resolve_left
    (fun fit => no (tiny inv lo m.positive fit))

def Remaining (P : ℕ → Prop) :=
  (∀ b, Valid b → Needed b → ¬InChart b → Below cost P b → Q P b) ∧
  (∀ n, Below cost P (A n) → Q P (A n)) ∧ ∀ n, Load cost Main P n

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro done
    have ok:=collatz_of_open_steps done.1 done.2
    have paid (b : ℕ) (pos : 0<b) : Q ReachesOne b :=
      iff_of_true (ok _ pos) (ok _ (by omega))
    exact ⟨fun b v _ _ _ => paid _ v.1,fun n _ => paid _ (by unfold A G;omega),
      fun n => (step invariant n).mp (fun _ => paid _ (by unfold D G;omega))⟩
  rintro ⟨out,a,dn⟩
  apply Row314CommonSparse.open_steps_iff.mpr
  intro b v need
  by_cases hit : InChart b
  · by_cases left : Left b
    · rcases left with ⟨n,rfl⟩|⟨n,rfl⟩
      · exact a n
      exact (step invariant n).mpr (dn n)
    have known:=PowerThreadLine.by_rank.mp (PowerGate504Demand.other hit left)
    exact Row314CommonSparse.replay (by unfold InChart at hit;omega) invariant (known _ invariant)
  exact out b v need hit

#print axioms prior
#print axioms off
#print axioms owner
#print axioms branch
#print axioms on_one
#print axioms on_six
#print axioms on_high
#print axioms on_five
#print axioms classify
#print axioms no_centre
#print axioms no_checked
#print axioms residual
#print axioms cheaper
#print axioms least
#print axioms rare
#print axioms no_floor
#print axioms narrow
#print axioms transfer
#print axioms original
#print axioms original_iff
#print axioms protectedD
#print axioms small_value
#print axioms tiny
#print axioms step
#print axioms open_steps_iff
end CollatzConjecture.PowerGate504Sparse

/-!
# Four comparisons for the H exception and its wider congruence class

A certificate gives both a list of comparison obligations and an exact
bound for their stock prices. The caller may pay them directly or
supply a separate argument at precisely those physical inputs.
-/
namespace CollatzConjecture.PowerGate504Four
open ThreeHeightSixGateCertificates (Form value Avoids endpoint upper)
open Row314CommonRank (Below parent)
open PowerGate504Price (Inv)
open PowerThreadTernary (Token joint)
open Row314BatchRetainedShield (stock K)
open Row314PrepaidFrontier (old)
open Row314OwnerFloorDiscount (Floor)
open ThreeLowPairRank (Q)
open AffineHelperChain (chainOK chain_sound)
open private mod_val avoids_at endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private H from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 70000000
set_option exponentiation.threshold 4096

def Limit (p q : ℕ) (f : Form) (r : Token) : Prop :=
  r.hop.form.constant%2304=2098 ∧ r.hop.form.slope%2304=0 ∧
  Avoids r.hop.form.constant r.hop.form.slope 9437184 6010930 ∧
  q*r.hop.form.constant<p*f.constant ∧ q*r.hop.form.slope≤p*f.slope

instance (p q : ℕ) (f : Form) (r : Token) : Decidable (Limit p q f r) := by
  unfold Limit;infer_instance

def Route (p q : ℕ) (f : Form) (k : ℕ) (rs : List Token) :=
  0<f.constant ∧ 2^k∣f.slope ∧
  ((rs.map Token.hop).all fun h => decide h.Valid)=true ∧
  chainOK (endpoint f k) (rs.map Token.hop) (endpoint (upper f) k)=true ∧
  (rs.all fun r => decide (Limit p q f r))=true

instance (p q : ℕ) (f : Form) (k : ℕ) (rs : List Token) :
    Decidable (Route p q f k rs) := by
  unfold Route;infer_instance

variable {P : ℕ → Prop} {p q n b c k h : ℕ} {rs : List Token} {f : Form}

def Calls (rs : List Token) (n c : ℕ) :=
  ∃ r∈rs, c=value r.hop.form n

theorem payment (inv : Inv P) (check : Route p q f k rs)
    (buy : ∀ c, Calls rs n c → Q P c) : Q P (value f n) := by
  obtain ⟨pos,dvd,valid,chain,_⟩:=check
  obtain ⟨first,last⟩:=endpoints_labels inv (k:=n) pos dvd
  refine first.trans (Iff.trans ?_ last.symm)
  apply chain_sound inv n _ _ _ valid chain
  intro e he
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp he
  exact buy _ ⟨r,hr,rfl⟩

theorem details (check : Route p q f k rs) (call : Calls rs n c) :
    0<c ∧ c%9=1 ∧ c%2304=2098 ∧ Floor c ∧ stock c=c ∧ old c=K*c ∧ q*c<p*value f n := by
  classical
  obtain ⟨r,hr,rfl⟩:=call
  have bound : Limit p q f r :=
    of_decide_eq_true (List.all_eq_true.mp check.2.2.2.2 r hr)
  obtain ⟨a,m,safe,l,s⟩:=bound
  have five:=mod_val _ n _ _ a m
  have fee:=PowerThreadTernary.floor five (r.duty n) (avoids_at safe n)
  have outside : ¬PowerThreadPair.Marked (value r.hop.form n) :=
    fun witness => by have := witness.1.1;omega
  have price : old (value r.hop.form n)=K*stock (value r.hop.form n) :=
    Row314CostlyTerminalLift.at_retained outside
  refine ⟨by omega,by omega,five,r.duty n,fee,by rw [price,fee],?_⟩
  unfold value
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc q,←Nat.mul_assoc p]
  exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right n s)

theorem cash (inv : Inv P) (below : Below old P b) (check : Route p q f k rs)
    (size : p*(K*value f n)≤q*old b) : Q P (value f n) := by
  apply payment inv check
  intro z call
  obtain ⟨pos,addr,_,_,_,price,lt⟩:=details check call
  apply below _ pos addr
  rw [price]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
  rw [Nat.mul_left_comm q K]
  rw [Nat.mul_left_comm p K] at size
  exact (Nat.mul_lt_mul_of_pos_left lt (show 0<K from Nat.succ_pos _)).trans_le size


def F : Form := ⟨2402080703696398979890,12764786611036820078592⟩

def four : List Token := [
  joint .b41472_6834Path 9 (by decide) ⟨1647517629421398322,8754997675608244224⟩ true 55 (by decide +kernel),
  joint .b41472_6834Path 10 (by decide) ⟨244076685840207154,1297036692682702848⟩ false 57 (by decide +kernel),
  joint .b41472_6834Path 1 (by decide) ⟨57920541659345458,307792887033102336⟩ true 47 (by decide +kernel),
  joint .b41472_6834Path 7 (by decide) ⟨6590070517685593906,35019990702432976896⟩ false 57 (by decide +kernel)]

theorem checked : Route 2 729 F 56 four := by decide +kernel

theorem peak (n : ℕ) :
    729*(6590070517685593906+35019990702432976896*n)+2306=2*value F n := by
  unfold F value
  dsimp
  ring

theorem pay (inv : Inv P) (below : Below old P b) (size : 2*(K*value F n)≤729*old b) :
    Q P (value F n) := cash inv below checked size

theorem wider (mem : H h) : ∃ j, parent h=value F (937+4096*j) := by
  obtain ⟨j,e⟩:=mem
  refine ⟨j,?_⟩
  rw [e]
  unfold F value
  dsimp
  ring

theorem anchor (inv : Inv P) (below : Below old P b) (mem : H h)
    (size : 2*(K*parent h)≤729*old b) : Q P (parent h) := by
  obtain ⟨j,e⟩:=wider mem
  rw [e] at size ⊢
  exact pay inv below size

theorem anchor_fail (inv : Inv P) (mem : H h) (bad : ¬Q P (parent h)) :
    ∃ j c, parent h=value F (937+4096*j) ∧ Calls four (937+4096*j) c ∧ ¬Q P c := by
  obtain ⟨j,e⟩:=wider mem
  rw [e] at bad
  by_contra fail
  exact bad (payment inv checked fun c call => by
    by_contra no
    exact fail ⟨j,c,e,call,no⟩)

#print axioms payment
#print axioms details
#print axioms cash
#print axioms checked
#print axioms peak
#print axioms pay
#print axioms wider
#print axioms anchor
#print axioms anchor_fail
end CollatzConjecture.PowerGate504Four

/-!
# Reduction of failed, bounded stock comparisons to physical Shield inputs

At any starting point choose a comparison of least stock price with
the same two forward orbits. If it is an exceptional H5, follow one
of the four checked calls. The price drops by a factor greater than
729/2 each time this second operation occurs.
-/
namespace CollatzConjecture.PowerGate504Cascade
open PowerGate504Price (Inv Same Pair aligned literal_pair)
open PowerGate504Sparse (Ordinary UnitFloor classify cheaper residual)
open PowerGate504Four (F four Calls)
open Row314BatchRetainedShield (stock K)
open Row314PrepaidFrontier (old)
open Row314CommonRank (Below parent)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open PowerThreadPair (Marked)
open Row314PaidCrossed (PaidCrossed)
open private H from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 64000
set_option maxHeartbeats 64000000
set_option exponentiation.threshold 4096

variable {P : ℕ → Prop} {b x y z u h k : ℕ}

structure Pick (x u : ℕ) : Prop where
  pos : 0<u
  row : u%9=1
  pair : Pair x u
  least : ∀ y, 0<y → y%9=1 → Pair x y → stock u ≤ stock y
  le : stock u ≤ stock x

theorem minimum (inv : Inv P) (px : 0<x) (ox : x%9=1) (bad : ¬Q P x) :
    ∃ u, Pick x u ∧ ¬Q P u := by
  classical
  have witnesses : ∃ a, ∃ u, 0<u ∧ u%9=1 ∧ Same x u ∧ stock u=a :=
    ⟨_,x,px,ox,fun _ _ => Iff.rfl,rfl⟩
  obtain ⟨u,p,r,eq,price⟩:=Nat.find_spec witnesses
  have least (y) (yp : 0<y) (yr : y%9=1) (same : Same x y) : stock u ≤ stock y :=
    price.trans_le (Nat.find_min' witnesses ⟨y,yp,yr,same,rfl⟩)
  exact ⟨u,⟨p,r,literal_pair inv bad eq,fun y a c w => least y a c (aligned w),
    least x px ox (fun _ _ => Iff.rfl)⟩,fun t => bad ((eq _ inv).mpr t)⟩

theorem cannot (inv : Inv P) (m : Pick x (parent h)) (bad : ¬Q P (parent h))
    (five : h%8=7) (price : stock (parent h)=parent h) : ¬PaidCrossed stock h := by
  intro hit
  obtain ⟨u,p,r,lt,eq⟩:=cheaper inv five price bad hit
  have same:=aligned m.pair
  have fail : ¬Q P x := fun g => bad ((same _ inv).mp g)
  exact lt.not_ge (m.least u p r (literal_pair inv fail
    (fun F i => (same _ i).trans (eq _ i))))

theorem exceptional (inv : Inv P) (low : Below old P b)
    (m : Pick x u) (bad : ¬Q P u) (five : UnitFloor u)
    (budget : K*stock x≤2^178*old b) : ∃ h, u=parent h ∧ H h := by
  obtain ⟨h,rfl,gd,h5,nr,floor,price⟩:=five
  refine ⟨h,rfl,?_⟩
  by_contra ordinary
  have clear : ¬PowerGate504Sparse.exceptional h :=
    fun t => t.elim (PowerGate504Exclusions.no_batch floor) ordinary
  have res:=residual h5 nr floor clear (cannot inv m bad h5 price)
  apply bad
  apply PowerGate504Paths.factor inv low gd res h5 floor
  exact (Nat.mul_le_mul_left K (price.symm.trans_le m.le)).trans budget

/-- The jumps are between actual comparisons. Each consists of two
literal orbit meetings followed, only at H, by a listed side call. -/
inductive Run : ℕ → ℕ → ℕ → Prop where
  | stop {x u : ℕ} (pick : Pick x u) : Run x u 0
  | next {x h j c u k : ℕ} (pick : Pick x (parent h)) (anchor : H h)
      (eq : parent h=value F (937+4096*j)) (call : Calls four (937+4096*j) c)
      (rest : Run c u k) : Run x u (k+1)

theorem floor_price (z : ℕ) : z ≤ stock z := by
  rcases classify z with high|one|five
  · omega
  · have := one.2.2
    omega
  obtain ⟨_,_,_,_,_,_,pay⟩:=five
  exact pay.ge

theorem drops (path : Run x u k) : 364^k*stock u ≤ stock x := by
  induction path with
  | stop pick => simpa using pick.le
  | @next x h j c u k pick _ eq call _ ih =>
    obtain ⟨_,_,_,_,fee,_,lt⟩:=PowerGate504Four.details PowerGate504Four.checked call
    rw [←eq] at lt
    rw [pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans ((show 364*stock c ≤ parent h by omega).trans
      ((floor_price _).trans pick.le))


structure End (b u : ℕ) : Prop where
  positive : 0<u
  address : u%9=1
  clear : ¬Marked u
  unchanged : old u=K*stock u
  high : old b ≤ K*stock u
  shape : 2^65*u ≤ stock u ∨ Ordinary u

theorem endpoint (_inv : Inv P) (low : Below old P b) (m : Pick x u)
    (bad : ¬Q P u) (budget : K*stock x≤2^178*old b)
    (notFive : ¬UnitFloor u) : End b u := by
  classical
  have ge : old b≤old u := le_of_not_gt fun lt => bad (low _ m.pos m.row lt)
  have plain : ¬Marked u := by
    intro hit
    have discount : old u=u := Row314CostlyTerminalLift.at_discount hit
    have lim:=((floor_price u).trans m.le)
    have small:= (Nat.mul_le_mul_left K lim).trans budget
    have less : 2^178<K := by decide +kernel
    have lt:=Nat.mul_lt_mul_of_pos_right less m.pos
    rw [discount] at ge
    exact lt.not_ge (small.trans (Nat.mul_le_mul_left _ ge))
  have price : old u=K*stock u:=Row314CostlyTerminalLift.at_retained plain
  refine ⟨m.pos,m.row,plain,price,ge.trans_eq price,?_⟩
  exact (classify u).imp_right (fun w => w.resolve_right notFive)

theorem seek (inv : Inv P) (low : Below old P b)
    (px : 0<x) (ox : x%9=1) (bad : ¬Q P x)
    (budget : K*stock x≤2^178*old b) : ∃ u k, Run x u k ∧ End b u ∧ ¬Q P u := by
  generalize size : stock x = s at *
  induction s using Nat.strong_induction_on generalizing x with
  | _ s ih =>
    rw [←size] at budget
    obtain ⟨v,m,miss⟩:=minimum inv px ox bad
    by_cases unit : UnitFloor v
    · obtain ⟨h,rfl,anchor⟩:=exceptional inv low m miss unit budget
      obtain ⟨j,t,eq,call,fail⟩:=PowerGate504Four.anchor_fail inv anchor miss
      obtain ⟨p,r,_,_,fee,_,lt⟩:=PowerGate504Four.details PowerGate504Four.checked call
      rw [←eq] at lt
      have drop : stock t < stock x :=
        (show stock t < parent h by omega).trans_le ((floor_price _).trans m.le)
      obtain ⟨u,k,path,last,no⟩:=ih _ (drop.trans_eq size) p r fail rfl
        ((Nat.mul_le_mul_left K drop.le).trans budget)
      exact ⟨u,k+1,.next m anchor eq call path,last,no⟩
    exact ⟨v,0,.stop m,endpoint inv low m miss budget unit,miss⟩

theorem length_bound {r : ℕ} (path : Run x u k) (last : End b u)
    (cash : K*stock x≤r*old b) : 364^k ≤ r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<K*stock u from Nat.mul_pos (Nat.succ_pos _)
    (last.positive.trans_le (floor_price _)))
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left K (drops path)).trans
    (cash.trans (Nat.mul_le_mul_left _ last.high))

theorem original (inv : Inv P) (low : Below old P b)
    (px : 0<x) (ox : x%9=1) (bad : ¬Q P x)
    (budget : K*stock x≤2^178*old b) :
    ∃ u k, Run x u k ∧ End b u ∧ k ≤ 20 ∧ ¬Q P u := by
  obtain ⟨u,k,p,m,miss⟩:=seek inv low px ox bad budget
  refine ⟨u,k,p,m,?_,miss⟩
  by_contra! more
  have large:=Nat.pow_le_pow_right (by decide : 0 < (364 : ℕ)) (show 21 ≤ k by omega)
  exact (by decide +kernel : ¬(364:ℕ)^21 ≤ 2^178) (large.trans (length_bound p m budget))


open Row314CommonSparse (cost protected_at earlier interval)
open Row314CriticalOriginal (L)

theorem small (inv : Inv P) (prot : b%144≠10) (lo : Below cost P b)
    (pos : 0<z) (size : K*(2^30*(1917*z)) ≤ old b) : P z ↔ P 1 := by
  apply interval inv lo pos
  rw [protected_at prot]
  calc
    _ = 1729*(K*(2^30*(1917*z))) := by unfold L;ring
    _ ≤ _ := Nat.mul_le_mul_left _ size

theorem tiny (inv : Inv P) (prot : b%144≠10) (lo : Below cost P b)
    (last : End b u) (limit : K*stock u ≤ 2^20*old b)
    (high : 2^65*u ≤ stock u) : Q P u := by
  have cap : K*(2^45*u)≤old b := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2:ℕ)^20)
    rw [Nat.mul_left_comm,←Nat.mul_assoc (2^20) (2^45) u,←pow_add]
    exact (Nat.mul_le_mul_left _ high).trans limit
  have pos:=last.positive
  exact (small inv prot lo pos
    ((Nat.mul_le_mul_left K (show 2^30*(1917*u) ≤ 2^45*u by omega)).trans cap)).trans
    (small (z:=9*u-1) inv prot lo (by omega)
      ((Nat.mul_le_mul_left K (by omega)).trans cap)).symm

theorem run_bound (path : Run x u k) : stock u ≤ stock x :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0<(364:ℕ)^k)).trans (drops path)

theorem sparse (inv : Inv P) (prot : b%144≠10) (low : Below cost P b)
    (px : 0<x) (ox : x%9=1) (bad : ¬Q P x)
    (budget : K*stock x≤2^20*old b) :
    ∃ u k, Run x u k ∧ End b u ∧ Ordinary u ∧ k≤2 ∧ ¬Q P u := by
  have reach : K*stock x≤2^178*old b :=
    budget.trans (Nat.mul_le_mul_right _ (by decide : (2:ℕ)^20 ≤ 2^178))
  obtain ⟨u,k,p,m,miss⟩:=seek inv (earlier (protected_at prot) low) px ox bad reach
  have lowU:=(Nat.mul_le_mul_left K (run_bound p)).trans budget
  refine ⟨u,k,p,m,m.shape.resolve_left (fun hit => miss (tiny inv prot low m lowU hit)),?_,miss⟩
  by_contra! more
  have large:=Nat.pow_le_pow_right (by decide : 0 < (364:ℕ)) (show 3 ≤ k by omega)
  exact (by decide : ¬(364:ℕ)^3 ≤ 2^20) (large.trans (length_bound p m budget))

theorem direct (inv : Inv P) (prot : b%144≠10) (low : Below cost P b)
    (px : 0<x) (ox : x%9=1) (bad : ¬Q P x)
    (budget : 2*(K*stock x) ≤ 729*old b) :
    ∃ u, Pick x u ∧ End b u ∧ Ordinary u ∧ ¬Q P u := by
  have short : K*stock x≤2^20*old b := by omega
  obtain ⟨u,m,miss⟩:=minimum inv px ox bad
  have shape : ¬UnitFloor u := by
    intro five
    have reach : K*stock x≤2^178*old b := by omega
    obtain ⟨h,rfl,anchor⟩:=exceptional inv (earlier (protected_at prot) low) m miss five reach
    apply miss
    apply PowerGate504Four.anchor inv (earlier (protected_at prot) low) anchor
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K ((floor_price _).trans m.le))).trans budget
  have last:=endpoint inv (earlier (protected_at prot) low) m miss (by omega) shape
  have lowU:=(Nat.mul_le_mul_left K m.le).trans short
  exact ⟨u,m,last,last.shape.resolve_left (fun hi => miss (tiny inv prot low last lowU hi)),miss⟩


/-- These hypotheses involve only the comparisons and their physical prices.
They do not include either label or a failure assumption. -/
def Proxy (b x u : ℕ) := Pick x u ∧ End b u ∧ Ordinary u

theorem replace_iff (inv : Inv P) (prot : b%144≠10) (low : Below cost P b)
    (px : 0<x) (ox : x%9=1) (budget : 2*(K*stock x) ≤ 729*old b) :
    Q P x ↔ ∀ u, Proxy b x u → Q P u := by
  constructor
  · exact fun a u m => (aligned m.1.pair P inv).mp a
  intro solve
  by_contra bad
  obtain ⟨u,m,d,o,miss⟩:=direct inv prot low px ox bad budget
  exact miss (solve u ⟨m,d,o⟩)

theorem window (price : old b=L*b) (m : Proxy b x u) :
    b ≤ u ∧ 2^30*u ≤ stock x := by
  obtain ⟨pick,last,_,_,exactFee⟩:=m
  have bound:=last.high
  rw [price,exactFee,L,Nat.mul_assoc] at bound
  have shift:=Nat.le_of_mul_le_mul_left bound (show 0<K from Nat.succ_pos _)
  exact ⟨Nat.le_of_mul_le_mul_left shift (by decide),exactFee.symm.trans_le pick.le⟩

theorem settle (inv : Inv P) (prot : b%144≠10) (lo : Below cost P b)
    (px : 0<x) (ox : x%9=1) (budget : K*stock x≤2^20*old b)
    (solve : ∀ u k, Run x u k → End b u → Ordinary u → k≤2 → Q P u) : Q P x := by
  by_contra bad
  obtain ⟨u,k,h,m,o,short,miss⟩:=sparse inv prot lo px ox bad budget
  exact miss (solve u k h m o short)

#print axioms minimum
#print axioms cannot
#print axioms exceptional
#print axioms floor_price
#print axioms drops
#print axioms endpoint
#print axioms seek
#print axioms length_bound
#print axioms original
#print axioms small
#print axioms tiny
#print axioms run_bound
#print axioms sparse
#print axioms direct
#print axioms replace_iff
#print axioms window
#print axioms settle
end CollatzConjecture.PowerGate504Cascade

/-!
# Binary cover on line A

Every path of comparisons carries an exact parity condition. Each
surviving comparison is replaced by comparisons with physical
height-one Shield inputs at the same sparse caller. The original
caller separately retains the high-coefficient alternative.
-/
namespace CollatzConjecture.PowerGate504Binary
open PowerGate504Price (Inv aligned)
open PowerGate504Demand (A G)
open PowerGate504Four (Route Calls details)
open PowerGate504Cascade (End Pick Proxy)
open PowerGate504Sparse (Ordinary)
open PowerThreadTernary (Token joint paired sub sub_value)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314BatchRetainedShield (K stock)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (rank)
open Row314CommonRank (Below parent)
open Row314CriticalOriginal (L)
open Row314CommonSparse (cost)
open ThreeLowPairRank (Q)
open AffineHelperChain (Hop chainOK)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 80000
set_option maxHeartbeats 130000000
set_option exponentiation.threshold 4096

def line : Form := ⟨55305784000594,90275517038592⟩

theorem addr (n : ℕ) : value line n=A n := by unfold line value A G;dsimp;ring

theorem price (n : ℕ) : old (A n)=L*A n := by
  have one : A n%576=82 := by unfold A G;omega
  have off:=PowerGate504Demand.clear (b:=A n) (by unfold PowerGate504Demand.InChart A G;omega)
  exact Row314CriticalOriginal.at_shield one (PowerGate504Demand.first n) off

def scale (r k : ℕ) (s : Token) : Token :=
  let w : Form := ⟨r,2^k⟩
  ⟨⟨sub s.hop.form w,s.hop.backwards,s.hop.inClock+k,s.hop.outClock+k⟩, fun z => by
    dsimp only
    rw [sub_value]
    exact s.duty _⟩

def Indexed (p r k : ℕ) (rs : List Token) :=
  Route (p*2^30) 1 (sub line ⟨r,2^k⟩) (21+k) (rs.map (scale r k))

instance (p r k : ℕ) (rs : List Token) : Decidable (Indexed p r k rs) := by
  unfold Indexed;infer_instance
def g0 : Token :=
  joint .b41472_12772Path 0 (by decide) ⟨9998480186171346742186546,16320498564797493858533376⟩ false 79 (by decide +kernel)

def g1 : Token :=
  paired .of729_90 0 (by decide) ⟨67120738153020266,109561042308169728⟩
    .of729_491 12 (by decide) false 58 (by decide +kernel)

def g2 : Token :=
  paired .of729_548 0 (by decide) ⟨1059477084072043813,1729382256910270464⟩
    .of729_86 0 (by decide) true 78 (by decide +kernel)

def g3 : Token :=
  joint .b41472_37042Path 0 (by decide) ⟨9008792976581296643100466,14705034175914416730537984⟩ false 63 (by decide +kernel)

def g4 : Token :=
  paired .of729_600 0 (by decide) ⟨4655905154613473,7599824371187712⟩
    .of81_73 0 (by decide) false 70 (by decide +kernel)

def g5 : Token :=
  paired .of729_76 0 (by decide) ⟨176579514012007500,288230376151711744⟩
    .of81_64 0 (by decide) true 77 (by decide +kernel)

def g6 : Token :=
  joint .b41472_40420Path 0 (by decide) ⟨3749430069814239715018546,6120186961799060196950016⟩ false 76 (by decide +kernel)

def g7 : Token :=
  joint .b41472_40420Path 6 (by decide) ⟨4745372432108647139320114,7745861623526935561764864⟩ false 70 (by decide +kernel)

def g8 : Token :=
  joint .b41472_12772Path 0 (by decide) ⟨3163581621405764750709298,5163907749017957041176576⟩ true 71 (by decide +kernel)

def g9 : Token :=
  joint .b13824_12978Path 5 (by decide) ⟨833206682180932048341298,1360041547066457821544448⟩ true 77 (by decide +kernel)

def g10 : Token :=
  joint .b13824_12978Path 1 (by decide) ⟨65907950445952632730162,107581411437874105024512⟩ true 67 (by decide +kernel)

def g11 : Token :=
  joint .b41472_37042Path 0 (by decide) ⟨14646211210211694464818,23906980319527578894336⟩ false 68 (by decide +kernel)

def g12 : Token :=
  joint .b41472_12772Path 0 (by decide) ⟨5624145104721291353297458,9180280442698590295425024⟩ true 75 (by decide +kernel)

def g13 : Token :=
  joint .b124416_75954Path 1 (by decide) ⟨6665653457447456064270898,10880332376531662572355584⟩ true 80 (by decide +kernel)

def g14 : Token :=
  joint .b41472_15538Path 0 (by decide) ⟨7498860139628390184836914,12240373923598120393900032⟩ false 77 (by decide +kernel)

def g15 : Token :=
  paired .of729_76 0 (by decide) ⟨39775252238826188,64925062108545024⟩
    .of81_64 0 (by decide) false 59 (by decide +kernel)

def g16 : Token :=
  joint .b41472_22194Path 0 (by decide) ⟨13331306914894914242349106,21760664753063325144711168⟩ false 81 (by decide +kernel)

def g17 : Token :=
  joint .b41472_26596Path 0 (by decide) ⟨3332826728723692945290034,5440166188265831286177792⟩ false 79 (by decide +kernel)

def g18 : Token :=
  joint .b4608_1202Path 3 (by decide) ⟨1666413364361846472644914,2720083094132915643088896⟩ false 78 (by decide +kernel)

def g19 : Token :=
  paired .of729_357 0 (by decide) ⟨227595818932,371504185344⟩
    .of243_0 17 (by decide) false 43 (by decide +kernel)

def g20 : Token :=
  joint .b4608_1202Path 2 (by decide) ⟨41707374891578851926322,68078861925529707085824⟩ true 60 (by decide +kernel)

def g21 : Token :=
  joint .b4608_1202Path 1 (by decide) ⟨4218108828540913024452658,6885210332023942721568768⟩ true 73 (by decide +kernel)

def g22 : Token :=
  paired .of729_170 0 (by decide) ⟨264869271018003167,432345564227567616⟩
    .of243_7 18 (by decide) true 77 (by decide +kernel)

def g23 : Token :=
  paired .of729_90 0 (by decide) ⟨66217317754500778,108086391056891904⟩
    .of729_491 12 (by decide) false 77 (by decide +kernel)

def g24 : Token :=
  paired .of729_548 0 (by decide) ⟨1412636112096016634,2305843009213693952⟩
    .of729_87 5 (by decide) false 80 (by decide +kernel)

def g25 : Token :=
  joint .b41472_31204Path 0 (by decide) ⟨87877267261269002832178,143441881917165473366016⟩ true 69 (by decide +kernel)

def g26 : Token :=
  paired .of729_600 0 (by decide) ⟨3103936769742185,5066549580791808⟩
    .of81_28 0 (by decide) true 71 (by decide +kernel)

def g27 : Token :=
  paired .of729_76 0 (by decide) ⟨2383823439161998284,3891110078048108544⟩
    .of81_64 0 (by decide) false 76 (by decide +kernel)

def g28 : Token :=
  joint .b124416_106674Path 4 (by decide) ⟨2499620046542731423719730,4080124641199373464633344⟩ false 77 (by decide +kernel)

def g29 : Token :=
  joint .b124416_60594Path 0 (by decide) ⟨10677087972244461716010802,17428188652935605013970944⟩ false 68 (by decide +kernel)

def g30 : Token :=
  joint .b13824_11442Path 12 (by decide) ⟨2669271993061115428963378,4357047163233901253492736⟩ true 66 (by decide +kernel)

def g31 : Token :=
  joint .b124416_8370Path 1 (by decide) ⟨1779514662040743553620274,2904698108822600835661824⟩ false 67 (by decide +kernel)

def g32 : Token :=
  joint .b41472_12772Path 0 (by decide) ⟨4218108828541022362178098,6885210332023942721568768⟩ true 73 (by decide +kernel)

def g33 : Token :=
  joint .b41472_28338Path 0 (by decide) ⟨915388200638211515698,1494186269970473680896⟩ true 64 (by decide +kernel)

def g34 : Token :=
  joint .b41472_33508Path 0 (by decide) ⟨13331306914895079943213618,21760664753063325144711168⟩ false 81 (by decide +kernel)

def g35 : Token :=
  paired .of729_220 3 (by decide) ⟨9311810309226912,15199648742375424⟩
    .of2187_20 12 (by decide) false 75 (by decide +kernel)

def g36 : Token :=
  joint .b4608_2738Path 2 (by decide) ⟨4882070403404124583474,7968993439842526298112⟩ false 68 (by decide +kernel)

def g37 : Token :=
  joint .b4608_2738Path 1 (by decide) ⟨171635287619676254770,280159925619463815168⟩ false 60 (by decide +kernel)

def g38 : Token :=
  joint .b41472_37042Path 0 (by decide) ⟨208301670545232575582002,340010386766614455386112⟩ true 75 (by decide +kernel)

def g39 : Token :=
  paired .of729_600 0 (by decide) ⟨2759054906437601,4503599627370496⟩
    .of81_73 0 (by decide) true 74 (by decide +kernel)

def g40 : Token :=
  joint .b124416_23730Path 0 (by decide) ⟨62561062337369830377778,102118292888294560628736⟩ true 59 (by decide +kernel)

def g41 : Token :=
  joint .b124416_65202Path 4 (by decide) ⟨6665653457447534145077554,10880332376531662572355584⟩ true 80 (by decide +kernel)

def branch0 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28]
def branch1 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g26,g27,g28]
def branch2 : List Token := [g0,g1,g2,g3,g4,g5,g26,g27,g28]
def branch3 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g29,g30,g31,g32,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28]
def branch4 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28]
def branch5 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g33,g26,g27,g28]
def branch6 : List Token := [g33,g26,g27,g28]
def branch7 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g34,g35,g31,g32,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28]
def branch8 : List Token := [g36,g37,g33,g26,g27,g28]
def branch9 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g38,g26,g27,g28]
def branch10 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g39,g40,g41,g32,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28]
def branch11 : List Token := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28]

theorem route0 : Indexed 225 0 2 branch0 := by decide +kernel
theorem route1 : Indexed 225 2 5 branch1 := by decide +kernel
theorem route2 : Indexed 225 18 6 branch2 := by decide +kernel
theorem route3 : Indexed 225 50 6 branch3 := by decide +kernel
theorem route4 : Indexed 225 10 4 branch4 := by decide +kernel
theorem route5 : Indexed 225 6 4 branch5 := by decide +kernel
theorem route6 : Indexed 225 14 7 branch6 := by decide +kernel
theorem route7 : Indexed 225 78 7 branch7 := by decide +kernel
theorem route8 : Indexed 225 46 6 branch8 := by decide +kernel
theorem route9 : Indexed 225 30 5 branch9 := by decide +kernel
theorem route10 : Indexed 225 1 2 branch10 := by decide +kernel
theorem route11 : Indexed 225 3 2 branch11 := by decide +kernel


variable {P : ℕ → Prop} {x y f : Form} {h : Hop} {r k p n z u c : ℕ} {rs : List Token}

/-- True exactly when an even number of tests on the path fail. -/
def Balance (test : ℕ → Prop) (n : ℕ) : List Token → Prop
  | [] => True
  | t::ts => test (value t.hop.form n) ↔ Balance test n ts

theorem across (inv : Inv P) (good : h.Valid) (n : ℕ) :
    (P (value h.entry n) ↔ P (value h.exit n)) ↔ Q P (value h.form n) := by
  obtain ⟨pos,i,j⟩:=good
  obtain ⟨l1,h1⟩:=endpoints_labels inv (k:=n) pos i
  obtain ⟨l2,h2⟩:=endpoints_labels inv (k:=n) pos j
  cases e:h.backwards
  · simp only [Hop.entry,Hop.exit,e,Bool.false_eq_true,ite_false]
    exact iff_congr l1.symm h2.symm
  simp only [Hop.entry,Hop.exit,e,ite_true]
  exact (iff_congr h1.symm l2.symm).trans iff_comm

theorem telescope (inv : Inv P) (n : ℕ)
    (valid : ((rs.map Token.hop).all fun h => decide h.Valid)=true)
    (chain : chainOK x (rs.map Token.hop) y=true) :
    (P (value x n) ↔ P (value y n)) ↔ Balance (Q P) n rs := by
  induction rs generalizing x with
  | nil =>
    have eq : x=y:=of_decide_eq_true chain
    simp [eq,Balance]
  | cons a as ih =>
    obtain ⟨one,rest⟩:=Bool.and_eq_true_iff.mp valid
    obtain ⟨e,tail⟩:=Bool.and_eq_true_iff.mp chain
    rw [Balance,show x=a.hop.entry from of_decide_eq_true e,
      ←across inv (h:=a.hop) (of_decide_eq_true one) n,←ih rest tail]
    tauto

theorem parity (inv : Inv P) (check : Route p 1 f k rs) (n : ℕ) :
    Q P (value f n) ↔ Balance (Q P) n rs := by
  obtain ⟨pos,dvd,hs,chain,_⟩:=check
  obtain ⟨lo,hi⟩:=endpoints_labels inv (k:=n) pos dvd
  exact (iff_congr lo hi).trans (telescope inv n hs chain)

theorem replace {test : ℕ → Prop}
    (eq : ∀ c, Calls rs n c → (Q P c ↔ test c)) :
    Balance (Q P) n rs ↔ Balance test n rs := by
  induction rs with
  | nil => exact Iff.rfl
  | cons t ts ih =>
    rw [Balance,Balance]
    exact iff_congr (eq _ ⟨t,List.mem_cons_self,rfl⟩)
      (ih fun c call => by
        obtain ⟨s,m,e⟩:=call
        exact eq c ⟨s,List.mem_cons_of_mem _ m,e⟩)

theorem unshift (test : ℕ → Prop) (rs : List Token) (r k z : ℕ) :
    Balance test z (rs.map (scale r k)) ↔ Balance test (r+2^k*z) rs := by
  induction rs with
  | nil => exact Iff.rfl
  | cons t ts ih =>
    simp only [List.map_cons,Balance]
    refine iff_congr ?_ ih
    dsimp only [scale]
    rw [sub_value]
    exact Iff.rfl


inductive Code : ℕ → ℕ → List Token → Prop where
  | b0 : Code 0 2 branch0
  | b1 : Code 2 5 branch1
  | b2 : Code 18 6 branch2
  | b3 : Code 50 6 branch3
  | b4 : Code 10 4 branch4
  | b5 : Code 6 4 branch5
  | b6 : Code 14 7 branch6
  | b7 : Code 78 7 branch7
  | b8 : Code 46 6 branch8
  | b9 : Code 30 5 branch9
  | b10 : Code 1 2 branch10
  | b11 : Code 3 2 branch11

theorem valid (h : Code r k rs) : Indexed 225 r k rs := by
  cases h with
  | b0 => exact route0
  | b1 => exact route1
  | b2 => exact route2
  | b3 => exact route3
  | b4 => exact route4
  | b5 => exact route5
  | b6 => exact route6
  | b7 => exact route7
  | b8 => exact route8
  | b9 => exact route9
  | b10 => exact route10
  | b11 => exact route11

def Listed (n : ℕ) (rs : List Token) :=
  ∃ r k z, Code r k rs ∧ n=r+2^k*z

theorem listed (n : ℕ) : ∃ rs, Listed n rs := by
  by_cases h0 : n%4=0
  · exact ⟨_,_,_,n/4,.b0,by omega⟩
  by_cases h1 : n%32=2
  · exact ⟨_,_,_,n/32,.b1,by omega⟩
  by_cases h2 : n%64=18
  · exact ⟨_,_,_,n/64,.b2,by omega⟩
  by_cases h3 : n%64=50
  · exact ⟨_,_,_,n/64,.b3,by omega⟩
  by_cases h4 : n%16=10
  · exact ⟨_,_,_,n/16,.b4,by omega⟩
  by_cases h5 : n%16=6
  · exact ⟨_,_,_,n/16,.b5,by omega⟩
  by_cases h6 : n%128=14
  · exact ⟨_,_,_,n/128,.b6,by omega⟩
  by_cases h7 : n%128=78
  · exact ⟨_,_,_,n/128,.b7,by omega⟩
  by_cases h8 : n%64=46
  · exact ⟨_,_,_,n/64,.b8,by omega⟩
  by_cases h9 : n%32=30
  · exact ⟨_,_,_,n/32,.b9,by omega⟩
  by_cases h10 : n%4=1
  · exact ⟨_,_,_,n/4,.b10,by omega⟩
  by_cases h11 : n%4=3
  · exact ⟨_,_,_,n/4,.b11,by omega⟩
  omega


def Modest (n c : ℕ) := 0<c ∧ c%9=1 ∧ stock c < 225*(2^30*A n)

theorem bound (h : Modest n c) : 2*(K*stock c) ≤ 729*old (A n) := by
  rw [price,L,Nat.mul_assoc,Nat.mul_left_comm 2 K,Nat.mul_left_comm 729 K]
  exact Nat.mul_le_mul_left _ (by have :=h.2.2;omega)

def OldTest (P : ℕ → Prop) (n c : ℕ) : Prop :=
  ∀ u, Pick c u → End (A n) u →
    (2^35*u < 225*A n ∨ (Ordinary u ∧ A n ≤ u ∧ u < 225*A n)) → Q P u

def SparseTest (P : ℕ → Prop) (n c : ℕ) : Prop :=
  ∀ u, Proxy (A n) c u → A n ≤ u → u < 225*A n → Q P u

theorem old_test (inv : Inv P) (lo : Below old P (A n)) (h : Modest n c) :
    Q P c ↔ OldTest P n c := by
  constructor
  · exact fun hit _ m _ _ => (aligned m.pair P inv).mp hit
  intro solve
  by_contra bad
  obtain ⟨u,m,no⟩:=PowerGate504Cascade.minimum inv h.1 h.2.1 bad
  have budget:=bound h
  have cap : K*stock c ≤ 2^178*old (A n) := by omega
  have notFive : ¬PowerGate504Sparse.UnitFloor u := by
    intro five
    obtain ⟨h,rfl,anchor⟩:=PowerGate504Cascade.exceptional inv lo m no five cap
    apply no
    apply PowerGate504Four.anchor inv lo anchor
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K
      ((PowerGate504Cascade.floor_price _).trans m.le))).trans budget
  have last:=PowerGate504Cascade.endpoint inv lo m no cap notFive
  apply no
  apply solve u m last
  have hi:=m.le.trans_lt h.2.2
  rcases last.shape with tiny|one
  · left;omega
  right
  have start:=(PowerGate504Cascade.window (price n) (x:=c) (u:=u) ⟨m,last,one⟩).1
  have fee:=one.2.2
  exact ⟨one,start,by omega⟩

theorem sparse_test (inv : Inv P) (lo : Below cost P (A n)) (h : Modest n c) :
    Q P c ↔ SparseTest P n c := by
  have prot : A n%144≠10 := by unfold A G;omega
  rw [PowerGate504Cascade.replace_iff inv prot lo h.1 h.2.1 (bound h)]
  constructor
  · exact fun solve u p _ _ => solve u p
  intro solve u m
  obtain ⟨a,b⟩:=PowerGate504Cascade.window (price n) m
  exact solve u m a (by have :=h.2.2;omega)

theorem step {test : ℕ → Prop} (inv : Inv P) (entry : Listed n rs)
    (bridge : ∀ c, Modest n c → (Q P c ↔ test c)) :
    Q P (A n) ↔ Balance test n rs := by
  obtain ⟨r,k,z,code,rfl⟩:=entry
  have chk:=valid code
  have eq : value (sub line ⟨r,2^k⟩) z=A (r+2^k*z) :=
    (sub_value ..).trans (addr _)
  rw [←eq]
  refine (parity inv chk z).trans (Iff.trans (replace ?_) (unshift ..))
  intro c call
  obtain ⟨pos,row,_,_,fee,_,lt⟩:=details chk call
  rw [one_mul,eq,Nat.mul_assoc] at lt
  exact bridge c ⟨pos,row,fee.trans_lt lt⟩


open PowerGate504Demand (InChart)
open PowerThreadLine (Separated)
open Row314CommonSparse (Needed)
open Row314CriticalTransfer (Valid)
open PowerGate504Sparse (Load Main Original)

def Solves (W : ℕ → ℕ) (test : (ℕ → Prop) → ℕ → ℕ → Prop) (P : ℕ → Prop) : Prop :=
  ∀ n rs, Listed n rs → Below W P (A n) → Balance (test P n) n rs

theorem old_iff (inv : Inv P) :
    (∀ n, Below rank P (A n) → Q P (A n)) ↔ Solves old OldTest P := by
  constructor
  · intro pay n rs e lo
    exact (step (test:=OldTest P n) inv e (fun _ m => old_test inv lo m)).mp
      ((Row314CriticalHead.step inv (A n)).mpr (pay n) lo)
  intro solve n
  apply (Row314CriticalHead.step inv (A n)).mp
  intro lo
  obtain ⟨rs,e⟩:=listed n
  exact (step (test:=OldTest P n) inv e (fun _ m => old_test inv lo m)).mpr
    (solve n rs e lo)

theorem sparse_iff (inv : Inv P) :
    (∀ n, Below cost P (A n) → Q P (A n)) ↔ Solves cost SparseTest P := by
  constructor
  · intro pay n rs e lo
    exact (step (test:=SparseTest P n) inv e (fun _ m => sparse_test inv lo m)).mp (pay n lo)
  intro solve n lo
  obtain ⟨rs,e⟩:=listed n
  exact (step (test:=SparseTest P n) inv e (fun _ m => sparse_test inv lo m)).mpr
    (solve n rs e lo)

def AtOld (P : ℕ → Prop) :=
  (∀ h, Separated h → ¬InChart (parent h) → Below rank P (parent h) → Q P (parent h)) ∧
  Solves old OldTest P ∧ ∀ n, Load old Original P n

def Remaining (P : ℕ → Prop) :=
  (∀ b, Valid b → Needed b → ¬InChart b → Below cost P b → Q P b) ∧
  Solves cost SparseTest P ∧ ∀ n, Load cost Main P n

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ AtOld ReachesOne :=
  PowerGate504Sparse.original_iff.trans (and_congr Iff.rfl (and_congr (old_iff invariant) Iff.rfl))

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  PowerGate504Sparse.open_steps_iff.trans (and_congr Iff.rfl (and_congr (sparse_iff invariant) Iff.rfl))

#print axioms addr
#print axioms price
#print axioms route0
#print axioms route1
#print axioms route2
#print axioms route3
#print axioms route4
#print axioms route5
#print axioms route6
#print axioms route7
#print axioms route8
#print axioms route9
#print axioms route10
#print axioms route11
#print axioms across
#print axioms telescope
#print axioms parity
#print axioms replace
#print axioms unshift
#print axioms valid
#print axioms listed
#print axioms bound
#print axioms old_test
#print axioms sparse_test
#print axioms step
#print axioms old_iff
#print axioms sparse_iff
#print axioms original_iff
#print axioms open_steps_iff
end CollatzConjecture.PowerGate504Binary
