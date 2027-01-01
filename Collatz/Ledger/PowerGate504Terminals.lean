import Collatz.Ledger.PowerGate504Price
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
