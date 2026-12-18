import Collatz.Ledger.PowerGate504Mask
import Collatz.Ledger.PowerThreadClass

/-!
# Actual six-caller requests near the power-window buyer

The last step of Shield is either a direct request, a transition, or a
purchase at a common parameter. On this chart only one gate in the third
case is possible. Its three compatible tickets are identified below.
-/
namespace CollatzConjecture.PowerGate504Demand
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314FootOne (Ticket)
open Row314FootInterior (Receipt)
open Row314FootRank (b729_504)
open Row314IndependentOwnOne (replace243_148 replace729_676 replace2187_1855)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank Source)
open ThreeLowPairRank (Q)
open PowerThreadLine (Joined Separated)
open PowerThreadPair (Marked ray)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 200000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 4096

def InChart (b : ℕ) : Prop := b%286654464=104988754
def G (t : ℕ) := 18641790802+11019960576*t
def C (t : ℕ) := 5682610+3359232*t
def A (n : ℕ) := G (5017+8192*n)
def D (n : ℕ) := G (355225+524288*n)
def Left (b : ℕ) : Prop := (∃ n, b=A n) ∨ (∃ n, b=D n)
def On (b : ℕ) : Prop := Left b ∨ ∃ n, b=ray n

def pick (f : Form) (g : Gate) :=
  decide ((Avoids g.form.constant g.form.slope 286654464 104988754 ∨
           (f.constant=5682610 ∧ f.slope=3359232 ∧
            g.form.constant=18641790802 ∧ g.form.slope=11019960576)) ∧
          Avoids g.form.constant g.form.slope 1719926784 1379608498)

theorem gates {f : Form} {gs : List Gate} (h : Row314CarrySix.Book f gs) :
    gs.all (pick f)=true := by
  cases h <;> decide +kernel

def away (r : Receipt) :=
  decide (Avoids r.gate.form.constant r.gate.form.slope 286654464 104988754)

theorem receipts {f : Form} {rs : List Receipt}
    (h : Row314ConditionalInterior.Registered f rs) : rs.all away=true := by
  cases h <;> decide +kernel

def offer (r : Ticket) :=
  let a:=r.gate.form.constant
  let d:=r.gate.form.slope
  decide (Avoids a d 1719926784 1379608498 ∨
    (a=60762034 ∧ d=37748736) ∨
    (a=4656670642 ∧ d=2415919104) ∨
    (a=220197234610 ∧ d=77309411328))

theorem tickets {rs : List Ticket} (h : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all offer=true := by
  cases h <;> decide +kernel

theorem no_direct {b : ℕ} (h : Row314RepriceLower.DirectImages b) :
    b%286654464≠104988754 := by
  cases h <;> exact avoids_at (by decide +kernel) _

theorem no_image {c : ℕ} (h : Row314TwoFamilyLower.SixImages c) :
    c%1719926784≠1379608498 := by
  cases h <;> exact avoids_at (by decide +kernel) _

theorem no_transition {a b : ℕ}
    (h : Row314ConditionalInterior.Transition a b) : ¬InChart b := by
  obtain ⟨_,f,rs,reg,r,mem,t,_,rfl⟩:=h
  have off : away r=true := List.all_eq_true.mp (receipts reg) r mem
  unfold away at off
  exact avoids_at (of_decide_eq_true off) t

theorem parameter {t : ℕ} (h : InChart (G t)) : t%512=409 := by
  unfold InChart G at h
  have eq : 19683*t+512*15788 =
      19683*409+512*((18641790802+11019960576*t)/286654464) := by omega
  have k : 19683*t ≡ 19683*409 [MOD 512] := by
    have a:=congrArg (fun v : ℕ => v%512) eq
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using a
  exact Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 512 19683=1 by decide) k

theorem forced {b : ℕ} (h : InChart b) (sh : Shield b) :
    ∃ n, b=G (409+512*n) ∧ CheapSix (C (409+512*n)) := by
  cases sh with
  | next _ tr => exact (no_transition tr h).elim
  | seed _ q =>
    rcases q with a|⟨c,cheap,f,gs,book,g,mem,t,ec,eb⟩
    · exact (no_direct a h).elim
    have ok : pick f g=true := List.all_eq_true.mp (gates book) g mem
    unfold pick at ok
    rcases (of_decide_eq_true ok).1 with off | ⟨ca,cd,ga,gd⟩
    · rw [eb] at h
      exact (avoids_at off t h).elim
    unfold value at ec eb
    rw [ca,cd] at ec
    rw [ga,gd] at eb
    change b=G t at eb
    change c=C t at ec
    have u:=parameter (eb ▸ h : InChart (G t))
    refine ⟨t/512,?_,?_⟩
    · rw [← show t=409+512*(t/512) by omega]
      exact eb
    rw [← show t=409+512*(t/512) by omega,← ec]
    exact cheap

theorem rule {n j a b q : ℕ} (coprime : Nat.gcd q 729=1)
    (eq : 729*n + q*j = 729*a + q*b) : n ≡ a [MOD q] := by
  apply Nat.ModEq.cancel_left_of_coprime coprime
  have e:=congrArg (fun v : ℕ => v%q) eq
  simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using e

theorem choice {n : ℕ} (off : CheapSix (C (409+512*n))) :
    n%16=9 ∨ n%1024=693 ∨ n%32768=22467 := by
  have h : C (409+512*n)%1719926784=1379608498 := by unfold C;omega
  rcases off with ⟨_,rs,book,r,mem,t,eq⟩|⟨_,c,f,gs,b,g,mem,t,_,eq⟩|img
  · have ok : offer r=true := List.all_eq_true.mp (tickets book) r mem
    unfold offer at ok
    dsimp only at ok
    rcases of_decide_eq_true ok with no|⟨a,d⟩|⟨a,d⟩|⟨a,d⟩
    · rw [eq] at h
      exact (avoids_at no t h).elim
    · unfold value C at eq
      rw [a,d] at eq
      exact .inl (rule (n:=n) (q:=16) (a:=9) (j:=445) (b:=t) (by decide) (by omega))
    · unfold value C at eq
      rw [a,d] at eq
      exact .inr (.inl (rule (n:=n) (q:=1024) (a:=693) (j:=492) (b:=t)
        (by decide) (by omega)))
    unfold value C at eq
    rw [a,d] at eq
    exact .inr (.inr (rule (n:=n) (q:=32768) (a:=22467) (j:=497) (b:=t)
      (by decide) (by omega)))
  · have ok : pick f g=true := List.all_eq_true.mp (gates b) g mem
    unfold pick at ok
    rw [eq] at h
    exact (avoids_at (of_decide_eq_true ok).2 t h).elim
  exact (no_image img h).elim

theorem narrow {b : ℕ} (h : InChart b) (sh : Shield b) : On b := by
  obtain ⟨n,rfl,p⟩:=forced h sh
  rcases choice p with a|a|a
  · exact .inl (.inl ⟨n/16,by unfold A G;omega⟩)
  · exact .inl (.inr ⟨n/1024,by unfold D G;omega⟩)
  exact .inr ⟨n/32768,by unfold G ray;omega⟩

theorem actual {t : ℕ} (h : CheapSix (C t)) : Shield (G t) := by
  have leg : Row314RebookCompSix.LegacyH1 (G t) := by
    refine ⟨by unfold G;omega,b729_504,.of729_504,by decide +kernel,
      b729_504[8],List.getElem_mem ..,?_⟩
    change G t%11019960576=7621830226
    unfold G
    omega
  exact .seed (.seed (.inl leg))
    (.inr ⟨C t,h,⟨5682610,3359232⟩,b729_504,.b729_504,
      b729_504[8],List.getElem_mem ..,t,rfl,rfl⟩)

theorem first (n : ℕ) : Shield (A n) := by
  apply actual
  refine Or.inl ⟨by unfold C;omega,replace243_148,.breplace243_148,
    replace243_148[0],List.getElem_mem ..,445+729*n,?_⟩
  change C (5017+8192*n)=60762034+37748736*(445+729*n)
  unfold C
  omega

theorem second (n : ℕ) : Shield (D n) := by
  apply actual
  refine Or.inl ⟨by unfold C;omega,replace729_676,.breplace729_676,
    replace729_676[0],List.getElem_mem ..,492+729*n,?_⟩
  change C (355225+524288*n)=4656670642+2415919104*(492+729*n)
  unfold C
  omega

theorem classification (b : ℕ) : InChart b ∧ Shield b ↔ On b := by
  constructor
  · exact fun ⟨h,sh⟩ => narrow h sh
  rintro ((⟨n,rfl⟩|⟨n,rfl⟩)|⟨n,rfl⟩)
  · exact ⟨by unfold InChart A G;omega,first n⟩
  · exact ⟨by unfold InChart D G;omega,second n⟩
  exact ⟨by unfold InChart ray;omega,PowerThreadClass.real n⟩

theorem pairwise (j k : ℕ) : A j≠D k ∧ A j≠ray k ∧ D j≠ray k := by
  unfold A D G ray
  omega

theorem base {b : ℕ} (h : InChart b) : b%147456=82 ∧ b%71663616=33325138 := by
  unfold InChart at h
  omega

theorem clear {b : ℕ} (h : InChart b) : ¬Marked b :=
  PowerGate504Mask.unmarked Extra (base h).2

theorem stalled {b : ℕ} (h : InChart b) (extra : ℕ → Prop) :
    Row314FloorSourceJointFrontier.Stalled extra b ↔ On b := by
  have off : ¬Row314NestedSiblingRule.Mark extra b :=
    PowerGate504Mask.unmarked extra (base h).2
  constructor
  · rintro (⟨_,sh⟩|⟨m,_⟩)
    · exact narrow h sh
    exact (off m).elim
  exact fun a => .inl ⟨off,((classification b).mpr a).2⟩

theorem source {h : ℕ} (src : Source h) (c : InChart (parent h)) :
    On (parent h) :=
  (stalled c Extra).mp src.stalled

theorem other {b : ℕ} (h : InChart b) (no : ¬Left b) : Joined b := by
  by_cases sh : Shield b
  · obtain ⟨n,rfl⟩:=(narrow h sh).resolve_left no
    exact PowerThreadLine.connected _
  apply PowerThreadLine.by_old.mpr
  apply (Row314FundedBasin.supports_iff_path ..).mp
  intro P inv low
  have u:=(base h).1
  have own : Row314OwnTwoLift.OwnOne b := by
    unfold Row314OwnTwoLift.OwnOne
    constructor <;> omega
  exact Row314OwnerFloorDiscount.unmarked_unshielded (extra:=Extra)
    inv own sh (clear h) low

theorem residual {h : ℕ} (bad : Separated h) (c : InChart (parent h)) :
    Left (parent h) := by
  by_contra no
  exact bad.2 (other c no)

theorem chart_iff :
    (∀ b, InChart b → Joined b) ↔
      (∀ n, Joined (A n)) ∧ (∀ n, Joined (D n)) := by
  constructor
  · intro all
    exact ⟨fun n => all _ (by unfold InChart A G;omega),
      fun n => all _ (by unfold InChart D G;omega)⟩
  rintro ⟨a,d⟩ b h
  by_cases q : Left b
  · rcases q with ⟨n,rfl⟩|⟨n,rfl⟩
    · exact a n
    exact d n
  exact other h q


theorem left_iff (b : ℕ) :
    Left b ↔ b%90275517038592=55305784000594 ∨
      b%5777633090469888=3914584137400402 := by
  constructor
  · rintro (⟨n,rfl⟩|⟨n,rfl⟩)
    · exact .inl (by unfold A G;omega)
    exact .inr (by unfold D G;omega)
  rintro (a|d)
  · exact .inl ⟨b/90275517038592,by unfold A G;omega⟩
  exact .inr ⟨b/5777633090469888,by unfold D G;omega⟩

theorem occupied {b : ℕ} (h : Left b) : b%1146617856=964952146 := by
  rcases h with ⟨n,rfl⟩|⟨n,rfl⟩
  · unfold A G
    omega
  unfold D G
  omega

theorem restored {b : ℕ} (h : InChart b) (no : b%1146617856≠964952146) :
    Joined b :=
  other h (fun q => no (occupied q))

/-- A cylinder 8192 times as wide as the original chart needs no new paths. -/
theorem extended {b : ℕ} (c : b%1146617856=391643218) : Joined b := by
  apply other (by unfold InChart;omega)
  rintro (⟨n,e⟩|⟨n,e⟩)
  · unfold A G at e
    omega
  unfold D G at e
  omega

theorem entire {b : ℕ} (c : b%1146617856=391643218)
    {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    Below rank P b → Q P b :=
  PowerThreadLine.by_rank.mp (extended c) P inv

theorem outside {h : ℕ} (bad : Separated h) :
    parent h%1146617856≠391643218 :=
  fun a => bad.2 (extended a)

#print axioms gates
#print axioms receipts
#print axioms tickets
#print axioms no_direct
#print axioms no_image
#print axioms no_transition
#print axioms parameter
#print axioms forced
#print axioms rule
#print axioms choice
#print axioms narrow
#print axioms actual
#print axioms first
#print axioms second
#print axioms classification
#print axioms pairwise
#print axioms base
#print axioms clear
#print axioms stalled
#print axioms source
#print axioms other
#print axioms residual
#print axioms chart_iff
#print axioms extended
#print axioms entire
#print axioms outside
#print axioms left_iff
#print axioms occupied
#print axioms restored
end CollatzConjecture.PowerGate504Demand
