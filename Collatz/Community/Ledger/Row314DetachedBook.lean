import Collatz.Community.Ledger.Row314SixthOrigin
import Collatz.Community.Ledger.Row314DetachedOwners

namespace CollatzConjecture.Row314DetachedBook
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314RequestTree (Receipt Tree compose)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314CarrySix (Book Edge)
open Row314DetachedOwners (Clear image)
open Row314FootRank (Foot CompanionBook b81_28)
open private legacy from Collatz.Community.Ledger.Row314PromotionFamilies
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 60000
set_option maxHeartbeats 45000000

/-- A page issues genuine receipts for the old price. -/
structure Page where
  caller : Form
  gates : List Gate
  buys : ∀ g ∈ gates, ∀ t, value g.form t%576=82 →
    CheapSix (value caller t) → Shield (value g.form t)

def standard {f : Form} {gs : List Gate} (reg : Book f gs) (known : CompanionBook gs)
    (good : Row314RebookCompSix.seeds gs ≠ Row314RebookCompSix.seeds b81_28) : Page :=
  ⟨f,gs,fun g mem t one => legacy reg known good (u:=t) one g mem rfl⟩

/-- The 81 replacement books use the congruence hull of the old page. -/
def Hull (g : Gate) : Prop := g.form.constant%576≠82 ∨
    ∃ h ∈ b81_28, g.form.slope%h.form.slope=0 ∧
      g.form.constant%h.form.slope=h.form.constant%h.form.slope

instance (g : Gate) : Decidable (Hull g) := by unfold Hull; infer_instance

def broad {f : Form} {gs : List Gate} (reg : Book f gs) (known : Row314WideSix.Chosen gs)
    (fits : ∀ g ∈ gs, g.form.slope%576=0 ∧ Hull g) : Page := by
  refine ⟨f,gs,?_⟩
  intro g mem t one cheap
  have foot : Foot (value g.form t) := by
    obtain ⟨flat,both⟩ := fits g mem
    rcases both with other|⟨h,hm,s,v⟩
    · exact (other ((mod_val g.form t 576 _ rfl flat).symm.trans one)).elim
    exact ⟨b81_28,.of81_28,h,hm,mod_val g.form t _ _ v s⟩
  exact .seed (.seed (.inr (.inl ⟨one,foot,gs,known,g,mem,t,rfl⟩)))
    (.inr ⟨_,cheap,f,gs,reg,g,mem,t,rfl,rfl⟩)

def Genuine (x : Receipt) : Prop := 0<x.gate.slope → ∀ t, value x.target t%576=82 →
  CheapSix (value x.source t) → Shield (value x.target t)

structure Slip where
  row : Receipt
  genuine : Genuine row

/-- The low six bits select a gate, two bits select the stride and
the remaining bits are the offset into that gate's own page. -/
def shift (n : ℕ) : Form :=
  ⟨n/256,if n/64%4=0 then 8192 else if n/64%4=1 then 16384 else 262144⟩

def ticket (p : Page) (n : ℕ) : Slip :=
  if hi : n%64<p.gates.length then
    let g := p.gates[n%64]
    ⟨⟨p.caller,g.form,shift n⟩,by
      intro _ t one cheap
      change value (Row314RequestTree.plug g.form (shift n)) t%576=82 at one
      change CheapSix (value (Row314RequestTree.plug p.caller (shift n)) t) at cheap
      change Shield (value (Row314RequestTree.plug g.form (shift n)) t)
      rw [compose] at one cheap ⊢
      exact p.buys g (List.getElem_mem _) _ one cheap⟩
  else
    ⟨⟨p.caller,⟨0,0⟩,shift n⟩,fun h => (Nat.lt_irrefl _ h).elim⟩

structure File where
  bank : Tree
  issued : ∀ x ∈ bank.items, Genuine x

def L (xs : List Slip) : File := by
  refine ⟨.leaf (xs.map Slip.row),?_⟩
  intro x mem
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  exact s.genuine

def F (d : ℕ) (a b : File) : File := by
  refine ⟨.fork d a.bank b.bank,?_⟩
  intro x mem
  exact (List.mem_append.mp mem).elim (a.issued x) (b.issued x)

def Good (x : Receipt) : Prop :=
  0<x.gate.slope ∧ 0<x.target.slope ∧ x.target.constant%576=82 ∧
    x.target.slope%576=0 ∧ Clear x.source
instance (x : Receipt) : Decidable (Good x) := by unfold Good; infer_instance

def Ready (f : File) : Prop := ∀ x ∈ f.bank.items, Good x
instance (f : File) : Decidable (Ready f) := by unfold Ready; infer_instance

theorem earlier {f : File} (ready : Ready f) {b} (hit : f.bank.Has b) :
    b%576=82 ∧ Shield b := by
  obtain ⟨x,mem,t,rfl⟩ := hit
  obtain ⟨pos,_,one,step,free⟩ := ready x mem
  have h := mod_val x.target t 576 _ one step
  exact ⟨h,f.issued x mem pos t h (Row314DetachedOwners.old (image free.1 t))⟩

theorem combine {d} {f g : File} (l : Ready f) (r : Ready g) : Ready (F d f g) := by
  intro x mem
  exact (List.mem_append.mp mem).elim (l x) (r x)

open Row314RequestTree (incoming separate avoid back)
open Row314RequestedPromotion (Demand)
open Row314DirectDemand (Called)
open Row314RequestedShield (Need)

structure Tests (f : File) : Prop where
  valid : Ready f
  ordered : f.bank.ordered=true
  unique : ∀ w gs, Book w gs → ∀ g∈gs, f.bank.run g.form (incoming w g.form)=true
  direct : ∀ b, Called Need b → ¬f.bank.Has b
  interior : ∀ a b, Row314ConditionalInterior.Transition a b → ¬f.bank.Has b

theorem free {f : File} (tests : Tests f) {b} (hit : f.bank.Has b) : ¬Demand b := by
  intro ask
  cases ask with
  | direct c => exact tests.direct _ c hit
  | carry low edge =>
    obtain ⟨x,mem,t,rfl⟩ := hit
    obtain ⟨w,gs,reg,g,gm,u,rfl,eq⟩ := edge
    obtain ⟨pos,_,_,_,clear⟩ := tests.valid x mem
    rw [back tests.ordered (tests.unique _ _ reg _ gm) mem pos eq] at low
    exact Row314DetachedOwners.no_price clear t low
  | inner _ _ step => exact tests.interior _ _ step hit

/-- A gate from each source image, including both kinds of page. -/
def samples : File := L [
  ticket (broad .w60 .b60 (by decide +kernel)) 25920,
  ticket (standard .b729_166 .of729_166 (by decide +kernel)) 53255,
  ticket (broad .w74 .b74 (by decide +kernel)) 708224,
  ticket (broad .w59 .b59 (by decide +kernel)) 314240]

theorem sample_ok : Ready samples := by decide +kernel

#print axioms sample_ok
#print axioms earlier
#print axioms free
end CollatzConjecture.Row314DetachedBook
