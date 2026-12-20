import Collatz.Community.Ledger.Row314RelayStock
import Collatz.Community.Ledger.Row314RelayBridge
import Collatz.Community.Ledger.WalletSinglePaths

/-!
The row 532 signed pivot. At B=532+576t, the normalized arms
are X=25+27t and 81X-5. Define J=9X+31. When 2^27 divides J,
both arms enter negative-one prefixes, offset by four levels.
Use two actual 532 buyers per level. No infinite-orbit premise.
-/
namespace CollatzConjecture.Row314RelayAway
open Row314RelayInterval (Contact contact)
open ThreeHeightSixGateCertificates (Form value upper)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CommonRank (Below parent)
open Row314CriticalTransfer (Inv Valid Active Link Distinct exists_link)
open Row314CriticalOriginal (old original_distinct two_original)
open Row314RelayTicket (Clean outside residual)
open Row314RelayBridge (Row unit)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxRecDepth 65000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 8192

variable {P S : ℕ → Prop} {x b c d z t : ℕ}

def Single (d : ℕ) : Prop := d%576=532
def Pivot (b : ℕ) : Prop := b%77309411328=47403713044
def Off (d : ℕ) : Prop := Single d ∧ ¬Pivot d

theorem pivot_iff (t : ℕ) :
    Pivot (532+576*t) ↔ (256+243*t)%134217728=0 := by
  unfold Pivot
  have eq : (532+576*t)%77309411328=47403713044 ↔ t%134217728=82298112 := by omega
  rw [eq]
  constructor
  · intro hit
    have v : t ≡ 82298112 [MOD 134217728] := hit
    have z : 256+243*t ≡ 256+243*82298112 [MOD 134217728] :=
      (v.mul_left 243).add_left 256
    exact z
  intro hit
  have v : 256+243*t ≡ 256+243*82298112 [MOD 134217728] := hit
  have h : t ≡ 82298112 [MOD 134217728] := Nat.ModEq.cancel_left_of_coprime
    (show Nat.gcd 134217728 243=1 by decide +kernel) (Nat.ModEq.add_left_cancel' 256 v)
  exact h

theorem narrow (h : Single d) : Clean d := by
  unfold Single at h
  unfold Clean Row
  constructor <;> omega

def G (x : ℕ) := 9437184*x-44

theorem outside_pivot (p : 0<x) : Off (G x) := by
  unfold Off Single Pivot G
  constructor <;> omega

abbrev F₈ : Form := ⟨75497428,75497472⟩
abbrev F₉ : Form := ⟨84934612,84934656⟩

/-- The two high arms meet at their negative-seven phase. -/
theorem change_level (i : Inv P) (p : 0<x)
    (a : Q P (G (8*x))) (b : Q P (G (9*x))) :
    P (1162261467*x-1) ↔ P (387420489*x-1) := by
  let u := x-1
  have c := contact (x:=F₈) (y:=⟨1162261466,1162261467⟩)
    (i:=23) (j:=0) i (by decide +kernel) u
  have d := contact (x:=F₉) (y:=⟨387420488,387420489⟩)
    (i:=20) (j:=0) i (by decide +kernel) u
  have e := contact (x:=upper F₈) (y:=upper F₉)
    (i:=23) (j:=20) i (by decide +kernel) u
  have l : value F₈ u=G (8*x) := by simp only [value,F₈,G,u];omega
  have r : value F₉ u=G (9*x) := by simp only [value,F₉,G,u];omega
  rw [upper_value F₈ u (by decide),upper_value F₉ u (by decide),l,r] at e
  rw [l,show value ⟨1162261466,1162261467⟩ u=1162261467*x-1 by simp only [value,u];omega] at c
  rw [r,show value ⟨387420488,387420489⟩ u=387420489*x-1 by simp only [value,u];omega] at d
  exact c.symm.trans (a.trans (e.trans (b.symm.trans d)))

theorem adjacent (i : Inv P) (p : 0<x) :
    P (387420489*(2*x)-1) ↔ P (1162261467*x-1) := by
  have h := contact (x:=⟨774840977,774840978⟩) (y:=⟨1162261466,1162261467⟩)
    (i:=1) (j:=0) i (by decide +kernel) (x-1)
  rw [show 387420489*(2*x)-1=value ⟨774840977,774840978⟩ (x-1) by simp only [value];omega,
    show 1162261467*x-1=value ⟨1162261466,1162261467⟩ (x-1) by simp only [value];omega]
  exact h

def Eight (z x : ℕ) : Prop :=
  x=8*z ∨ x=9*z ∨ x=16*z ∨ x=18*z ∨ x=32*z ∨ x=36*z ∨ x=64*z ∨ x=72*z

theorem four_levels (i : Inv P) (p : 0<z) (a : ∀ x, Eight z x → Q P (G x)) :
    P (1162261467*(8*z)-1) ↔ P (387420489*z-1) := by
  have s : ∀ x, x=z ∨ x=2*z ∨ x=4*z ∨ x=8*z →
      (P (1162261467*x-1) ↔ P (387420489*x-1)) := by
    intro x h
    exact change_level i (by omega)
      (a _ (by unfold Eight;omega)) (a _ (by unfold Eight;omega))
  have a₄:=adjacent i (x:=4*z) (by omega)
  have a₂:=adjacent i (x:=2*z) (by omega)
  rw [show 2*(4*z)=8*z by omega] at a₄
  rw [show 2*(2*z)=4*z by omega] at a₂
  exact (s (8*z) (by omega)).trans (a₄.trans
    ((s (4*z) (by omega)).trans (a₂.trans
      ((s (2*z) (by omega)).trans ((adjacent i p).trans (s z (by omega)))))))

abbrev B : Form := ⟨47403713044,77309411328⟩
def Z (t : ℕ) := 149+243*t

theorem root (i : Inv P) (t : ℕ) (a : ∀ x, Eight (Z t) x → Q P (G x)) :
    Q P (value B t) := by
  have l := contact (x:=B) (y:=⟨1162261467*(8*149)-1,1162261467*(8*243)⟩)
    (i:=30) (j:=0) i (by decide +kernel) t
  have r := contact (x:=upper B) (y:=⟨387420489*149-1,387420489*243⟩)
    (i:=33) (j:=0) i (by decide +kernel) t
  rw [upper_value B t (by decide)] at r
  have w:=four_levels (z:=Z t) i (by unfold Z;omega) a
  rw [show 1162261467*(8*Z t)-1=value ⟨1162261467*(8*149)-1,1162261467*(8*243)⟩ t by
        simp only [value,Z];omega,
      show 387420489*Z t-1=value ⟨387420489*149-1,387420489*243⟩ t by
        simp only [value,Z];omega] at w
  exact l.trans (w.trans r.symm)

theorem price (h : Eight (Z t) x) :
    Off (G x) ∧ 1024*G x≤2187*value B t+118564 := by
  unfold Eight Z at h
  refine ⟨outside_pivot (by omega),?_⟩
  simp only [value,B,G]
  omega

theorem tight (t : ℕ) :
    1024*G (72*Z t)=2187*value B t+118564 := by
  simp only [value,B,G,Z]
  omega

theorem escape (i : Inv P) (p : Pivot b)
    (all : ∀ y, Off y → 1024*y≤2187*b+118564 → Q P y) : Q P b := by
  have h : b=value B (b/77309411328) := by
    unfold Pivot at p
    simp only [value,B]
    omega
  rw [h] at all ⊢
  exact root i _ fun x m => all _ (price m).1 (price m).2

/-- Allow a choice of which extra clean row-224 buyers retain face price. -/
structure Menu (S : ℕ → Prop) : Prop where
  includeOff : ∀ x, Off x → S x
  sound : ∀ x, S x → Clean x ∧ ¬Pivot x

def Both (x : ℕ) : Prop := Clean x ∧ ¬Pivot x

theorem offMenu : Menu Off :=
  ⟨fun _ h => h,fun _ h => ⟨narrow h.1,h.2⟩⟩

theorem bothMenu : Menu Both :=
  ⟨offMenu.sound,fun _ h => h⟩

noncomputable def rank (S : ℕ → Prop) (b : ℕ) : ℕ := by
  classical
  exact if S b then 1024*b else if Pivot b then 2187*b+118565
    else (2187*2097152)*b+118566

def Prior (S P : ℕ → Prop) (b : ℕ) :=
  ∀ d, S d → d<b → Q P d

theorem face (a : S d) : rank S d=1024*d := by rw [rank,if_pos a]

theorem high (g : Menu S) (h : Pivot b) : rank S b=2187*b+118565 := by
  rw [rank,if_neg (fun m => (g.sound b m).2 h),if_pos h]

theorem earlier (g : Menu S) (y : Single d) :
    rank S d≤2187*d+118565 := by
  by_cases h : Pivot d
  · exact (high g h).le
  rw [face (g.includeOff d ⟨y,h⟩)]
  omega

theorem closed (g : Menu S) (h : Pivot b) (i : Inv P) (l : Below (rank S) P b) :
    Q P b := by
  apply escape i h
  intro y o v
  have m:=unit (narrow o.1).1
  apply l y m.1 m.2
  rw [face (g.includeOff y o),high g h]
  omega

theorem purchases (g : Menu S) (i : Inv P) (l : Below (rank S) P b)
    (u : Valid c) (cost : 2187*2097152*c+118565<rank S b) : Q P c := by
  obtain ⟨ys,_,gates,solve⟩ := WalletSinglePaths.cover c u.2
  apply solve P i
  intro y m
  obtain ⟨row,_,hi⟩ := gates y m
  have p:=unit (narrow row).1
  have cap:=earlier g (show Single y from row)
  apply l y p.1 p.2
  change y≤2097152*c at hi
  omega

theorem active (g : Menu S) (a : Active (rank S) b) : S b := by
  obtain ⟨v,P,i,l,no⟩ := a
  by_contra h
  by_cases mark : Pivot b
  · exact no (closed g mark i l)
  apply no
  apply purchases g i l v
  rw [rank,if_neg h,if_neg mark]
  omega

theorem transfer (g : Menu S) (v : Valid b) (h : ¬S b) (i : Inv P)
    (l : Below (rank S) P b) : Q P b := by
  by_contra no
  exact h (active g ⟨v,P,i,l,no⟩)

theorem height_one (g : Menu S) (h : b%576=82) (i : Inv P)
    (l : Below (rank S) P b) : Q P b := by
  refine transfer g ⟨by omega,by omega⟩ ?_ i l
  intro m
  have z : b%288=244 := (g.sound b m).1.1
  omega

theorem distinct (g : Menu S) : Distinct (rank S) := by
  intro b d u v e
  rw [face (active g u),face (active g v)] at e
  omega

theorem budget (g : Menu S) (i : Inv P) (h : S d) :
    Below (rank S) P d ↔ Prior S P d := by
  constructor
  · intro l y t v
    have r:=unit (g.sound y t).1.1
    apply l y r.1 r.2
    rw [face h,face t]
    omega
  intro p
  have r (k : ℕ) (small : k<rank S d) : ∀ y, Valid y → rank S y=k → Q P y := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro y v e
      by_cases t : S y
      · rw [face t] at e
        rw [face h] at small
        exact p _ t (by omega)
      apply transfer g v t i
      intro c pos unit lt
      exact ih _ (lt.trans_eq e) ((lt.trans_eq e).trans small) c ⟨pos,unit⟩ rfl
  exact fun y pos u t => r _ t _ ⟨pos,u⟩ rfl

def Need (S : ℕ → Prop) (d : ℕ) : Prop :=
  S d ∧ (∀ J, WalletUnifiedResidual.Residual J d) ∧ WalletBottomFork.Outside d ∧
    ¬Pivot d ∧ ¬Active old d ∧
    ∃ b, Link old b (rank S) d ∧ b%576=82 ∧ old b<old d ∧
      1024*d≤2187*2097152*b+118565

theorem necessary (g : Menu S) (a : Active (rank S) d) : Need S d := by
  obtain ⟨b,w,_⟩ := exists_link a original_distinct
  have f:=active g a
  have h:=(g.sound d f).1
  obtain ⟨P,i,_,no⟩ := a.2
  have b0:=(two_original w.flip.active).1
  have cheaper : old b<old d := by
    rcases w.flip.first_cost.eq_or_lt with e|lt
    · obtain ⟨R,j,l,r,deny⟩ := w.flip.separated
      have v : Active old d :=
        ⟨w.first,R,j,fun y p u t => l y p u (t.trans_eq e.symm),
          fun ok => deny ((w.flip.agreement j l r).mpr ok)⟩
      exact (Row314RelayOnly.old_paid h.1 v).elim
    exact lt
  refine ⟨f,residual h i no,outside h.1,(g.sound _ f).2,Row314RelayOnly.old_paid h.1,
    b,w.flip,b0,cheaper,?_⟩
  obtain ⟨R,j,l,r,deny⟩:=w.flip.separated
  by_contra! big
  exact deny (purchases g j r w.second (by rw [face f];omega))

theorem unique (g : Menu S) (a : Active old b) :
    ∃! d, Link old b (rank S) d ∧ Need S d := by
  obtain ⟨d,h,u⟩ := exists_link a (distinct g)
  exact ⟨d,⟨h,necessary g h.flip.active⟩,fun _ v => u _ v.1⟩

def Remaining (S P : ℕ → Prop) : Prop :=
  ∀ d, Need S d → Prior S P d → Q P d

theorem all_valid (g : Menu S) (i : Inv P) (solve : Remaining S P) :
    ∀ b, Valid b → Q P b := by
  have h (k : ℕ) : ∀ d, Valid d → rank S d=k → Q P d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d v eq
      have l : Below (rank S) P d := fun c p u t => ih _ (t.trans_eq eq) c ⟨p,u⟩ rfl
      by_contra no
      have a : Active (rank S) d := ⟨v,P,i,l,no⟩
      exact no (solve d (necessary g a) ((budget g i (active g a)).mp l))
  exact fun d v => h _ d v rfl

theorem open_steps_iff (g : Menu S) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining S ReachesOne := by
  constructor
  · intro done d h _
    have ok := collatz_of_open_steps done.1 done.2
    have p := (unit (g.sound d h.1).1.1).1
    exact iff_of_true (ok _ p) (ok (9*d-1) (by omega))
  intro solve
  have gates := all_valid g reachesOne_shortcut_invariant solve
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro h _ _
  exact gates (parent h) ⟨by unfold parent;omega,by unfold parent;omega⟩

theorem sparse (S : ℕ → Prop) :
    PairedWalk.Sparse (Need S) := by
  have late : WalletDeadlinePairs.Diverges (fun k => k) :=
    fun n => ⟨n,fun _ l => l⟩
  exact (WalletUnifiedResidual.sparse _ late).subset (fun _ h => h.2.1 _)

theorem only532 :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining Off ReachesOne :=
  open_steps_iff offMenu

theorem both224 :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining Both ReachesOne :=
  open_steps_iff bothMenu

#print axioms pivot_iff
#print axioms narrow
#print axioms outside_pivot
#print axioms change_level
#print axioms adjacent
#print axioms four_levels
#print axioms root
#print axioms price
#print axioms tight
#print axioms escape
#print axioms offMenu
#print axioms bothMenu
#print axioms face
#print axioms high
#print axioms earlier
#print axioms closed
#print axioms purchases
#print axioms active
#print axioms transfer
#print axioms height_one
#print axioms distinct
#print axioms budget
#print axioms necessary
#print axioms unique
#print axioms all_valid
#print axioms open_steps_iff
#print axioms sparse
#print axioms only532
#print axioms both224
end CollatzConjecture.Row314RelayAway
