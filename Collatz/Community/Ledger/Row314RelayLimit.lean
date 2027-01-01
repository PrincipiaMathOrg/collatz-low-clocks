import Collatz.Community.Ledger.Row314RelayBridge

/-!
From unpriced implications for all invariant predicates to one integer rank.
The only use of unbounded support is to prove the existence of a finite
threshold. The induction itself calls only strictly earlier comparisons.
-/
namespace CollatzConjecture.Row314RelayLimit
open Row314CriticalTransfer (Inv Valid Active Link Distinct exists_link)
open Row314CriticalOriginal (old original_distinct two_original)
open Row314RelayTicket (Clean outside residual)
open Row314RelayBridge (Row unit)
open Row314CommonRank (Below parent)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

variable {P S D : ℕ → Prop} {x y z b c d n m : ℕ}

def All (S P : ℕ → Prop) := ∀ b, S b → Q P b
def Force (S : ℕ → Prop) (x y : ℕ) :=
  ∀ P : ℕ → Prop, Inv P → All S P → (P x ↔ P y)

def Fixed (S : ℕ → Prop) (n x y : ℕ) :=
  ∀ P : ℕ → Prop, Inv P → (∀ b, S b → b≤n → Q P b) → (P x ↔ P y)

def FiniteAt (S : ℕ → Prop) (x y : ℕ) := ∃ n, Fixed S n x y

theorem weaken (a : Fixed S n x y) (l : n ≤ m) : Fixed S m x y :=
  fun P i p => a P i (fun b v h => p b v (h.trans l))

theorem join_finite (a : FiniteAt S x y) (b : FiniteAt S y z) : FiniteAt S x z := by
  obtain ⟨k,h⟩:=a
  obtain ⟨l,w⟩:=b
  exact ⟨max k l,fun P i p =>
    (weaken h (le_max_left k l) P i p).trans (weaken w (le_max_right k l) P i p)⟩

theorem same (S : ℕ → Prop) (x : ℕ) : FiniteAt S x x :=
  ⟨0,fun _ _ _ => Iff.rfl⟩

theorem turn {S : ℕ → Prop} (a : FiniteAt S x y) : FiniteAt S y x := by
  obtain ⟨k,h⟩:=a
  exact ⟨k,fun P i p => (h P i p).symm⟩

theorem consistent (a : FiniteAt S y z) : FiniteAt S x y ↔ FiniteAt S x z :=
  ⟨fun p => join_finite p a,fun p => join_finite p (turn a)⟩

theorem invariant (S : ℕ → Prop) (x : ℕ) : Inv (FiniteAt S x) :=
  fun y => consistent ⟨0,fun P i _ => i y⟩

theorem available (S : ℕ → Prop) (x : ℕ) : All S (FiniteAt S x) :=
  fun b h => consistent ⟨b,fun P _ p => p b h le_rfl⟩

theorem compact : Force S x y ↔ FiniteAt S x y := by
  constructor
  · exact fun h => (h _ (invariant S x) (available S x)).mp (same S x)
  rintro ⟨n,h⟩ P i a
  exact h P i (fun b t _ => a b t)

/-- The support contains clean row-224 inputs. For each valid comparison,
its sufficiency must be proved for every invariant label. -/
structure Cover (S : ℕ → Prop) : Prop where
  sound : ∀ d, S d → Clean d
  total : ∀ b, Valid b → Force S b (9*b-1)

noncomputable def rank (S : ℕ → Prop) (d : ℕ) : ℕ := by
  classical
  exact if S d then d else
    if h : FiniteAt S d (9*d-1) then max d (Nat.find h+1) else d

def Prior (S P : ℕ → Prop) (d : ℕ) := ∀ y, S y → y<d → Q P y

theorem face (a : S d) : rank S d=d := by rw [rank,if_pos a]

theorem physical (S : ℕ → Prop) (d : ℕ) : d≤rank S d := by
  classical
  rw [rank]
  split
  · exact le_rfl
  split
  · exact le_max_left ..
  exact le_rfl

theorem receipt (h : Cover S) (v : Valid b) (off : ¬S b) :
    ∃ n, n<rank S b ∧ Fixed S n b (9*b-1) ∧
      ∀ j, Fixed S j b (9*b-1) → n≤j := by
  classical
  have w : FiniteAt S b (9*b-1) := compact.mp (h.total b v)
  rw [rank,if_neg off,dif_pos w]
  exact ⟨Nat.find w,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..),
    Nat.find_spec w,fun _ e => Nat.find_min' w e⟩

theorem paid (h : Cover S) (i : Inv P) (v : Valid b) (off : ¬S b)
    (l : Below (rank S) P b) : Q P b := by
  obtain ⟨n,lt,pay,_⟩:=receipt h v off
  apply pay P i
  intro y s u
  have t:=unit (h.sound y s).1
  exact l _ t.1 t.2 ((face s).trans_lt (u.trans_lt lt))

theorem active (h : Cover S) (a : Active (rank S) b) : S b := by
  by_contra off
  obtain ⟨v,P,i,l,no⟩:=a
  exact no (paid h i v off l)

theorem distinct (h : Cover S) : Distinct (rank S) := by
  intro x y a b e
  rw [face (active h a),face (active h b)] at e
  exact e

theorem budget (h : Cover S) (i : Inv P) (f : S b) :
    Below (rank S) P b ↔ Prior S P b := by
  constructor
  · intro l y s v
    have p:=unit (h.sound y s).1
    apply l y p.1 p.2
    rwa [face s,face f]
  intro p y pos u lt
  rw [face f] at lt
  by_cases s : S y
  · exact p _ s ((physical S y).trans_lt lt)
  obtain ⟨n,small,bill,_⟩:=receipt h ⟨pos,u⟩ s
  exact bill P i (fun d e cut => p d e (cut.trans_lt (small.trans lt)))

theorem height_one (h : Cover S) (m : b%576=82) (i : Inv P)
    (l : Below (rank S) P b) : Q P b := by
  refine paid h i ⟨by omega,by omega⟩ ?_ l
  intro a
  have r : b%288=244 := (h.sound _ a).1
  omega

def Need (S : ℕ → Prop) (d : ℕ) : Prop :=
  S d ∧ (∀ J, WalletUnifiedResidual.Residual J d) ∧ WalletBottomFork.Outside d ∧
    ¬Active old d ∧
    ∃ b, Link old b (rank S) d ∧ b%576=82 ∧ old b<old d ∧ d≤rank S b

theorem necessary (h : Cover S) (a : Active (rank S) d) : Need S d := by
  obtain ⟨b,w,_⟩:=exists_link a original_distinct
  have f:=active h a
  have s:=h.sound _ f
  obtain ⟨P,i,_,no⟩:=a.2
  have cheap : old b<old d := by
    rcases w.flip.first_cost.eq_or_lt with e|lt
    · obtain ⟨R,j,l,r,deny⟩:=w.flip.separated
      have v : Active old d :=
        ⟨w.first,R,j,fun y p u t => l y p u (t.trans_eq e.symm),
          fun ok => deny ((w.flip.agreement j l r).mpr ok)⟩
      exact (Row314RelayOnly.old_paid s.1 v).elim
    exact lt
  exact ⟨f,residual s i no,outside s.1,Row314RelayOnly.old_paid s.1,b,w.flip,
    (two_original w.flip.active).1,cheap,(face f).symm.trans_le w.first_cost⟩

theorem unique (h : Cover S) (a : Active old b) :
    ∃! d, Link old b (rank S) d ∧ Need S d := by
  obtain ⟨d,w,u⟩:=exists_link a (distinct h)
  exact ⟨d,⟨w,necessary h w.flip.active⟩,fun _ t => u _ t.1⟩

def Remaining (S P : ℕ → Prop) := ∀ d, Need S d → Prior S P d → Q P d

theorem all_valid (g : Cover S) (i : Inv P) (solve : Remaining S P) :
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

theorem open_steps_iff (g : Cover S) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining S ReachesOne := by
  constructor
  · intro done d h _
    have ok := collatz_of_open_steps done.1 done.2
    have p := (unit (g.sound d h.1).1).1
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

#print axioms weaken
#print axioms join_finite
#print axioms same
#print axioms turn
#print axioms consistent
#print axioms invariant
#print axioms available
#print axioms compact
#print axioms face
#print axioms physical
#print axioms receipt
#print axioms paid
#print axioms active
#print axioms distinct
#print axioms budget
#print axioms height_one
#print axioms necessary
#print axioms unique
#print axioms all_valid
#print axioms open_steps_iff
#print axioms sparse
end CollatzConjecture.Row314RelayLimit
