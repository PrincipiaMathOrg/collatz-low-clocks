import Collatz.Community.Ledger.Row314RelayLimit

/-!
Price the two implications separately. A directed proof of one
can only use the offered direction at each smaller buyer. Finite
thresholds follow by the invariant label of directed consequences.
-/
namespace CollatzConjecture.Row314RelayArrows
open Row314CriticalTransfer (Inv Valid)
open Row314CommonRank (parent)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)
set_option maxRecDepth 28000
set_option maxHeartbeats 12500000

abbrev Plan := ℕ → Bool → Prop

def left (b : ℕ) (j : Bool) := if j then 9*b-1 else b
def right (b : ℕ) (j : Bool) := if j then b else 9*b-1
def Arrow (P : ℕ → Prop) (b : ℕ) (j : Bool) := P (left b j) → P (right b j)
def All (S : Plan) (P : ℕ → Prop) := ∀ b j, S b j → Arrow P b j
def Prior (S : Plan) (P : ℕ → Prop) (b : ℕ) := ∀ c j, S c j → c< b → Arrow P c j

def Fixed (S : Plan) (n x y : ℕ) :=
  ∀ P : ℕ → Prop, Inv P → (∀ b j, S b j → b≤ n → Arrow P b j) → P x → P y
def FiniteAt (S : Plan) (x y : ℕ) := ∃ n, Fixed S n x y
def Force (S : Plan) (x y : ℕ) := ∀ P : ℕ → Prop, Inv P → All S P → P x → P y

structure Cover (S : Plan) : Prop where
  valid : ∀ b j, S b j → Valid b
  unique : ∀ b j k, S b j → S b k → j=k
  total : ∀ P : ℕ → Prop, Inv P → All S P → ∀ b, Valid b → Q P b

variable {S : Plan} {P : ℕ → Prop} {x y z b c d n : ℕ} {j k : Bool}

theorem joint (a : FiniteAt S x y) (e : FiniteAt S y z) : FiniteAt S x z := by
  obtain ⟨m,p⟩:=a
  obtain ⟨n,q⟩:=e
  refine ⟨max m n,fun P i h u => ?_⟩
  exact q P i (fun b j v l => h b j v (l.trans (le_max_right ..)))
    (p P i (fun b j v l => h b j v (l.trans (le_max_left ..))) u)

theorem invariant (S : Plan) (x : ℕ) : Inv (FiniteAt S x) := by
  intro y
  exact ⟨fun h => joint h ⟨0,fun P i _ => (i y).mp⟩,
    fun h => joint h ⟨0,fun P i _ => (i y).mpr⟩⟩

theorem available (S : Plan) (x : ℕ) : All S (FiniteAt S x) := by
  intro b j h u
  exact joint u ⟨b,fun P _ v => v b j h le_rfl⟩

theorem compact : Force S x y ↔ FiniteAt S x y := by
  constructor
  · exact fun h => h _ (invariant S x) (available S x) ⟨0,fun _ _ _ a => a⟩
  rintro ⟨n,p⟩ P i a
  exact p P i (fun b j v _ => a b j v)

noncomputable def rank (S : Plan) (b : ℕ) (j : Bool) : ℕ := by
  classical
  exact if S b j then b else
    if h : FiniteAt S (left b j) (right b j) then max b (Nat.find h+1) else b

def Below (S : Plan) (P : ℕ → Prop) (b : ℕ) (j : Bool) :=
  ∀ c k, Valid c → rank S c k< rank S b j → Arrow P c k
def Active (S : Plan) (b : ℕ) (j : Bool) :=
  Valid b ∧ ∃ P : ℕ → Prop, Inv P ∧ Below S P b j ∧ ¬Arrow P b j

theorem face (h : S b j) : rank S b j=b := by rw [rank,if_pos h]

theorem receipt (g : Cover S) (v : Valid b) (off : ¬S b j) :
    ∃ n, n< rank S b j ∧ Fixed S n (left b j) (right b j) ∧
      ∀ m, Fixed S m (left b j) (right b j) → n≤ m := by
  classical
  have h : FiniteAt S (left b j) (right b j) := by
    apply compact.mp
    intro P i a
    cases j with
    | false => exact (g.total P i a b v).mp
    | true => exact (g.total P i a b v).mpr
  rw [rank,if_neg off,dif_pos h]
  exact ⟨Nat.find h,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..),Nat.find_spec h,
    fun _ r => Nat.find_min' h r⟩

theorem paid (g : Cover S) (i : Inv P) (v : Valid b) (off : ¬S b j)
    (p : Below S P b j) : Arrow P b j := by
  obtain ⟨n,l,h,_⟩:=receipt g v off
  exact h P i (fun c k a z =>
    p c k (g.valid c k a) ((face a).trans_lt (z.trans_lt l)))

theorem selected (g : Cover S) (a : Active S b j) : S b j := by
  obtain ⟨v,P,i,l,t⟩:=a
  exact Classical.byContradiction fun off => t (paid g i v off l)

theorem different (g : Cover S) (a : Active S b j) (e : Active S c k)
    (h : rank S b j=rank S c k) : b=c ∧ j=k := by
  have x:=selected g a
  have y:=selected g e
  rw [face x,face y] at h
  subst c
  exact ⟨rfl,g.unique b _ _ x y⟩

theorem budget (g : Cover S) (i : Inv P) (a : S b j) :
    Below S P b j ↔ Prior S P b := by
  constructor
  · intro h c k v l
    exact h c k (g.valid c k v) (by rwa [face v,face a])
  intro h c k v l
  rw [face a] at l
  by_cases w : S c k
  · rw [face w] at l
    exact h c k w l
  obtain ⟨m,z,p,_⟩:=receipt g v w
  exact p P i (fun d e q t => h d e q (t.trans_lt (z.trans l)))

def Remaining (S : Plan) (P : ℕ → Prop) :=
  ∀ b j, Active S b j → Prior S P b → Arrow P b j

theorem complete (g : Cover S) (i : Inv P) (s : Remaining S P) :
    ∀ b, Valid b → Q P b := by
  apply g.total P i
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro j z
    have h : Prior S P b := fun c k v t => ih c t k v
    by_contra no
    exact no (s b j ⟨g.valid b j z,P,i,(budget g i z).mpr h,no⟩ h)

theorem open_steps_iff (g : Cover S) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining S ReachesOne := by
  constructor
  · intro done b j a _ _
    have c:=collatz_of_open_steps done.1 done.2
    have v:=a.1.1
    apply c
    unfold right
    split <;> omega
  intro s
  have h:=complete g reachesOne_shortcut_invariant s
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro x _ _
  exact h (parent x) ⟨by unfold parent;omega,by unfold parent;omega⟩

#print axioms joint
#print axioms invariant
#print axioms available
#print axioms compact
#print axioms face
#print axioms receipt
#print axioms paid
#print axioms selected
#print axioms different
#print axioms budget
#print axioms complete
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayArrows
