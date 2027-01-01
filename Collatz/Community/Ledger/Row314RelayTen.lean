import Collatz.Community.Ledger.Row314RelayOdd

/-!
An individual valid comparison realizes an entire vertical step of
length two. The price calculation uses only validity of the new
buyers. It includes separate links to the original and 20-gate ranks.
-/
namespace CollatzConjecture.Row314RelayTen
open Row314CriticalTransfer (Inv Valid Active Link Distinct exists_link)
open Row314CriticalOriginal (old original_distinct two_original)
open Row314RelayLimit (All FiniteAt Fixed Force Prior face physical compact)
open Row314RelayLattice (F E)
open Row314RelayPositive (B)
open Row314CommonRank (Below parent)
open Row314RelayInterval (contact)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)
set_option maxRecDepth 32000
set_option maxHeartbeats 11500000

variable {P K : ℕ → Prop} {u v b d : ℕ} {r : ℕ → ℕ}

def D (u : ℕ) := 10+18874368*u
def Step (P : ℕ → Prop) (u : ℕ) := F P u ↔ F P (9*u)
def Ask (K : ℕ → Prop) (b : ℕ) := ∃ u, K u ∧ b=D u
def Enough (K : ℕ → Prop) :=
  ∀ P : ℕ → Prop, Inv P → (∀ u, K u → Step P u) → ∀ b, Valid b → Q P b
noncomputable abbrev rank (K : ℕ → Prop) := Row314RelayLimit.rank (Ask K)

theorem step (i : Inv P) (u : ℕ) : Q P (D u) ↔ Step P u := by
  have l : P (10+18874368*u) ↔ P (1+177147*u) :=
    contact (x:=⟨10,18874368⟩) (y:=⟨1,177147⟩) (i:=21) (j:=0) i (by decide +kernel) u
  have h : P (89+169869312*u) ↔ P (1+1594323*u) :=
    contact (x:=⟨89,169869312⟩) (y:=⟨1,1594323⟩) (i:=21) (j:=0) i (by decide +kernel) u
  unfold Q Step D F
  rw [show 9*(10+18874368*u)-1=89+169869312*u by omega,
    show 177147*(9*u)=1594323*u by omega]
  exact iff_congr l h

theorem valid (a : Ask K d) : Valid d := by
  obtain ⟨u,_,rfl⟩:=a
  unfold D
  constructor <;> omega

theorem residue (a : Ask K d) : d%576=10 := by
  obtain ⟨u,_,rfl⟩:=a
  unfold D
  omega

theorem total (h : Enough K) (v : Valid b) : Force (Ask K) b (9*b-1) :=
  fun P i a => h P i (fun u g => (step i u).mp (a _ ⟨u,g,rfl⟩)) b v

theorem receipt (h : Enough K) (v : Valid b) (off : ¬Ask K b) :
    ∃ n, n< rank K b ∧ Fixed (Ask K) n b (9*b-1) := by
  classical
  have w : FiniteAt (Ask K) b (9*b-1) := compact.mp (total h v)
  unfold rank Row314RelayLimit.rank
  rw [if_neg off,dif_pos w]
  exact ⟨Nat.find w,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..),Nat.find_spec w⟩

theorem paid (h : Enough K) (i : Inv P) (v : Valid b) (off : ¬Ask K b)
    (l : Below (rank K) P b) : Q P b := by
  obtain ⟨n,lt,bill⟩:=receipt h v off
  apply bill P i
  intro y s a
  have t:=valid s
  exact l _ t.1 t.2 ((face s).trans_lt (a.trans_lt lt))

theorem active (h : Enough K) (a : Active (rank K) b) : Ask K b := by
  by_contra off
  obtain ⟨v,P,i,l,no⟩:=a
  exact no (paid h i v off l)

theorem distinct (h : Enough K) : Distinct (rank K) := by
  intro x y a b e
  unfold rank at e
  rw [face (active h a),face (active h b)] at e
  exact e

theorem budget (h : Enough K) (i : Inv P) (f : K u) :
    Below (rank K) P (D u) ↔ ∀ v, K v → v< u → Step P v := by
  have c : Ask K (D u) := ⟨u,f,rfl⟩
  constructor
  · intro l y s g
    have a : Ask K (D y) := ⟨y,s,rfl⟩
    have p:=valid a
    apply (step i y).mp
    apply l _ p.1 p.2
    unfold rank
    rw [face a,face c]
    unfold D
    omega
  intro p
  have r : Prior (Ask K) P (D u) := by
    rintro _ ⟨v,g,rfl⟩ l
    exact (step i _).mpr (p v g (by unfold D at l;omega))
  intro y pos a lt
  unfold rank at lt
  rw [face c] at lt
  by_cases s : Ask K y
  · exact r _ s ((physical (Ask K) y).trans_lt lt)
  obtain ⟨n,small,bill⟩:=receipt h ⟨pos,a⟩ s
  exact bill P i (fun d e cut => r d e (cut.trans_lt (small.trans lt)))

def FromRank (K : ℕ → Prop) (r : ℕ → ℕ) (d : ℕ) :=
  ∃ b, Link r b (rank K) d ∧ r b< r d ∧ d≤ rank K b

theorem earlier (f : Ask K d) (a : Active (rank K) d) (t : Distinct r)
    (q : ¬Active r d) : FromRank K r d := by
  obtain ⟨b,w,_⟩:=exists_link a t
  have cheap : r b< r d := by
    rcases w.flip.first_cost.eq_or_lt with e|lt
    · obtain ⟨R,j,l,z,deny⟩:=w.flip.separated
      exact (q ⟨w.first,R,j,fun y p u s => l y p u (s.trans_eq e.symm),
        fun ok => deny ((w.flip.agreement j l z).mpr ok)⟩).elim
    exact lt
  exact ⟨b,w.flip,cheap,(face f).symm.trans_le w.first_cost⟩

def Need (K : ℕ → Prop) (u : ℕ) :=
  K u ∧ FromRank K old (D u) ∧ FromRank K Row314RelayCenters.rank (D u)

theorem necessary (h : Enough K) (a : Active (rank K) d) :
    ∃ u, d=D u ∧ Need K u := by
  have f:=active h a
  have t:=residue f
  obtain ⟨u,z,rfl⟩:=f
  have g : Ask K (D u) := ⟨_,z,rfl⟩
  refine ⟨u,rfl,z,earlier g a original_distinct ?_,
    earlier g a (Row314RelayLimit.distinct Row314RelayCenters.cover) ?_⟩
  · intro q
    have:=(two_original q).1
    omega
  intro q
  obtain ⟨v,_,e⟩:=(Row314RelayCenters.active q).1
  unfold B at e
  omega

def Remaining (K P : ℕ → Prop) :=
  ∀ u, Need K u → (∀ v, K v → v< u → Step P v) → Step P u

theorem all_valid (h : Enough K) (i : Inv P) (solve : Remaining K P) :
    ∀ b, Valid b → Q P b := by
  have r (k : ℕ) : ∀ d, Valid d → rank K d=k → Q P d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d v e
      have l : Below (rank K) P d := fun c p u t => ih _ (t.trans_eq e) c ⟨p,u⟩ rfl
      by_contra no
      obtain ⟨u,rfl,a⟩:=necessary h (d:=d) ⟨v,P,i,l,no⟩
      exact no ((step i u).mpr (solve u a ((budget h i a.1).mp l)))
  exact fun d v => r _ d v rfl

theorem open_steps_iff (h : Enough K) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining K ReachesOne := by
  constructor
  · intro done u _ _
    have ok:=collatz_of_open_steps done.1 done.2
    exact iff_of_true (ok (1+177147*u) (by omega)) (ok (1+177147*(9*u)) (by omega))
  intro solve
  have gates:=all_valid h reachesOne_shortcut_invariant solve
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro x _ _
  exact gates (parent x) ⟨by unfold parent;omega,by unfold parent;omega⟩

#print axioms step
#print axioms valid
#print axioms residue
#print axioms total
#print axioms receipt
#print axioms paid
#print axioms active
#print axioms distinct
#print axioms budget
#print axioms earlier
#print axioms necessary
#print axioms all_valid
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayTen
