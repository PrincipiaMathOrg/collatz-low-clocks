import Collatz.Community.Ledger.Row314OrbitRank
import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Row314FirstMeet
open Row314CriticalTransfer (Active Inv Valid Distinct)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old original_distinct)
open Row314OrbitSource (Orbit self invariant)
open Row314UnitSingle (Root Early Bridge Plan)
open Row314OrbitRank (Origin Agree rank single root_agree)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxRecDepth 65000
set_option maxHeartbeats 34000000

def Earlier (V : ℕ → ℕ) (b : ℕ) :=
  ∀ c, Valid c → V c < V b → Orbit c (9*c-1)

def Initial (V : ℕ → ℕ) (b : ℕ) :=
  Valid b ∧ Earlier V b ∧ ¬Orbit b (9*b-1)

variable {b c n x y m : ℕ} {V : ℕ → ℕ} {P : ℕ → Prop}

theorem Earlier.below (t : Earlier V b) (inv : Inv P) : Below V P b :=
  fun c p u l => (t c ⟨p,u⟩ l).labels inv

theorem Initial.active (t : Initial V b) : Active V b :=
  ⟨t.1,Orbit b,invariant b,t.2.1.below (invariant b),fun hit => t.2.2 (hit.mp (self b))⟩

theorem Initial.lower (t : Initial V b) (a : Active V c) : V b ≤ V c := by
  obtain ⟨v,P,inv,_,bad⟩ := a
  exact le_of_not_gt (fun l => bad ((t.2.1 _ v l).labels inv))

theorem Initial.unique (t : Initial V b) (u : Initial V c) (s : Distinct V) : b=c :=
  s t.active u.active ((t.lower u.active).antisymm (u.lower t.active))

theorem Initial.bound (t : Initial V b) (r : Root m) {p : Plan} (br : Bridge p m c) :
    V b ≤ V c ∧ (Distinct V → b≠c → V b < V c) := by
  have bad : ¬Q (Orbit m) c := by
    obtain ⟨z,⟨a,u,l⟩,e⟩ := br.labels (invariant m)
    exact fun yes => r.2.2 z a u l ((e.mp yes).mp (self _))
  have v := br.1.1
  have le := le_of_not_gt (fun l => bad ((t.2.1 _ v l).labels (invariant m)))
  refine ⟨le,fun s ne => lt_of_le_of_ne le ?_⟩
  intro e
  have earlier : Earlier V c := fun d vd lt => t.2.1 d vd (lt.trans_eq e.symm)
  exact ne (s t.active ⟨v,Orbit m,invariant m,earlier.below (invariant m),bad⟩ e)

/-- Direct ordinary comparison, without using any paid path. -/
def Split (n x y : ℕ) :=
  (Orbit n x ∧ ∃ z, Early n z ∧ Orbit z y) ∨
  (Orbit n y ∧ ∃ z, Early n z ∧ Orbit z x)

def Test (n x y : ℕ) :=
  ∀ P, Row314CriticalTransfer.Inv P → Agree P n → ((P x ↔ P y) ↔ (P n ↔ P 1))

theorem touch (r : Root n) (h : Test n x y) : ¬(Orbit n x ↔ Orbit n y) := by
  intro e
  exact r.2.2 1 (by decide) (by decide) r.1
    (((h _ (invariant n) (root_agree r)).mp e).mp (self n))

theorem companion (r : Root n) (h : Test n x y) (o : Orbit n x) :
    ∃ z, Early n z ∧ Orbit z y := by
  have no : ¬Orbit n y := fun a => touch r h (iff_of_true o a)
  by_contra miss
  have noEarlier (z : ℕ) (e : Early n z) : ¬Orbit y z :=
    fun a => miss ⟨z,e,a.rev⟩
  have one := noEarlier 1 ⟨by decide,by decide,r.1⟩
  have pri : Agree (Orbit y) n :=
    fun z p u lt => iff_of_false (noEarlier z ⟨p,u,lt⟩) one
  have eq := (h _ (invariant y) pri).mpr (iff_of_false (fun k : Orbit y n => no k.rev) one)
  exact no (o.chain ((eq.mpr (self _)).rev))

theorem split_iff (r : Root n) : Test n x y ↔ Split n x y := by
  constructor
  · intro h
    by_cases l : Orbit n x
    · exact Or.inl ⟨l,companion r h l⟩
    have a : Orbit n y := Classical.byContradiction
      (fun k => touch r h (iff_of_false l k))
    have flip : Test n y x := fun P inv pr => iff_comm.trans (h P inv pr)
    exact Or.inr ⟨a,companion r flip a⟩
  rintro (⟨a,z,⟨p,u,l⟩,c⟩|⟨a,z,⟨p,u,l⟩,c⟩) P inv pr
  · exact iff_congr (a.labels inv).symm ((c.labels inv).symm.trans (pr z p u l))
  exact iff_comm.trans (iff_congr (a.labels inv).symm ((c.labels inv).symm.trans (pr z p u l)))

theorem identify (t : Earlier V b) (q : Origin V b n) : Test n b (9*b-1) := by
  obtain ⟨d,p,l⟩ := q.link single
  intro P inv prior
  have right : Below (rank single) P d := by
    apply (Row314OrbitRank.below_iff single inv d).mpr
    rw [(Row314OrbitRank.at_root q.root p).1]
    exact prior
  exact (l.agreement inv (t.below inv) right).trans (Row314OrbitRank.pinned inv q.root p right)

theorem transfer (t : Earlier V b) (q : Origin V b n)
    (e : ∀ P, Row314CriticalTransfer.Inv P → Below V P b → (Q P b ↔ (P x ↔ P y))) : Split n x y :=
  (split_iff q.root).mp (fun P inv a =>
    (e P inv (t.below inv)).symm.trans (identify t q P inv a))

theorem physical (t : Earlier V b) (q : Origin V b n) : Split n b (9*b-1) :=
  (split_iff q.root).mp (identify t q)

def Least (x n : ℕ) :=
  0 < n ∧ n%3≠0 ∧ Orbit n x ∧ ∀ z, 0 < z → z%3≠0 → Orbit z x → n ≤ z

theorem larger (r : Root n) (t : Split n x y) :
    (Least x n ∧ ∃ z, Early n z ∧ Orbit z y) ∨
    (Least y n ∧ ∃ z, Early n z ∧ Orbit z x) := by
  have min {d} (o : Orbit n d) : Least d n := by
    refine ⟨by have := r.1;omega,r.2.1,o,?_⟩
    exact fun z p u k => le_of_not_gt (fun l => r.2.2 _ p u l (o.chain k.rev))
  rcases t with ⟨l,d⟩|⟨l,d⟩
  · exact Or.inl ⟨min l,d⟩
  exact Or.inr ⟨min l,d⟩

theorem existence (V : ℕ → ℕ) (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ b, Initial V b := by
  classical
  have ex : ∃ k, ∃ c, Valid c ∧ V c=k ∧ ¬Orbit c (9*c-1) := by
    by_contra miss
    apply bad
    apply (Row314OrbitRank.open_steps_iff single).mpr
    intro n d r p _
    have v := (single.right p).1.1
    have e : Orbit d (9*d-1) := Classical.byContradiction
      (fun no => miss ⟨V d,d,v,rfl,no⟩)
    exact e.labels reachesOne_shortcut_invariant
  obtain ⟨b,v,e,k⟩ := Nat.find_spec ex
  refine ⟨b,v,?_,k⟩
  intro d vd lt
  exact Classical.byContradiction (fun no => Nat.find_min ex (lt.trans_eq e) ⟨d,vd,rfl,no⟩)

/-- It suffices to find an ordinary meeting on the higher of the two
component minima, or a return from that minimum to a smaller unit. -/
def Remaining (V : ℕ → ℕ) (G : ℕ → Prop) :=
  ∀ b n, Valid b → G b → Earlier V b → Origin V b n → Split n b (9*b-1) →
    ∃ z, Early n z ∧ Orbit n z

theorem criterion {G : ℕ → Prop} (guard : ∀ ⦃b⦄, Active V b → G b) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining V G := by
  constructor
  · intro done b n _ _ _ q _
    have r := q.root
    have ok := collatz_of_open_steps done.1 done.2
    obtain ⟨i,h⟩ := (reachesOne_iff_shortcut n).mp (ok n (by have := r.1;omega))
    exact ⟨1,⟨by decide,by decide,r.1⟩,i,0,h⟩
  intro solve
  by_contra bad
  obtain ⟨b,t⟩ := existence V bad
  obtain ⟨n,q,_⟩ := Row314OrbitRank.assigned t.active
  obtain ⟨z,⟨p,u,l⟩,o⟩ := solve b n t.1 (guard t.active) t.2.1 q (physical t.2.1 q)
  exact q.root.2.2 z p u l o

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining old Row314CommonSparse.Guarded :=
  criterion (fun _ a => Row314CommonSparse.guarded a)

theorem sparse_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Remaining Row314CommonSparse.cost Row314CommonSparse.Needed :=
  criterion (fun _ a => Row314CommonSparse.needed a)

#print axioms Initial.bound
#print axioms split_iff
#print axioms identify
#print axioms transfer
#print axioms physical
#print axioms larger
#print axioms existence
#print axioms criterion
#print axioms open_steps_iff
#print axioms sparse_iff
end CollatzConjecture.Row314FirstMeet
