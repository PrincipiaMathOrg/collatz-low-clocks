import Collatz.Community.Ledger.Row314WideRank
import Mathlib.Data.Fintype.Card

namespace CollatzConjecture.Row314PathLevel
open Row314OrbitSource (Orbit self invariant)
open Row314CriticalTransfer (Inv Valid)
open ThreeLowPairRank (Q)
set_option maxRecDepth 32000
set_option maxHeartbeats 45000000

def Admits (d : ℕ) := Valid d ∧ d%72≠10

/-- A comparison costs at least one tick more than the side already
reached. A shortcut orbit costs nothing. The initial 100 is a scale. -/
def Within : ℕ → ℕ → Prop
  | 0, x => Orbit x 1
  | k+1, x => Orbit x 1 ∨ ∃ d, Admits d ∧ 100*d ≤ k+1 ∧
      ((Orbit x d ∧ Within k (9*d-1)) ∨ (Orbit x (9*d-1) ∧ Within k d))

variable {k j x y d z : ℕ}

theorem arrive (q : Orbit x y) (h : Within k y) : Within k x := by
  cases k with
  | zero => exact q.chain h
  | succ k =>
    rw [Within] at h ⊢
    rcases h with a|⟨d,e,l,p⟩
    · exact .inl (q.chain a)
    refine .inr ⟨d,e,l,?_⟩
    rcases p with ⟨o,w⟩|⟨o,w⟩
    · exact .inl ⟨q.chain o,w⟩
    exact .inr ⟨q.chain o,w⟩

theorem inv (k : ℕ) : Inv (Within k) := by
  intro x
  have q := (invariant x x).mp (self x)
  exact ⟨arrive q.rev,arrive q⟩

theorem home (k : ℕ) : Within k 1 := by
  cases k with
  | zero => exact self _
  | succ k => rw [Within]; exact .inl (self _)

theorem waitOne (h : Within k x) : Within (k+1) x := by
  induction k generalizing x with
  | zero =>
    rw [Within]
    exact .inl h
  | succ k ih =>
    rw [Within] at h ⊢
    rcases h with a|⟨d,e,l,p⟩
    · exact .inl a
    refine .inr ⟨d,e,l.trans (Nat.le_succ _),?_⟩
    rcases p with ⟨o,w⟩|⟨o,w⟩
    · exact .inl ⟨o,ih w⟩
    exact .inr ⟨o,ih w⟩

theorem waitFor (h : Within k x) (le : k ≤ j) : Within j x := by
  induction le with
  | refl => exact h
  | step _ ih => exact waitOne ih

theorem takeLeft (a : Admits d) (l : 100*d ≤ k+1) (u : Within k (9*d-1)) :
    Within (k+1) d := by
  rw [Within]
  exact .inr ⟨d,a,l,.inl ⟨self _,u⟩⟩

theorem takeRight (a : Admits d) (l : 100*d ≤ k+1) (u : Within k d) :
    Within (k+1) (9*d-1) := by
  rw [Within]
  exact .inr ⟨d,a,l,.inr ⟨self _,u⟩⟩

theorem onceOnly (a : Admits d) (l : 100*d ≤ k+1)
    (miss : ¬ Q (Within k) d) (lt : k < j) : Q (Within j) d := by
  by_cases h : Within k d
  · exact iff_of_true (waitFor h lt.le) (waitFor (takeRight a l h) lt)
  have u : Within k (9*d-1) := by
    by_contra no
    exact miss (iff_of_false h no)
  exact iff_of_true (waitFor (takeLeft a l u) lt) (waitFor u lt.le)

/-- Charge each failed tick to a different comparison of the 22 table.
No arrival path, stopping time or bound on forward growth is assumed. -/
theorem unit_time (p : 0 < z) (u : z%3≠0) : Within (2222*z) z := by
  by_contra miss
  have find (i : Fin (22*z+1)) : ∃ d : Fin (22*z),
      Admits d.val ∧ ¬ Q (Within (2200*z+i.val)) d.val := by
    have low : 2200*z+i.val ≤ 2222*z := by omega
    have no : ¬(Within (2200*z+i.val) z ↔ Within (2200*z+i.val) 1) :=
      fun e => miss (waitFor (e.mpr (home _)) low)
    obtain ⟨d,h,l,bad⟩ := Row314WideRank.request (inv _) p u no
    exact ⟨⟨d,l⟩,Row314WideRank.eligible h,bad⟩
  choose v hv using find
  have short {i j : Fin (22*z+1)} (l : i.val < j.val) (eq : v i=v j) : False := by
    have bound := (v i).isLt
    have both : Q (Within (2200*z+j.val)) (v i).val :=
      onceOnly (hv i).1 (by omega) (hv i).2 (by omega)
    rw [eq] at both
    exact (hv j).2 both
  have inj : Function.Injective v := by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (short l eq).elim
    · exact l
    exact (short l eq.symm).elim
  have card := Fintype.card_le_of_injective v inj
  simp only [Fintype.card_fin] at card
  omega

theorem finite_time (p : 0 < x) : ∃ i, Within i x := by
  obtain ⟨z,zp,u,_,e⟩ := Row314UnitCore.lift_to_unit (invariant x) p
  exact ⟨2222*z,arrive (e.mp (self _)) (unit_time zp u)⟩

noncomputable def time (x : ℕ) : ℕ := by
  classical
  exact if h : 0 < x then Nat.find (finite_time h) else 0

theorem at_time (p : 0 < x) : Within (time x) x := by
  classical
  rw [time,dif_pos p]
  exact Nat.find_spec (finite_time p)

theorem earliest (h : Within k x) : time x ≤ k := by
  classical
  by_cases p : 0 < x
  · rw [time,dif_pos p]
    exact Nat.find_min' (finite_time p) h
  rw [time,dif_neg p]
  exact Nat.zero_le _

theorem unit_bound (p : 0 < x) (u : x%3≠0) : time x ≤ 2222*x :=
  earliest (unit_time p u)

theorem same (p : 0 < x) (q : 0 < y) (o : Orbit x y) : time x=time y :=
  le_antisymm (earliest (arrive o (at_time q))) (earliest (arrive o.rev (at_time p)))

theorem zero (p : 0 < x) : time x=0 ↔ Orbit x 1 := by
  constructor
  · intro e
    have w := at_time p
    rw [e] at w
    exact w
  intro o
  exact le_antisymm (earliest (x:=x) (k:=0) o) (Nat.zero_le _)

theorem left (a : Admits d) :
    time d ≤ max (100*d) (time (9*d-1)+1) := by
  have p := a.1.1
  generalize he : max (100*d) (time (9*d-1)+1)=j
  cases j with
  | zero => omega
  | succ k => exact earliest (takeLeft a (by omega) (waitFor (at_time (x:=9*d-1) (by omega)) (by omega)))

theorem right (a : Admits d) :
    time (9*d-1) ≤ max (100*d) (time d+1) := by
  generalize he : max (100*d) (time d+1)=j
  cases j with
  | zero => omega
  | succ k => exact earliest (takeRight a (by omega) (waitFor (at_time a.1.1) (by omega)))

def Edge (x d : ℕ) : Prop :=
  0 < x ∧ Admits d ∧ 100*d ≤ time x ∧
  ((Orbit x d ∧ time (9*d-1) < time x) ∨ (Orbit x (9*d-1) ∧ time d < time x))

theorem descend (p : 0 < x) (pos : 0 < time x) : ∃ d, Edge x d := by
  have h := at_time p
  have no : ¬Orbit x 1 := fun o => (ne_of_gt pos) ((zero p).mpr o)
  generalize he : time x=j at h
  cases j with
  | zero => omega
  | succ k =>
    rw [Within] at h
    obtain ⟨d,a,l,r⟩ := h.resolve_left no
    refine ⟨d,p,a,l.trans_eq he.symm,?_⟩
    rcases r with ⟨o,u⟩|⟨o,u⟩
    · exact .inl ⟨o,(Nat.lt_succ_of_le (earliest u)).trans_eq he.symm⟩
    exact .inr ⟨o,(Nat.lt_succ_of_le (earliest u)).trans_eq he.symm⟩

theorem Edge.transport (e : Edge x d) (p : 0 < y) (r : Orbit y x) : Edge y d := by
  have eq := same p e.1 r
  obtain ⟨_,a,l,h⟩ := e
  refine ⟨p,a,l.trans_eq eq.symm,?_⟩
  rcases h with ⟨o,u⟩|⟨o,u⟩
  · exact .inl ⟨r.chain o,u.trans_eq eq.symm⟩
  exact .inr ⟨r.chain o,u.trans_eq eq.symm⟩

theorem Edge.labels (e : Edge x d) {P : ℕ → Prop} (v : Inv P) :
    ∃ z, 0 < z ∧ time z < time x ∧ (Q P d ↔ (P x ↔ P z)) := by
  have p := e.2.1.1.1
  rcases e.2.2.2 with ⟨o,h⟩|⟨o,h⟩
  · exact ⟨9*d-1,by omega,h,iff_congr (o.labels v).symm Iff.rfl⟩
  exact ⟨d,p,h,iff_comm.trans (iff_congr (o.labels v).symm Iff.rfl)⟩

theorem Edge.split (e : Edge x d) : ¬Q (Orbit x) d := by
  obtain ⟨z,p,l,r⟩ := e.labels (invariant x)
  exact fun h => (ne_of_gt l) (same e.1 p ((r.mp h).mp (self _)))

#print axioms unit_time
#print axioms finite_time
#print axioms unit_bound
#print axioms same
#print axioms zero
#print axioms left
#print axioms right
#print axioms descend
#print axioms Edge.transport
#print axioms Edge.labels
#print axioms Edge.split
end CollatzConjecture.Row314PathLevel
