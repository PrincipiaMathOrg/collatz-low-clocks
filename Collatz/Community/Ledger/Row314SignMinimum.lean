import Collatz.Community.Ledger.Row314TowerZero
import Collatz.Community.Ledger.Row314TwoSigns
import Collatz.Community.Ledger.Row314BasinMinimum
import Collatz.Community.Ledger.Row314SignStart

namespace CollatzConjecture.Row314SignMinimum
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old)
open Row314CriticalHead (Head head_iff)
open Row314CommonRank (parent)
open Row314OrbitRank (Origin assigned)
open Row314BasinMinimum (Along same inv least_le root_value origin_active)
open Row314TowerZero (minus_line)
open Row314UnitSingle (Early)
open Row314OrbitSource (Orbit)
set_option maxRecDepth 65000
set_option maxHeartbeats 34000000

variable {V : ℕ → ℕ} {P : ℕ → Prop} {b n w v x : ℕ}

def Hit (V : ℕ → ℕ) (b x w : ℕ) : Prop :=
  Along V b x (243*w-1) ∨ Along V b x (243*w+1)

def First (V : ℕ → ℕ) (b n w : ℕ) : Prop :=
  0 < w ∧ 7*w < 6*n ∧ Hit V b n w ∧
    ∀ v, 0 < v → v < w → ¬Hit V b n v

theorem exists_first (q : Origin V b n) : ∃ w, First V b n w := by
  classical
  obtain ⟨u,⟨p,l,_⟩,h⟩ := Row314TwoSigns.issue q.root
  have e : Hit V b n u := by
    rcases h with a|a
    · exact .inl (fun _ i _ => a.labels i)
    exact .inr (fun _ i _ => a.labels i)
  have ex : ∃ v, 0 < v ∧ Hit V b n v := ⟨u,p,e⟩
  obtain ⟨pos,hit⟩ := Nat.find_spec ex
  have le : Nat.find ex ≤ u := Nat.find_min' ex ⟨p,e⟩
  exact ⟨Nat.find ex,pos,by omega,hit,fun j v z a => Nat.find_min ex z ⟨v,a⟩⟩

theorem lower (q : Origin V b n) (p : 0 < x) (unit : x%3≠0)
    (e : Along V b n x) : n ≤ x := by
  have large := q.root.1
  exact (root_value q).symm.le.trans (least_le (by omega) ⟨p,unit,e⟩)

/-- Negative signs with a ternary factor change from 3v to 2v.
Positive signs with a multiple of four change from 4v to 3v. -/
theorem minus_three (i : Inv P) (p : 0 < v) :
    P (243*(3*v)-1) ↔ P (243*(2*v)-1) := by
  have a := minus_line i 1 (243*v) (by omega)
  rw [show 243*(3*v)=3^1*(243*v) by ring,show 243*(2*v)=2^1*(243*v) by ring]
  exact a.symm

theorem plus_four (i : Inv P) (p : 0 < v) :
    P (243*(4*v)+1) ↔ P (243*(3*v)+1) := by
  have a := Row314SignStart.positive_even i (w:=243*v) (i:=1) (by omega) (by decide)
  rw [show 243*(4*v)+1=1+2^(2*1)*(243*v) by ring,
    show 243*(3*v)+1=1+3^1*(243*v) by ring]
  exact a

theorem small_merge (i : Inv P) (tag : x%4=3) : P (3*x-1) ↔ P (x-1) := by
  obtain ⟨u,rfl⟩ : ∃ u, x=3+4*u := ⟨x/4,by omega⟩
  have l := Row314TowerZero.zero_line i 2 (2+3*u)
  have r := Row314TowerZero.zero_line i 1 (1+2*u)
  have s := i (1+2*u)
  rw [OneFamilyRetainedSource.step_odd (by omega),
    show (3*(1+2*u)+1)/2=2+3*u by omega] at s
  rw [show 3*(3+4*u)-1=2^2*(2+3*u) by omega,
    show 3+4*u-1=2^1*(1+2*u) by omega]
  exact l.trans (r.trans s).symm

theorem move (i : Inv P) (p : 0 < v) (j : ℕ) :
    P (243*(2^j*v)-1) ↔ P (243*(3^j*v)-1) := by
  rw [Nat.mul_left_comm 243 (2^j),Nat.mul_left_comm 243 (3^j)]
  exact minus_line i j (243*v) (by omega)

theorem halve (i : Inv P) (p : 0 < v) (j : ℕ) (tag : (3^j*v)%4=1) :
    P (243*(2^(j+1)*v)-1) ↔ P (243*(2^j*v)-1) := by
  apply (move i p (j+1)).trans
  rw [pow_succ',Nat.mul_assoc 3,Nat.mul_left_comm 243 3]
  exact (small_merge i (x:=243*(3^j*v)) (by omega)).trans (move i p j).symm

def Negative (n w : ℕ) : Prop :=
  w%3≠0 ∧ n < 48*w ∧ (w%3≠2 → n < 32*w) ∧
    ∀ j v, w=2^(j+1)*v → (3^j*v)%4≠1

def Positive (n w : ℕ) : Prop :=
  w%4≠0 ∧ n ≤ 243*w+1 ∧ (w%2=1 → 2*n ≤ 243*w+1)

theorem negative (q : Origin V b n) (s : First V b n w)
    (e : Along V b n (243*w-1)) : Negative n w := by
  obtain ⟨wp,_,_,no⟩ := s
  have i := inv V b n
  have a : Along V b n (32*w-1) := (minus_line i 5 w wp).mpr e
  have t : Along V b n (48*w-1) := by
    have u := i (32*w-1)
    rw [OneFamilyRetainedSource.step_odd (by omega),
      show (3*(32*w-1)+1)/2=48*w-1 by omega] at u
    exact u.mp a
  refine ⟨?_,?_,?_,?_⟩
  · intro bad
    obtain ⟨k,h⟩ : ∃ k, w=3*k := ⟨w/3,by omega⟩
    rw [h] at e
    exact no (2*k) (by omega) (by omega) (.inl ((minus_three i (v:=k) (by omega)).mp e))
  · have := lower q (by omega) (by omega) t
    omega
  · intro ne
    have := lower q (by omega) (by omega) a
    omega
  intro j v h tag
  have pos : 0 < v := Nat.pos_of_ne_zero (by intro z;rw [h,z,mul_zero] at wp;omega)
  have lt : 2^j*v < w := by
    have positive : 0 < 2^j*v := by positivity
    rw [h,pow_succ',Nat.mul_assoc];omega
  rw [h] at e
  exact no (2^j*v) (by positivity) lt (.inl ((halve i pos j tag).mp e))

theorem positive (q : Origin V b n) (s : First V b n w)
    (e : Along V b n (243*w+1)) : Positive n w := by
  obtain ⟨wp,_,_,no⟩ := s
  have i := inv V b n
  refine ⟨?_,lower q (by omega) (by omega) e,?_⟩
  · intro bad
    obtain ⟨k,h⟩ : ∃ k, w=4*k := ⟨w/4,by omega⟩
    rw [h] at e
    exact no (3*k) (by omega) (by omega) (.inr ((plus_four i (v:=k) (by omega)).mp e))
  intro odd
  have c := i (243*w+1)
  rw [OneFamilyRetainedSource.step_eq,if_pos (by omega)] at c
  have l := lower q (by omega) (by omega) (c.mp e)
  omega

/-- Either sign at the next index is allowed. -/
def Escape (V : ℕ → ℕ) (b n w x : ℕ) : Prop :=
  (∃ z, Early n z ∧ Along V b x z) ∨ (∃ v, 0 < v ∧ v < w ∧ Hit V b x v)

theorem stuck (q : Origin V b n) (s : First V b n w) (e : Along V b n x) :
    ¬Escape V b n w x := by
  rintro (⟨z,⟨p,u,lt⟩,a⟩|⟨v,p,lt,h⟩)
  · exact lt.not_ge (lower q p u (e.chain a))
  apply s.2.2.2 v p lt
  rcases h with L|R
  · exact .inl (e.chain L)
  exact .inr (e.chain R)

def Rule (V : ℕ → ℕ) (b n w : ℕ) : Prop :=
  (Negative n w → Along V b n (243*w-1) → Escape V b n w (243*w-1)) ∧
  (Positive n w → Along V b n (243*w+1) → Escape V b n w (243*w+1))

theorem conflict (q : Origin V b n) (s : First V b n w) (solve : Rule V b n w) : False := by
  rcases s.2.2.1 with e|e
  · exact stuck q s e (solve.1 (negative q s e) e)
  exact stuck q s e (solve.2 (positive q s e) e)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ h n w, Head h → Origin old (parent h) n → 0<w → 7*w < 6*n → Rule old (parent h) n w := by
  rw [head_iff]
  constructor
  · intro done h n w g q
    exact (done h g (origin_active q)).elim
  intro solve h g act
  obtain ⟨n,q,_⟩ := assigned act
  obtain ⟨w,s⟩ := exists_first q
  exact conflict q s (solve h n w g q s.1 s.2.1)

#print axioms exists_first
#print axioms lower
#print axioms minus_three
#print axioms plus_four
#print axioms small_merge
#print axioms halve
#print axioms negative
#print axioms positive
#print axioms stuck
#print axioms conflict
#print axioms open_steps_iff
end CollatzConjecture.Row314SignMinimum
