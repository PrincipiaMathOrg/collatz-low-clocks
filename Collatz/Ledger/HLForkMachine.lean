import Collatz.Ledger.HLForkGate
import Collatz.Ledger.HLScopeDecoder

/-!
# A finite graph supplying nonunique predecessors of equal parity

Align one odd source mark with the previous odd slot of the visitor.
Two states having an arbitrarily long common future but different
predecessors give a fork in the visitor. A decoder may look ahead
one output symbol to tell which branch was taken.
-/

namespace CollatzConjecture.HLForkMachine

open HLScopeFilter HLScopeRange HLPriority HLGridBound HLPrimePacket
open HLRestartMachine HLRestartDecode HLRestartDyadic HLResidue
open HLLeftFork (Fork)
open HLForkGate (Wins Short)

variable {Q : Type} {D : Machine Q} {q : ℕ → Q}
variable {x e f : Seq} {i j k n r s H : ℕ}

theorem predecessor [Finite Q] (h : Free q) (n : ℕ) :
    ∃ i j, n ≤ i ∧ n ≤ j ∧ q i ≠ q j ∧ ∀ a<n+2, q (i+1+a)=q (j+1+a) := by
  let Y (i : ℕ) (a : Fin (n+2)) := q (n+i+a.val)
  by_contra! no
  have back (i j : ℕ) (w : Y (i+1)=Y (j+1)) : Y i=Y j := by
    have eq (a : ℕ) (b : a<n+2) : q (n+i+1+a)=q (n+j+1+a) := by
      simpa only [Y,Nat.add_assoc] using congrFun w ⟨a,b⟩
    have t : q (n+i)=q (n+j) := by
      by_contra ne
      obtain ⟨a,b,z⟩ := no (n+i) (n+j) (by omega) (by omega) ne
      exact z (eq a b)
    funext a
    unfold Y
    obtain ⟨a,b⟩ := a
    cases a with
    | zero => exact t
    | succ a =>
      simpa only [Nat.add_comm 1 a,Nat.add_assoc] using eq a (by omega)
  obtain ⟨i,j,b,z⟩ := HLScopeDecoder.before (Set.toFinite (Set.range Y)) back
  have u := h (n+i) (n+j) (fun a => by
    simpa only [Y,Nat.add_assoc,Nat.add_zero] using congrFun (z a) ⟨0,by omega⟩)
  omega

/-- Local conditions on a realized sequence of states and labels. -/
structure Rules (q : ℕ → Q) (e f : Seq) : Prop where
  source : ∀ i j, q (i+1)=q (j+1) → e i=e j
  output : ∀ i j, q i=q j → q (i+1)=q (j+1) → f i=f j
  parity : ∀ i j, q (i+1)=q (j+1) → f i%2=f j%2
  back : ∀ i j, q (i+1)=q (j+1) → f i=f j → q i=q j
  step : ∀ i j, q i=q j → f (i+1)%2=f (j+1)%2 → q (i+1)=q (j+1)

theorem Rules.states (p : Rules q e f) (h : Free e) : Free q := by
  intro i j eq
  apply h
  intro n
  apply p.source
  rw [Nat.add_assoc,Nat.add_assoc,eq]

theorem Rules.good [Finite Q] (p : Rules q e f) (h : Free e) : Good 0 f := by
  have d : Decode q q (fun i => f (i+1)%2) := by
    intro i j m c _ u n lt
    induction n with
    | zero => exact c
    | succ n ih => exact p.step _ _ (ih (by omega)) (u n (by omega))
  have r := HLRestartDecode.free (p.states h) d
  apply Free.unshift 1
  simpa only [Nat.add_comm 1,Nat.zero_add,pow_one] using r

theorem Rules.fork [Finite Q] (p : Rules q e f) (h : Free e) : Fork 3 f := by
  intro n
  obtain ⟨i,j,a,b,d,t⟩ := predecessor (p.states h) n
  have g : q (i+1)=q (j+1) := t 0 (by omega)
  refine ⟨i,j,a,b,fun m => d (p.back i j g m),?_,?_⟩
  · have u : IsOfFinOrder (2:ZMod 3) := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨2,by decide,by decide⟩
    rw [u.pow_inj_mod]
    have ord : orderOf (2:ZMod 3) = 2^((0:ℕ)+1) :=
      orderOf_eq_prime_pow (by decide) (by decide)
    rw [ord]
    exact p.parity i j g
  intro k l
  exact p.output _ _ (t k (by omega)) (t (k+1) (by omega))

#print axioms predecessor
#print axioms Rules.states
#print axioms Rules.good
#print axioms Rules.fork

theorem drift [Finite Q] (h : Valid D k) (v : Run D q e f) :
    HLScopeAdaptive.Drift e f := by
  have occ (i : ℕ) :
      2^date f i*D.slope (q i)=2^date e i*D.slope (q 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have u := ((h _).2 _ (v i)).2.2.1
      dsimp only at u
      rw [date,date,pow_add,pow_add,mul_assoc,u,←mul_assoc,ih]
      ring
  obtain ⟨b,le⟩ := (Set.finite_range D.slope).bddAbove
  have hi (a : Q) : D.slope a ≤ 2^b :=
    (le (show D.slope a ∈ Set.range D.slope from ⟨a,rfl⟩)).trans (Nat.lt_two_pow_self).le
  refine ⟨b,fun i => ?_⟩
  constructor
  · apply (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).le_iff_le.mp
    rw [pow_add]
    exact (Nat.le_mul_of_pos_right _ (h (q 0)).1).trans ((occ i).symm.le.trans
      (Nat.mul_le_mul_left _ (hi _)))
  apply (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).le_iff_le.mp
  rw [pow_add]
  exact (Nat.le_mul_of_pos_right _ (h (q i)).1).trans ((occ i).le.trans
    (Nat.mul_le_mul_left _ (hi _)))

theorem bounded [Finite Q] (_h : Valid D k) (v : Run D q e f) : Bounded f := by
  classical
  let t (a : Q) := (D.rows a).toFinset.sup Row.output
  obtain ⟨b,le⟩ := (Set.finite_range t).bddAbove
  refine ⟨b,fun i => ?_⟩
  have hm : (⟨e i,f i,q (i+1)⟩ : Row Q) ∈ (D.rows (q i)).toFinset :=
    List.mem_toFinset.mpr (v i)
  exact (Finset.le_sup (f:=Row.output) hm).trans (le ⟨_,rfl⟩)

theorem ready [Finite Q] (h : Valid D k) (v : Run D q e f)
    (sm : D.denom=2^r*3^s) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (t : Wins H f) : Available (Wins H) := by
  obtain ⟨n,y,hy⟩ := h.visitor v hx esc sm
  have w : Wins H (drop f n) := t.tail n
  exact ⟨y,drop f n,hy,HLRestartDecode.unbounded hy w.good,w⟩

theorem from_short [Finite Q] (h : Valid D k) (v : Run D q e f)
    (sm : D.denom=2^r*3^s) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (p : Rules q e f) (sh : Short e) (H : ℕ) : Available (Wins H) := by
  have a : Free e := fun _ _ => HLScopeLift.distinct hx esc
  exact ready h v sm hx esc ⟨bounded h v,Or.inl ⟨sh.transfer hx (drift h v),
    HLRestartDyadic.three.mpr (p.good a),p.fork a⟩⟩

#print axioms drift
#print axioms bounded
#print axioms ready
#print axioms from_short

/-- Local decoding data. The outgoing color of a state is the
residue of any edge leaving it. The incoming color is analogous. -/
structure Labels (Q : Type) where
  out : Q → ℕ
  incoming : Q → ℕ
  source : Q → ℕ
  output : Q → Q → ℕ
  back : Q → ℕ → Q
  advance : Q → ℕ → Q

def Checks (a : Labels Q) (D : Machine Q) : Prop :=
  ∀ u, ∀ v ∈ D.rows u, v.input = a.source v.next ∧
    v.output = a.output u v.next ∧
    v.output%2=a.incoming v.next ∧ v.output%2=a.out u ∧
    a.back v.next v.output=u ∧ a.advance u (a.out v.next)=v.next

theorem rules_of_checked {a : Labels Q} (h : Checks a D) (v : Run D q e f) :
    Rules q e f := by
  have t (i : ℕ) := h _ _ (v i)
  dsimp only at t
  constructor
  · intro i j u
    rw [(t i).1,u,(t j).1]
  · intro i j a b
    rw [(t i).2.1,a,b,(t j).2.1]
  · intro i j u
    rw [(t i).2.2.1,u,(t j).2.2.1]
  · intro i j u w
    exact ((t i).2.2.2.2.1).symm.trans (by rw [u,w,(t j).2.2.2.2.1])
  intro i j u w
  rw [(t (i+1)).2.2.2.1,(t (j+1)).2.2.2.1] at w
  exact ((t i).2.2.2.2.2).symm.trans (by rw [u,w,(t j).2.2.2.2.2])

#print axioms rules_of_checked

def accepts [DecidableEq Q] (D : Machine Q) : Q → List (Row Q) → Q → Bool
  | t, [], v => decide (t=v)
  | t, a::l, v => decide (a ∈ D.rows t) && accepts D a.next l v

theorem read [DecidableEq Q] {u v : Q} (l : List (Row Q)) {w : List ℕ}
    (he : l.map Row.input=w) (h : accepts D u l v) : Reads D u w v := by
  subst w
  induction l generalizing u with
  | nil =>
    simp [accepts] at h
    subst u
    exact Reads.nil v
  | cons a l ih =>
    obtain ⟨b,f,z⟩ := a
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Reads.cons h.1 (ih h.2)

/-- A and B are the minimum number of ones and twos in a packet. -/
def Block (A B : ℕ) (w : List ℕ) : Prop :=
  ∃ m n, w=List.replicate (m+A) 1 ++ List.replicate (B+n) 2

theorem shorter {A B C : ℕ} (c : C≤B) {v : List ℕ} (h : Block A B v) : Block A C v := by
  obtain ⟨m,n,rfl⟩ := h
  exact ⟨m,B+n-C,by rw [Nat.add_sub_of_le (by omega : C≤B+n)]⟩

theorem binary {A B : ℕ} (h : Concatenation (Block A B) e) (i : ℕ) : e i ≤ 2 := by
  obtain ⟨c,t,w⟩ := h
  have a (n : ℕ) : c n < c (n+1) := by
    obtain ⟨v,_,p,_,b⟩ := w n
    omega
  have find (j : ℕ) : ∃ n, c n ≤ j ∧ j < c (n+1) := by
    induction j with
    | zero => exact ⟨0,t.le,by have := a 0;omega⟩
    | succ j ih =>
      obtain ⟨n,l,r⟩ := ih
      by_cases p : j+1 < c (n+1)
      · exact ⟨n,by omega,p⟩
      exact ⟨n+1,by omega,by have := a (n+1); omega⟩
  obtain ⟨n,l,r⟩ := find i
  obtain ⟨v,⟨j,k,d⟩,_,u,q⟩ := w n
  have g : e i ∈ v := by
    have z := u (i-c n) (by omega)
    rw [Nat.add_sub_of_le l] at z
    rw [z]
    exact List.getElem_mem _
  rw [d] at g
  simp only [List.mem_append,List.mem_replicate] at g
  rcases g with ⟨_,p⟩|⟨_,p⟩ <;> omega

#print axioms read
#print axioms shorter
#print axioms binary

end CollatzConjecture.HLForkMachine
