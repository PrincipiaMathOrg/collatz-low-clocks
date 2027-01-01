import Collatz.Ledger.HLHighFollow
import Collatz.Ledger.HLRestartMachine

/-!
# Positive languages for the high-pause obstruction

An edge reads a single input gap. The output is forced by the clock
identity and positivity is checked on the edge. The alphabet is
unrestricted and states can have infinitely many outgoing edges.
The path assembly follows HLRestartMachine.Concatenation.run.
-/

namespace CollatzConjecture.HLHighLanguage

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLForcedReset HLRestartAffine
open HLRestartMachine (WordAt Concatenation)

abbrev State := ℕ × ℤ

variable {x e m g : Seq} {a b C z i : ℕ} {L : List Test}
variable {u v t : State} {l r : List ℕ}

def Edge (a b C : ℕ) (v : State) (d : ℕ) (w : State) : Prop :=
  v.1 ≤ C ∧ |v.2| ≤ (C:ℤ) ∧ v.1 < w.1+d ∧
  (2:ℤ)^d*w.2=3*v.2+(b:ℤ)*2^v.1-a

inductive Steps (a b C : ℕ) : State → List ℕ → State → Prop where
  | nil (t : State) : Steps a b C t [] t
  | cons {t v u : State} {d : ℕ} {l : List ℕ}
      (edge : Edge a b C t d v) (tail : Steps a b C v l u) :
      Steps a b C t (d :: l) u

theorem Steps.append (p : Steps a b C u l v) (q : Steps a b C v r t) :
    Steps a b C u (l++r) t := by
  induction p with
  | nil => exact q
  | cons edge _ ih => exact .cons edge (ih q)

theorem Steps.loop {d : ℕ} (edge : Edge a b C v d v) (n : ℕ) :
    Steps a b C v (List.replicate n d) v := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons edge ih

theorem live (U : ℕ → State → Prop) (start : U 0 t)
    (next : ∀ i v, U i v → ∃ w, Edge a b C v (e i) w ∧ U (i+1) w) :
    ∃ q : ℕ → State, q 0=t ∧ ∀ i, Edge a b C (q i) (e i) (q (i+1)) := by
  classical
  let T (i : ℕ) := {v : State // U i v}
  have h (i : ℕ) (v : T i) : ∃ w : T (i+1), Edge a b C v.val (e i) w.val := by
    obtain ⟨w,r,u⟩ := next i v.val v.property
    exact ⟨⟨w,u⟩,r⟩
  choose step edge using h
  let st (i : ℕ) : T i := Nat.rec (motive := T) ⟨t,start⟩ step i
  exact ⟨fun i => (st i).val,rfl,fun i => edge i (st i)⟩

theorem sequence_of_cuts {P : List ℕ → Prop} (h : Concatenation P e)
    {t : State} (read : ∀ v, P v → Steps a b C t v t) : ∃ q : ℕ → State, q 0=t ∧ ∀ i, Edge a b C (q i) (e i) (q (i+1)) := by
  obtain ⟨c,z,block⟩ := h
  let U (i : ℕ) (s : State) := ∃ v j,
    Steps a b C s v t ∧ WordAt e i v ∧ c j = i+v.length
  have start : U 0 t := ⟨[],0,.nil _,by simp [WordAt],z⟩
  apply live U start
  intro i s a₁
  obtain ⟨digit,l,j,p,w,g⟩ : ∃ digit l j, Steps a b C s (digit::l) t ∧
      WordAt e i (digit::l) ∧ c j = i+(digit::l).length := by
    obtain ⟨v,j,p,w,g⟩ := a₁
    cases v with
    | cons digit l => exact ⟨digit,l,j,p,w,g⟩
    | nil =>
      cases p
      simp only [List.length_nil,Nat.add_zero] at g
      obtain ⟨v,m,u,r,h⟩ := block j
      rw [g] at r h
      cases v with
      | nil => simp at u
      | cons digit l => exact ⟨digit,l,j+1,read _ m,r,h⟩
  cases p with
  | cons edge tail =>
    have v := w 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at v
    rw [← v] at edge
    refine ⟨_,edge,l,j,tail,?_,?_⟩
    · intro n hn
      have q := w (n+1) (by simpa using hn)
      simpa only [List.getElem_cons_succ, show i+(n+1)=i+1+n by omega] using q
    rw [g,List.length_cons]
    omega

theorem path {P : List ℕ → Prop} (h : Concatenation P e)
    (oa : Odd a) (ob : Odd b) (read : ∀ v, P v → Steps a b C t v t) :
    ∃ f s D, Path e f s D a b 0 C ∧ s 0=t.1 ∧ D 0=t.2 := by
  obtain ⟨q,r,w⟩ := sequence_of_cuts h read
  let s : Seq := fun i => (q i).1
  let D : ℕ → ℤ := fun i => (q i).2
  let f : Seq := fun i => s (i+1)+e i-s i
  have p (i : ℕ) : s i<s (i+1)+e i := (w i).2.2.1
  refine ⟨f,s,D,⟨oa,ob,fun i => Nat.sub_pos_of_lt (p i),fun i => (w i).1,
    fun i => (w i).2.1,?_,?_⟩,by simp [s,r],by simp [D,r]⟩
  · intro i
    unfold f
    have := p i
    omega
  intro i
  simpa only [s,D,pow_zero,mul_one] using (w i).2.2.2

theorem no_kept {P : List ℕ → Prop}
    (m₀ : Preferred HLHighFollow.test L m g) (mem : HLHighFollow.test ∈ L)
    (v : keep (tests L) g e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (un : ¬Bounded e) (h : Concatenation P e) (oa : Odd a) (ob : Odd b)
    (ne : ¬(4:ℤ) ∣ (b:ℤ)-a) (read : ∀ l, P l → Steps a b C (0,0) l (0,0))
    (enter : b ∣ a*x 0) : False := by
  obtain ⟨f,s,D,w,r,p⟩ := path h oa ob read
  obtain ⟨k,q⟩ := enter
  apply HLHighFollow.no_kept m₀ mem v hx u un ne w (z:=k)
  simp only [At,node,r,p,pow_zero,mul_one,add_zero]
  exact_mod_cast q.symm

#print axioms Steps.append
#print axioms path
#print axioms no_kept

end CollatzConjecture.HLHighLanguage
