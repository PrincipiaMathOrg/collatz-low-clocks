import Collatz.Ledger.HLTwosPriority

/-!
# A local certificate for a long unit run ending at 2

On each input gap 1 a bounded level rises unless it stays at a
distinguished level. Departing that level gives output 2, but an
input 2 is only allowed strictly below the distinguished level.
-/

namespace CollatzConjecture.HLFlatLevels

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLForcedReset HLRestartAffine
open HLRestartSpike (Ones)
open HLFlatPrimitive (Twos)

variable {e f z x m g s : Seq} {i n k j H B K a b C q t r : ℕ} {D : ℕ → ℤ}
variable {L : List Test}

def Long (e : Seq) : Prop :=
  ∀ n, ∃ l R, n ≤ l ∧ l+n ≤ R ∧ (∀ i, l ≤ i → i < R → e i=1) ∧ 1 < e R

def Rule (H B z u e f : ℕ) : Prop :=
  z ≤ B ∧
  (e=1 → z < u ∨ z=H ∧ u=H) ∧
  (z=H → e=1 ∧ (u=H → f=1) ∧ (u≠H → f=2)) ∧
  (e=2 → z < H)

def Levels (H B : ℕ) (e f z : Seq) : Prop :=
  ∀ i, Rule H B (z i) (z (i+1)) (e i) (f i)

theorem Levels.lower (p : Levels H B e f z) (u : Ones e i n) :
    min n H ≤ z (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have q := ih (fun j l r => u j l (by omega))
    have t := (p (i+n)).2.1 (u _ (by omega) (by omega))
    rw [←Nat.add_assoc i n 1]
    omega

theorem Levels.upper (p : Levels H B e f z) (u : Ones e i n)
    (big : H < z i) : z i+n ≤ z (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have q := ih (fun j l r => u j l (by omega))
    have t := (p (i+n)).2.1 (u _ (by omega) (by omega))
    rw [←Nat.add_assoc i n 1]
    omega

theorem Levels.absent (p : Levels H B e f z) (u : Twos e) : False := by
  obtain ⟨i,_,q,v⟩ := u H
  have low := p.lower q
  have := (p (i+H)).2.2.2 v
  omega

theorem Levels.emit (p : Levels H B e f z) (u : Long e) : Twos f := by
  classical
  intro n
  obtain ⟨l,R,a,b,v,t⟩ := u (n+H+B+1)
  have high (j : ℕ) (d : l+H ≤ j) (h : j ≤ R) : H ≤ z j := by
    have b := p.lower (i:=l) (n:=j-l) (fun i x y => v i x (by omega))
    rw [Nat.add_sub_of_le (by omega : l ≤ j)] at b
    omega
  have eq (j : ℕ) (d : l+H ≤ j) (h : j+B+1 ≤ R) : z j=H := by
    have lo := high j d (by omega)
    by_contra g
    have r := p.upper (i:=j) (n:=B+1) (fun i x y => v i (by omega) (by omega)) (by omega)
    have := (p (j+(B+1))).1
    omega
  let P (j : ℕ) := l+H ≤ j ∧ z j ≠ H
  have ex : ∃ j, P j := by
    refine ⟨R,by omega,fun w => ?_⟩
    have := ((p R).2.2.1 w).1
    omega
  let J := Nat.find ex
  have first : P J := Nat.find_spec ex
  have long : l+H+n < J := by
    by_contra! bad
    exact first.2 (eq J first.1 (by omega))
  have zone (i : ℕ) (d : l+H ≤ i) (h : i < J) : z i=H := by
    by_contra g
    exact Nat.find_min ex h ⟨d,g⟩
  refine ⟨J-1-n,by omega,?_,?_⟩
  · intro i a b
    exact ((p i).2.2.1 (zone _ (by omega) (by omega))).2.1
      (zone _ (by omega) (by omega))
  rw [show J-1-n+n=J-1 by omega]
  apply ((p (J-1)).2.2.1 (zone _ (by omega) (by omega))).2.2
  rw [show J-1+1=J by omega]
  exact first.2

theorem no_path (h : Preferred (HLTwosPriority.test K) L m g)
    (mem : HLTwosPriority.test K ∈ L) (w : keep (tests L) g e)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (bd : Bounded e)
    (p : Path e f s D a b r C) (bq : b=q*3^t)
    (start : (q:ℤ) ∣ (a:ℤ)*2^r*x 0+D 0)
    (run : Long e) (rows : Levels H B e f z) : False :=
  rows.absent (HLTwosPriority.eventual h mem w hx u bd p bq start (rows.emit run))

#print axioms Levels.lower
#print axioms Levels.upper
#print axioms Levels.absent
#print axioms Levels.emit
#print axioms no_path

section Words

open HLHighLanguage (State)
open HLRestartMachine (WordAt Concatenation)

structure Level where
  H : ℕ
  B : ℕ
  rank : State → ℕ

variable {A : Level} {u v t : State} {l r : List ℕ}

def Edge (A : Level) (a b C : ℕ) (v : State) (d : ℕ) (w : State) : Prop :=
  HLHighLanguage.Edge a b C v d w ∧
  Rule A.H A.B (A.rank v) (A.rank w) d (w.1+d-v.1)

inductive Steps (A : Level) (a b C : ℕ) : State → List ℕ → State → Prop where
  | nil (t : State) : Steps A a b C t [] t
  | cons {t v u : State} {d : ℕ} {l : List ℕ}
      (edge : Edge A a b C t d v) (tail : Steps A a b C v l u) :
      Steps A a b C t (d :: l) u

theorem Steps.append (p : Steps A a b C u l v) (q : Steps A a b C v r t) :
    Steps A a b C u (l++r) t := by
  induction p with
  | nil => exact q
  | cons edge _ ih => exact .cons edge (ih q)

theorem Steps.loop {d : ℕ} (edge : Edge A a b C v d v) (n : ℕ) :
    Steps A a b C v (List.replicate n d) v := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons edge ih

theorem live (U : ℕ → State → Prop) (start : U 0 t)
    (next : ∀ i v, U i v → ∃ w, Edge A a b C v (e i) w ∧ U (i+1) w) :
    ∃ q : ℕ → State, q 0=t ∧ ∀ i, Edge A a b C (q i) (e i) (q (i+1)) := by
  classical
  let T (i : ℕ) := {v : State // U i v}
  have h (i : ℕ) (v : T i) : ∃ w : T (i+1), Edge A a b C v.val (e i) w.val := by
    obtain ⟨w,r,u⟩ := next i v.val v.property
    exact ⟨⟨w,u⟩,r⟩
  choose step edge using h
  let st (i : ℕ) : T i := Nat.rec (motive := T) ⟨t,start⟩ step i
  exact ⟨fun i => (st i).val,rfl,fun i => edge i (st i)⟩

theorem sequence_of_cuts {P : List ℕ → Prop} (h : Concatenation P e)
    {t : State} (read : ∀ v, P v → Steps A a b C t v t) : ∃ q : ℕ → State, q 0=t ∧ ∀ i, Edge A a b C (q i) (e i) (q (i+1)) := by
  obtain ⟨c,z,block⟩ := h
  let U (i : ℕ) (s : State) := ∃ v j,
    Steps A a b C s v t ∧ WordAt e i v ∧ c j = i+v.length
  have start : U 0 t := ⟨[],0,.nil _,by simp [WordAt],z⟩
  apply live U start
  intro i s a₁
  obtain ⟨digit,l,j,p,w,g⟩ : ∃ digit l j, Steps A a b C s (digit::l) t ∧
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
    (oa : Odd a) (ob : Odd b) (read : ∀ v, P v → Steps A a b C t v t) :
    ∃ f s D, Path e f s D a b 0 C ∧ s 0=t.1 ∧ D 0=t.2 ∧ ∃ z, Levels A.H A.B e f z := by
  obtain ⟨q,r,w⟩ := sequence_of_cuts h read
  let s : Seq := fun i => (q i).1
  let D : ℕ → ℤ := fun i => (q i).2
  let f : Seq := fun i => s (i+1)+e i-s i
  have p (i : ℕ) : s i<s (i+1)+e i := (w i).1.2.2.1
  refine ⟨f,s,D,⟨oa,ob,fun i => Nat.sub_pos_of_lt (p i),fun i => (w i).1.1,
    fun i => (w i).1.2.1,?_,?_⟩,by simp [s,r],by simp [D,r],⟨fun i => A.rank (q i),fun i => (w i).2⟩⟩
  · intro i
    unfold f
    have := p i
    omega
  intro i
  simpa only [s,D,pow_zero,mul_one] using (w i).1.2.2.2

theorem no_words {P : List ℕ → Prop}
    (h : Preferred (HLTwosPriority.test K) L m g)
    (mem : HLTwosPriority.test K ∈ L)
    (w : keep (tests L) g e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (bd : Bounded e) (run : Long e) (p : Concatenation P e)
    (oa : Odd a) (ob : Odd b) (read : ∀ l, P l → Steps A a b C (0,0) l (0,0))
    (enter : b ∣ a*x 0) : False := by
  obtain ⟨f,s,D,t,_,r,z,v⟩ := path p oa ob read
  apply no_path h mem w hx u bd t (q:=b) (t:=0) (by simp) _ run v
  simp only [r,pow_zero,mul_one,add_zero]
  exact_mod_cast enter

#print axioms Steps.append
#print axioms path
#print axioms no_words

end Words

end CollatzConjecture.HLFlatLevels
