import Collatz.Ledger.PowerGapPrefix

/-!
# Indefinitely extendable changes of word and slope

A block carries slope A/B to a/b. States can take arbitrarily large values.
The short and long words in the proof can be picked afresh at every horizon.
-/

namespace CollatzConjecture.PowerGapWords
open PowerGapClocks
open CatalanDimerPartner (Least)
set_option maxHeartbeats 4400000
set_option maxRecDepth 60000

def Leg (A B a b : ℕ) (w z : List ℕ) :=
  0 < w.length ∧ 0 < a ∧ Pair A B w z ∧ A*2^w.sum*b=B*2^z.sum*a

instance (A B a b : ℕ) (w z : List ℕ) : Decidable (Leg A B a b w z) := by
  unfold Leg
  infer_instance

def Live (A B m : ℕ) :=
  ∃ Q : ℕ → ℕ → ℕ → Prop, Q A B m ∧ ∀ i j x, Q i j x →
    ∃ a b w z y, Leg i j a b w z ∧ Walk x w y ∧ Q a b y

variable {A B a b c d m x y R : ℕ} {p q w z s t : List ℕ} {K : Prop → Prop}

theorem Leg.append (h : Leg A B a b w z) (g : Leg a b c d s t) :
    Leg A B c d (w++s) (z++t) := by
  obtain ⟨l,r,u,v⟩ := h
  obtain ⟨_,f,k,i⟩ := g
  refine ⟨by rw [List.length_append]; omega, f, u.comp k v r, ?_⟩
  rw [List.sum_append,List.sum_append,pow_add,pow_add]
  apply Nat.eq_of_mul_eq_mul_left r
  linarith only [congrArg (A*2^w.sum * ·) i,congrArg (2^t.sum*c * ·) v]

theorem Live.step (h : Live A B m) : ∃ a b w z y, Leg A B a b w z ∧ Walk m w y ∧ Live a b y := by
  obtain ⟨Q,l,g⟩ := h
  obtain ⟨a,b,w,z,y,p,d,q⟩ := g _ _ _ l
  exact ⟨a,b,w,z,y,p,d,Q,q,g⟩

theorem Live.travel (h : Live A B m) (N : ℕ) :
    ∃ (a b : ℕ) (w z : List ℕ) (y : ℕ), N ≤ w.length ∧ Leg A B a b w z ∧ Walk m w y ∧ Live a b y := by
  induction N generalizing A B m with
  | zero =>
    obtain ⟨a,b,w,z,y,p,l,g⟩ := h.step
    exact ⟨a,b,w,z,y,Nat.zero_le _,p,l,g⟩
  | succ N ih =>
    obtain ⟨a,b,w,z,y,p,l,g⟩ := h.step
    obtain ⟨c,d,s,t,x,i,j,k,r⟩ := ih g
    exact ⟨c,d,w++s,z++t,x,by rw [List.length_append]; have := p.1; omega,
      p.append j,l.append k,r⟩

theorem Leg.extended (h : Leg A B a b w z) (l : Walk m w x) (g : Live a b x) :
    Extended A B m z := by
  obtain ⟨_,_,s,t,u,i,p,q,_⟩ := g.travel (z.sum+1)
  exact ⟨w++s,t,u,by rw [List.length_append]; omega,l.append q,(h.append p).2.2.1⟩

theorem Live.long (h : Live A B m) : Long A B m := by
  intro N
  obtain ⟨_,_,w,z,y,i,p,q,g⟩ := h.travel N
  exact ⟨w,z,y,i,q,p.2.2.1,p.extended q g⟩

theorem split_walk (h : Walk m (p++w) x) : ∃ y, Walk m p y ∧ Walk y w x := by
  induction p generalizing m with
  | nil => exact ⟨m,.nil _,h⟩
  | cons e p ih =>
    rw [List.cons_append] at h
    cases h with
    | cons g h =>
      obtain ⟨y,i,j⟩ := ih h
      exact ⟨y,.cons g i,j⟩

theorem Leg.after (h : Leg A B a b (p++w) (q++z)) (e : p.length=q.length)
    (l : Walk m (p++w) x) (g : Live a b x) : After A B m p q := by
  obtain ⟨y,i,j⟩ := split_walk l
  refine ⟨e,y,i,?_⟩
  intro N
  obtain ⟨c,d,s,t,u,k,r,f,b'⟩ := g.travel N
  have u₁ := (h.append r).2.2.1
  have u₂ := (h.append r).extended (l.append f) b'
  rw [List.append_assoc,List.append_assoc] at u₁
  rw [List.append_assoc] at u₂
  exact ⟨w++s,z++t,u,by rw [List.length_append]; omega,j.append f,u₁,u₂⟩

theorem Leg.exclude (hm : Least K m) (ha : 0 < A) (hb : 0 < B)
    (h : Leg A B a b w (q++z)) (l : Walk m w x) (g : Live a b x)
    (r : Ready A B m q R) (co : Nat.Coprime 2 B) (hr : 0 < R)
    (c : 13*R < 12*m*2^q.sum) : False := by
  have hj := h.2.2.1.1
  rw [List.length_append] at hj
  have e : (w.take q.length).length=q.length := by rw [List.length_take]; omega
  have i : Leg A B a b (w.take q.length ++ w.drop q.length) (q++z) := by
    rw [List.take_append_drop]; exact h
  have j : Walk m (w.take q.length ++ w.drop q.length) x := by
    rw [List.take_append_drop]; exact l
  exact buy hm ha hb r co hr c (i.after e j g)

#print axioms Leg.append
#print axioms Live.travel
#print axioms Leg.extended
#print axioms Live.long
#print axioms Leg.after
#print axioms Leg.exclude

end CollatzConjecture.PowerGapWords
