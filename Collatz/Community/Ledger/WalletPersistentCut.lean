import Mathlib.Logic.Relation
import Mathlib.Tactic
namespace CollatzConjecture.WalletPersistentCut
universe u v w
variable {X : Type u} {V : Type v} {L : Type w}

def atClock (step : Bool→X→X) (z : X) (bits : ℕ→Bool) : ℕ→X
  | 0=>z
  | k+1=>step (bits k) (atClock step z bits k)

def All (step : Bool→X→X) (done : X→Prop) : ℕ→X→Prop
  | 0,s=>done s
  | n+1,s=>∀ b,All step done n (step b s)

private theorem advance {p : X→Prop} {step : Bool→X→X} (stable : ∀ b s,p s → p (step b s))
    {n : ℕ} {s : X} (h : All step p n s) : All step p (n+1) s :=by
  induction n generalizing s with
  | zero=>intro b;exact stable b s h
  | succ n ih=>intro b;exact ih (h b)

theorem uniform {p : X→Prop} {step : Bool→X→X} (stable : ∀ b s,p s → p (step b s))
    (z : X) : (∃ n,All step p n z) ↔ ∀ bits,∃ j,p (atClock step z bits j) :=by
  constructor
  · rintro ⟨n,h⟩ bits
    refine ⟨n,?_⟩
    have forward (s : X) (e : ℕ→Bool) (j : ℕ) (w : All step p j s) : p (atClock step s e j) :=by
      induction j generalizing s e with
      | zero=>exact w
      | succ k ih=>
        have eq (m : ℕ) : atClock step s e (m+1) = atClock step (step (e 0) s) (fun i=>e (i+1)) m :=by
          induction m with
          | zero=>rfl
          | succ m im=>exact congrArg (step (e (m+1))) im
        rw [eq];exact ih _ _ (w (e 0))
    exact forward z bits n h
  · intro hits
    by_contra! fail
    let bad (s : X):=∀ n,¬All step p n s
    have more {s : X} (h : bad s) : ∃ b,bad (step b s) :=by
      by_contra! no
      obtain ⟨i,hi⟩:=not_forall_not.mp (no false)
      obtain ⟨j,hj⟩:=not_forall_not.mp (no true)
      have push {y : X} {u w : ℕ} (le : u≤w) (paid : All step p u y) : All step p w y :=by
        induction w,le using Nat.le_induction with
        | base=>exact paid
        | succ w hw ih=>exact advance stable ih
      apply h (max i j+1)
      intro b;cases b
      · exact push (le_max_left ..) hi
      · exact push (le_max_right ..) hj
    let bit (s : {x // bad x}) :=Classical.choose (more s.2)
    let go (s : {x // bad x}) : {x // bad x}:=⟨step (bit s) s.1,Classical.choose_spec (more s.2)⟩
    let start : {x // bad x}:=⟨z,fail⟩
    let seq (j : ℕ):=go^[j] start
    let e (j : ℕ):=bit (seq j)
    have eq (j : ℕ) : atClock step z e j=(seq j).1 :=by
      induction j with
      | zero=>rfl
      | succ j ih=>
        change step (bit (seq j)) (atClock step z e j)=(go^[j+1] start).1
        rw [ih,Function.iterate_succ_apply']
    obtain ⟨j,h⟩:=hits e
    rw [eq] at h
    exact (seq j).2 0 h

abbrev Path (paid free : V→V→Prop) :=Relation.EqvGen (fun i j=>paid i j ∨ free i j)
private theorem grow {paid r s : V→V→Prop} {i j : V} (h : Path paid r i j)
    (inc : ∀ a b,r a b → s a b) : Path paid s i j :=by
  induction h with
  | rel a b e=>exact .rel _ _ (e.imp_right (inc a b))
  | refl a=>exact .refl _
  | symm a b _ ih=>exact .symm _ _ ih
  | trans a b c _ _ ih jh=>exact .trans _ _ _ ih jh

private theorem eventually {paid : V→V→Prop} {r : ℕ→V→V→Prop} {a b : V}
    (mono : ∀ i j,i≤j → ∀ u v,r i u v → r j u v)
    (path : Path paid (fun u v=>∃ n,r n u v) a b) : ∃ n,Path paid (r n) a b :=by
  induction path with
  | rel a b edge=>
    rcases edge with h|⟨n,h⟩
    · exact ⟨0,.rel _ _ (Or.inl h)⟩
    · exact ⟨n,.rel _ _ (Or.inr h)⟩
  | refl a=>exact ⟨0,.refl _⟩
  | symm a b _ ih=>obtain ⟨n,p⟩:=ih;exact ⟨n,.symm _ _ p⟩
  | trans a b c _ _ ih jh=>
    obtain ⟨n,p⟩:=ih;obtain ⟨m,q⟩:=jh
    exact ⟨max n m,.trans _ _ _ (grow p (mono _ _ (le_max_left ..))) (grow q (mono _ _ (le_max_right ..)))⟩

def Joined (paid : V→V→Prop) (label : X→V→L) (a b : V) (s : X) :=
  Path paid (fun i j=>label s i=label s j) a b

theorem criterion (step : Bool→X→X) (label : X→V→L)
    (stays : ∀ bit s i j,label s i=label s j → label (step bit s) i=label (step bit s) j)
    (paid : V→V→Prop) (a b : V) (z : X) :
    (∃ n,All step (Joined paid label a b) n z) ↔
      ∀ (bits : ℕ→Bool) (cut : V→Prop), cut a → ¬cut b →
        (∀ i j,paid i j → (cut i ↔ cut j)) →
        ∃ n i j,cut i ∧ ¬cut j ∧ label (atClock step z bits n) i=label (atClock step z bits n) j :=by
  rw [uniform (p:=Joined paid label a b) (step:=step) (fun bit s h=>grow h (stays bit s)) z]
  constructor
  · intro paths bits cut lo hi pays
    obtain ⟨n,h⟩:=paths bits
    by_contra! none
    have col {i j : V} (p : Joined paid label i j (atClock step z bits n)) : cut i ↔ cut j :=by
      induction p with
      | rel i j e=>
        rcases e with e|e
        · exact pays _ _ e
        · constructor
          · intro l;by_contra r;exact none n _ _ l r e
          · intro r;by_contra l;exact none n _ _ r l e.symm
      | refl i=>rfl
      | symm i j h ih=>exact ih.symm
      | trans i j k _ _ ih jh=>exact ih.trans jh
    exact hi ((col h).mp lo)
  · intro crosses bits
    let r (n : ℕ) (u v : V):=label (atClock step z bits n) u=label (atClock step z bits n) v
    have mono (i j : ℕ) (le : i≤j) (u v : V) (h : r i u v) : r j u v :=by
      induction j,le using Nat.le_induction with
      | base=>exact h
      | succ j hj ih=>exact stays (bits j) _ u v ih
    let E (u v : V):=Path paid (fun i j=>∃ n,r n i j) u v
    have pass {i j : V} (e : E i j) : E a i ↔ E a j :=⟨fun h=>.trans _ _ _ h e,fun h=>.trans _ _ _ h (.symm _ _ e)⟩
    by_cases h:E a b
    · exact eventually mono h
    obtain ⟨n,i,j,l,neg,e⟩:=crosses bits (E a) (.refl _) h (fun u v p=>pass (.rel _ _ (Or.inl p)))
    exact (neg ((pass (.rel _ _ (Or.inr ⟨n,e⟩))).mp l)).elim
#print axioms uniform
#print axioms criterion
end CollatzConjecture.WalletPersistentCut
