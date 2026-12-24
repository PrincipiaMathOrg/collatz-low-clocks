import Collatz.Community.Ledger.PairedGapTransfer

/-!
# S46. One site per ordinary component (n-6318196875)

Use a single component predicate at its first disagreement. The retained
site may use a different label. Its first omission must not exceed the
component minimum. No projection of an arbitrary union is requested
in the sufficient test.
-/
namespace CollatzConjecture.PairedPure
open PairedOrbitCover PairedGapTransfer
set_option maxHeartbeats 2400000
set_option maxRecDepth 54000

def Extra (x : ℕ) : Prop :=
  0<x ∧ ¬Same x 1 ∧ ∀ y, 0<y → Same x y → x≤y

def Pure (T : ℕ → ℕ) (x c : ℕ) : Prop :=
  Valid c ∧ Below T (Same x) c ∧ ¬Q (Same x) c

def OneSite {α : Type} (T : ℕ → ℕ) (d m : α → ℕ) (U Affordable : α → Prop) : Prop :=
  ∀ x, Extra x → ∃ a, U a ∧ Pure T x (d a) ∧ Affordable a ∧ m a ≤ x

def OmitSite {α : Type} (T : ℕ → ℕ) (d : α → ℕ) (label : α → ℕ → Prop)
    (U Affordable : α → Prop) : Prop :=
  ∀ x, Extra x → ∃ a, U a ∧ Pure T x (d a) ∧ Affordable a ∧ ¬label a x

variable {α : Type} {T fee : ℕ → ℕ} {d m : α → ℕ} {label : α → ℕ → Prop}
  {U Affordable : α → Prop} {P : ℕ → Prop} {x y n p v k c : ℕ}

private theorem sameId (x : ℕ) : Same x x := ⟨0,0,rfl⟩

private theorem flip (h : Same x y) : Same y x := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

private theorem link (a : Same x n) (b : Same n y) : Same x y := by
  obtain ⟨i,j,e⟩ := a
  obtain ⟨u,w,f⟩ := b
  exact ⟨u+i,j+w,by rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,
    add_comm u j,Function.iterate_add_apply,f,Function.iterate_add_apply]⟩

private theorem stable (x : ℕ) : Stable (Same x) := by
  intro y
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨i+1,j,by rw [Function.iterate_succ_apply',e,← Function.iterate_succ_apply,
      Function.iterate_succ_apply']⟩
  rintro ⟨i,j,e⟩
  exact ⟨i,j+1,by rw [Function.iterate_succ_apply,e]⟩

private theorem labels (i : Stable P) (e : Same x y) : P x ↔ P y := by
  have h (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact (i n).trans (ih _)
  obtain ⟨a,b,l⟩ := e
  rw [h a x,h b y,l]

private theorem minimum (o : 0<n) (h : ¬Same n 1) :
    ∃ x, Extra x ∧ Same x n := by
  classical
  have a : ∃ x, 0<x ∧ Same n x := ⟨n,o,sameId n⟩
  obtain ⟨p,r⟩ := Nat.find_spec a
  exact ⟨_,⟨p,fun g => h (link r g),fun y q f => Nat.find_min' a ⟨q,link r f⟩⟩,flip r⟩

/-- No orbit cover is assumed here. -/
theorem exists_pure (r : Costs T fee) (e : Extra x) : ∃ c, Pure T x c := by
  classical
  have ex : ∃ k, ∃ c, Valid c ∧ ¬Q (Same x) c ∧ T c=k := by
    by_contra none
    have g : Below T (Same x) (left (fee x+1)) := by
      intro b o z _
      by_contra bad
      exact none ⟨_,b,⟨o,z⟩,bad,rfl⟩
    have w : fee x < T (left (fee x+1)) := by
      rw [r.left_eq (by omega)]
      unfold left
      omega
    exact e.2.1 ((r.compare (stable x) g e.1 w).mp (sameId _))
  obtain ⟨c,z,f,b⟩ := Nat.find_spec ex
  refine ⟨c,z,?_,f⟩
  intro j o l k
  by_contra bad
  exact (Nat.find_min ex (k.trans_eq b)) ⟨j,⟨o,l⟩,bad,rfl⟩

/-- A possible rank tie still gives strict inequality of indices. -/
theorem right_bound (r : Costs T fee) (a : 0<p) (b : 0<v)
    (l : T (left p) ≤ T (right v)) : p < threshold v := by
  have k := l.trans (r.right_le b)
  rw [r.left_eq a] at k
  have e : right v + 877166 = 9*2^80*v := by unfold right; omega
  have j := congrArg (fun n => 36864*factor v*n) e
  have w : 36864*factor v*right v + (36864*877166)*factor v =
      (36864*9*2^80)*(factor v*v) := by
    calc
      _ = 36864*factor v*(right v+877166) := by ring
      _ = 36864*factor v*(9*2^80*v) := j
      _ = _ := by ring
  have := band v
  unfold threshold
  rw [Nat.mul_assoc]
  unfold left at k
  omega

private theorem outside (e : Extra x) (o : 0<p) (b : 2^40*p ≤ x) : ¬Same x (A p) :=
  fun h => by have := e.2.2 _ (by unfold A; omega) h; unfold A at *; omega

/-- A single priced pure left failure pays the entire class at *both*
tariffs. No sites, earlier classes, or global cover are needed. -/
theorem buys_class (r : Costs T fee) (e : Extra x) (o : 0<p) (b : 2^40*p ≤ x)
    (a : Pure T x (left p)) :
    Same x (B p) ∧ (∀ n, 0<n → Same x n → Hit n (n/2^40+1)) ∧
    (∀ v, 0<v → Same x (C v) → Hit (C v) (threshold v)) := by
  have paid : Same x (B p) := by
    by_contra h
    exact a.2.2 ((r.first (stable x) o).mpr (iff_of_false h (outside e o b)))
  refine ⟨paid,?_,?_⟩
  · intro n z w
    have := e.2.2 _ z w
    exact .inr ⟨p,o,by omega,link (flip w) paid⟩
  intro v z f
  by_cases t : Same x (B v)
  · exact .inr ⟨v,z,wide v z,link (flip f) t⟩
  have l : T (left p) ≤ T (right v) := by
    by_contra! h
    exact t (((r.second (stable x) z).mp
      (a.2.1 _ (by unfold right;omega) (by unfold right;omega) h)).mp f)
  exact .inr ⟨p,o,right_bound r o z l,link (flip f) paid⟩

/-- Only the pin implication on the selected sites enters this direction. -/
theorem covers (r : Costs T fee)
    (pin : ∀ a, U a → Affordable a → ∃ p, 0<p ∧ d a=left p ∧ 2^40*p ≤ m a)
    (h : OneSite T d m U Affordable) : Covers threshold := by
  have each (x : ℕ) (e : Extra x) : (∀ n, 0<n → Same x n → Hit n (n/2^40+1)) ∧
      (∀ v, 0<v → Same x (C v) → Hit (C v) (threshold v)) := by
    obtain ⟨a,u,g,z,k⟩ := h x e
    obtain ⟨p,o,b,l⟩ := pin a u z
    rw [b] at g
    exact (buys_class r e o (l.trans k) g).2
  constructor
  · intro n z
    by_cases f : Same n 1
    · exact .inl f
    obtain ⟨x,e,w⟩ := minimum z f
    exact (each _ e).1 _ z w
  intro v z
  by_cases f : Same (C v) 1
  · exact .inl f
  obtain ⟨x,e,w⟩ := minimum (show 0<C v by unfold C;omega) f
  exact (each _ e).2 _ z w

/-- Local equivalence. At an affordable site whose first address is
pure for x, H at x is exactly preservation of its omission. -/
theorem local_iff (r : Costs T fee) (s : Sites T d m label U Affordable)
    {a : α} (e : Extra x) (u : U a) (g : Pure T x (d a)) (z : Affordable a) :
    (Hit x (x/2^40+1) ↔ ¬label a x) ∧ (¬label a x ↔ m a ≤ x) ∧
    (m a ≤ x → ∀ v, 0<v → Same x (C v) → Hit (C v) (threshold v)) := by
  obtain ⟨p,o,b,l⟩ := s.pin u z
  rw [b] at g
  have f := s.frame u
  have size : ¬label a x → m a ≤ x :=
    fun h => le_of_not_gt (fun w => h (f.earlier x e.1 w))
  have lose : 2^40*p ≤ x → ¬label a x := by
    intro lim good
    have h := (buys_class r e o lim g).1
    have fail := f.fail
    rw [b] at fail
    exact fail ((r.first f.stable o).mpr
      (iff_of_true ((labels f.stable h).mp good)
        (f.earlier _ (by unfold A;omega) (by unfold A;omega))))
  refine ⟨⟨?_,fun miss => (buys_class r e o (l.trans (size miss)) g).2.1 _ e.1 (sameId _)⟩,
    ⟨size,fun k => lose (l.trans k)⟩, fun k => (buys_class r e o (l.trans k) g).2.2⟩
  rintro (h|⟨j,oj,pj,same⟩)
  · exact (e.2.1 h).elim
  apply lose
  by_contra! bad
  have cheap : T (left j) < T (left p) := by
    rw [r.left_eq oj,r.left_eq o]
    unfold left
    omega
  have q := g.2.1 (left j) (by unfold left;omega) (by unfold left;omega) cheap
  exact (outside e oj (by omega)) (((r.first (stable x) oj).mp q).mp same)

theorem one_iff (r : Costs T fee) (s : Sites T d m label U Affordable) :
    (∀ a, U a → Affordable a) ↔ OneSite T d m U Affordable := by
  constructor
  · intro all x e
    obtain ⟨c,g⟩ := exists_pure r e
    obtain ⟨a,u,w⟩ := s.realize (c:=c) ⟨g.1,Same x,stable x,g.2⟩
    rw [← w] at g
    have h := (gapA_iff r s).mp all
    have j := local_iff r s e u g (all a u)
    exact ⟨a,u,g,all a u,j.2.1.mp (j.1.mp (h.1 _ e.1))⟩
  exact fun h => of_cover r s (covers r (fun _ => s.pin) h)

theorem omit_iff (r : Costs T fee) (s : Sites T d m label U Affordable) :
    (∀ a, U a → Affordable a) ↔ OmitSite T d label U Affordable := by
  rw [one_iff r s]
  constructor
  · intro h x e
    obtain ⟨a,u,g,z,b⟩ := h _ e
    exact ⟨a,u,g,z,(local_iff r s e u g z).2.1.mpr b⟩
  intro h x e
  obtain ⟨a,u,g,z,b⟩ := h _ e
  exact ⟨a,u,g,z,(local_iff r s e u g z).2.1.mp b⟩

#print axioms exists_pure
#print axioms right_bound
#print axioms buys_class
#print axioms covers
#print axioms local_iff
#print axioms one_iff
#print axioms omit_iff
end CollatzConjecture.PairedPure
