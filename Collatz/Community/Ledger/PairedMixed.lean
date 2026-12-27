import Collatz.Community.Ledger.PairedLast
import Collatz.Community.Ledger.PairedPure

/-!
# S46. The simultaneous record order, n-3d68bfb748

Interleave right requests strictly between consecutive ordinary requests.
At a right record, the single actual component is itself a separator.
-/
namespace CollatzConjecture.PairedMixed
open PairedOrbitCover PairedGapTransfer PairedLast
set_option maxHeartbeats 3800000
set_option maxRecDepth 54000

inductive Request : ℕ → ℕ → Prop
  | ordinary {x} (o : 0<x) : Request x (2*x)
  | special {v} (o : 0<v) : Request (C v) (2*(2^40*threshold v)-1)

structure Joint (T : ℕ → ℕ) (x t c : ℕ) : Prop where
  req : Request x t
  last : Last T x c
  early : ∀ y u, Request y u → u<t →
    ∀ P : ℕ → Prop, Stable P → Below T P c → (P y ↔ P 1)

def Chosen {α : Type} (T : ℕ → ℕ) (d : α → ℕ) (U Affordable : α → Prop) : Prop :=
  ∀ x t c, Joint T x t c → ∃ a, U a ∧ d a=c ∧ Affordable a

def Price (T : ℕ → ℕ) : Prop :=
  ∀ x t c, Joint T x t c → ∃ p, 0<p ∧ c=left p ∧ 2*(2^40*p) ≤ t

variable {α : Type} {T fee : ℕ → ℕ} {d m : α → ℕ} {label : α → ℕ → Prop}
  {U Affordable : α → Prop} {P : ℕ → Prop} {x y n p v k c b t u : ℕ}

private theorem labels (i : Stable P) (e : Same x y) : P x ↔ P y := by
  have h (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact (i n).trans (ih _)
  obtain ⟨a,b,l⟩ := e
  rw [h a x,h b y,l]

private theorem stable (x : ℕ) : Stable (Same x) := by
  intro y
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨i+1,j,by rw [Function.iterate_succ_apply',e,← Function.iterate_succ_apply,
      Function.iterate_succ_apply']⟩
  rintro ⟨i,j,e⟩
  exact ⟨i,j+1,by rw [Function.iterate_succ_apply,e]⟩

theorem Request.pos (f : Request x t) : 0<x := by
  cases f with
  | ordinary o => exact o
  | special o => unfold C;omega

theorem Joint.ordinary (s : Sites T d m label U Affordable) {a : α}
    (h : Joint T x (2*x) (d a)) (u : U a) : m a=x := by
  have f := s.frame u
  apply le_antisymm (h.last.bounds s u h.req.pos)
  have p := f.high
  by_contra! l
  exact f.missing ((h.early _ _ (.ordinary (show 0 < m a by omega))
    (by omega) _ f.stable (s.prior u)).mpr (f.earlier 1 (by decide) p))

theorem Joint.low (h : Joint T x (2*(2^40*threshold v)-1) c)
    (o : 0<y) (l : y<2^40*threshold v) (i : Stable P) (b : Below T P c) :
    P y ↔ P 1 := h.early _ _ (.ordinary o) (by omega) P i b

theorem Joint.interval (s : Sites T d m label U Affordable) {a : α}
    (h : Joint T (C v) (2*(2^40*threshold v)-1) (d a)) (u : U a) :
    2^40*threshold v ≤ m a ∧ m a ≤ C v := by
  refine ⟨?_,h.last.bounds s u h.req.pos⟩
  have f := s.frame u
  have p := f.high
  by_contra! l
  exact f.missing ((h.low (by omega) l f.stable (s.prior u)).mpr
    (f.earlier 1 (by decide) p))

theorem dominates (r : Costs T fee) (z : Distinct T) (req : Request n u)
    (i : Stable P) (a : Below T P b) (f : ¬(P n ↔ P 1)) :
    ∃ x t c, Joint T x t c ∧ t≤u ∧ T b ≤ T c := by
  classical
  have ex : ∃ t, ∃ x, Request x t ∧ ∃ R, Stable R ∧ Below T R b ∧ ¬(R x ↔ R 1) :=
    ⟨u,n,req,P,i,a,f⟩
  have l := Nat.find_min' ex (m:=u) ⟨n,req,P,i,a,f⟩
  obtain ⟨x,g,R,j,w,h⟩ := Nat.find_spec ex
  have no : ¬Same x 1 := fun t => h (labels j t)
  obtain ⟨c,k⟩ := exists_last r z g.pos no
  have ge : T b ≤ T c := by
    by_contra! low
    exact h ((k.2 _ j (fun _ p q m => w _ p q (m.trans low))).mp
      (w _ k.1.1.1 k.1.1.2 low))
  refine ⟨x,_,c,⟨g,k,?_⟩,l,ge⟩
  intro y u e less S st q
  by_contra bad
  exact Nat.find_min ex less ⟨y,e,S,st,fun _ o v m => q _ o v (m.trans_le ge),bad⟩

private theorem first_paid (r : Costs T fee) (o : 0<v) (l : T (left v) < T c)
    (i : Stable P) (b : Below T P c) : P (B v) ↔ P (A v) :=
  (r.first i o).mp (b _ (by unfold left;omega) (by unfold left;omega) l)

theorem right_ceiling (r : Costs T fee) (o : 0<v)
    (h : Joint T (C v) (2*(2^40*threshold v)-1) c) :
    T c ≤ max (T (left v)) (T (right v)) := by
  by_contra! high
  obtain ⟨P,i,b,f⟩ := h.last.1.2
  have low : T (left v) < T c := by omega
  have t := wide v o
  have a := h.low (show 0<A v by unfold A;omega) (by unfold A;omega) i b
  have e := b (right v) (by unfold right;omega) (by unfold right;omega) (by omega)
  apply f
  exact (h.last.2 _ i b).mpr
    (((r.second i o).mp e).trans ((first_paid r o low i b).trans a))

theorem right_price (r : Costs T fee) (o : 0<v)
    (h : Joint T (C v) (2*(2^40*threshold v)-1) c)
    (a : 0<p) (l : T (left p) ≤ T c) : p<threshold v := by
  have k := l.trans (right_ceiling r o h)
  rcases le_max_iff.mp k with w|w
  · have t := wide v o
    rw [r.left_eq a,r.left_eq o] at w
    unfold left at w
    omega
  exact PairedPure.right_bound r a o w

theorem price_of_chosen (r : Costs T fee) (s : Sites T d m label U Affordable)
    (sel : Chosen T d U Affordable) : Price T := by
  intro x t c g
  obtain ⟨a,u,rfl,b⟩ := sel _ _ _ g
  obtain ⟨p,o,e,l⟩ := s.pin u b
  refine ⟨p,o,e,?_⟩
  have w := g.req
  cases w with
  | ordinary => have := g.ordinary s u;omega
  | special k => have := right_price r k g o (by rw [e]);omega

theorem physical (r : Costs T fee) (z : Distinct T) (pay : Price T)
    (req : Request n u) (i : Stable P) (a : Below T P b) (f : ¬(P n ↔ P 1)) :
    ∃ p, 0<p ∧ 2*(2^40*p) ≤ u ∧ T b ≤ T (left p) := by
  obtain ⟨x,t,c,g,l,w⟩ := dominates r z req i a f
  obtain ⟨p,o,rfl,u⟩ := pay _ _ _ g
  exact ⟨p,o,u.trans l,w⟩

private theorem root (r : Costs T fee) (z : Distinct T) (pay : Price T)
    (o : 0<v) (l : T (left v) ≤ T b) (i : Stable P) (a : Below T P b) :
    P (A v) ↔ P 1 := by
  by_contra f
  obtain ⟨p,k,s,w⟩ := physical r z pay (.ordinary (by unfold A;omega)) i a f
  have u := l.trans w
  rw [r.left_eq o,r.left_eq k] at u
  unfold left at u
  unfold A at s
  omega

theorem left_only (r : Costs T fee) (z : Distinct T) (arm : Arms T)
    (pay : Price T) (act : Active T c) : ∃ q, 0<q ∧ c=left q := by
  obtain ⟨v,y,o,u,l,cases,h⟩ := arm act
  obtain ⟨P,i,a,f⟩ := act.2
  have no : ¬(P y ↔ P 1) :=
    fun g => f ((h _ i a).mpr (g.trans (root r z pay o l i a).symm))
  rcases cases with e|⟨rfl,rfl,cap⟩|⟨rfl,b⟩
  · exact ⟨v,o,e⟩
  · obtain ⟨p,k,w,g⟩ := physical r z pay (.special o) i a no
    exact ((cap _ k (by have := wide v o;omega)).not_ge g).elim
  have pos : 0<2*v := by omega
  exact (no ((first_paid r pos b i a).trans (root r z pay pos b.le i a))).elim

/-- One affordable site at each record suffices, including the right tariff. -/
theorem gap_iff (r : Costs T fee) (s : Sites T d m label U Affordable)
    (valid : ∀ a, U a → Valid (d a)) (z : Distinct T) (arm : Arms T) :
    (∀ a, U a → Affordable a) ↔ Chosen T d U Affordable := by
  constructor
  · intro h x t c g
    obtain ⟨a,u,b⟩ := s.realize g.last.1
    exact ⟨a,u,b,h a u⟩
  intro sel a u
  have pay := price_of_chosen r s sel
  have f := s.frame u
  have hi := f.high
  have prior := s.prior u
  have act : Active T (d a) := ⟨valid a u,label a,f.stable,prior,f.fail⟩
  obtain ⟨q,o,eq⟩ := left_only r z arm pay act
  have one := f.earlier 1 (by decide) hi
  obtain ⟨p,k,l,w⟩ := physical r z pay (.ordinary (show 0 < m a by omega)) f.stable prior
    (fun g => f.missing (g.mpr one))
  rw [eq,r.left_eq o,r.left_eq k] at w
  have small : 2^40*q ≤ m a := by unfold left at w; omega
  refine s.grant u o small ?_ ?_
  · intro v _ h
    rw [eq] at h
    unfold left right at h
    omega
  intro b
  have fail := f.fail
  rw [eq] at fail
  exact fail ((r.first f.stable o).mpr (iff_of_true b
    (f.earlier _ (by unfold A;omega) (by unfold A;omega))))

private theorem untouched (r : Costs T fee) (arm : Arms T) (o : 0<v)
    (g : Joint T (C v) (2*(2^40*threshold v)-1) c) :
    Below T (Same (C v)) c := by
  classical
  let S := Same (C v)
  have j : Stable S := stable _
  obtain ⟨R,i,a,f⟩ := g.last.1.2
  have missed : ¬(R (C v) ↔ R 1) := fun h => f ((g.last.2 _ i a).mpr h)
  by_contra no
  have ex : ∃ k, ∃ b, Valid b ∧ ¬Q S b ∧ T b=k ∧ k<T c := by
    by_contra n
    apply no
    intro b u w l
    by_contra bad
    exact n ⟨_,b,⟨u,w⟩,bad,rfl,l⟩
  obtain ⟨b,w,h,e,t⟩ := Nat.find_spec ex
  have early : Below T S b := by
    intro q p z l
    by_contra bad
    have lt := l.trans_eq e
    exact (Nat.find_min ex lt) ⟨q,⟨p,z⟩,bad,rfl,lt.trans t⟩
  have l := e.trans_lt t
  obtain ⟨p,y,u,_,le,_,eq⟩ := arm (c:=b) ⟨w,S,j,early,h⟩
  have cheap := right_price r o g u (le.trans l.le)
  have paid := g.low (show 0<A p by unfold A;omega) (by unfold A;omega) i a
  have ap : R y ↔ R (A p) :=
    (eq _ i (fun k k1 k2 k3 => a _ k1 k2 (k3.trans l))).mp (a _ w.1 w.2 l)
  have p1 : ¬S (A p) := fun s => missed ((labels i s).trans paid)
  have p2 : ¬S y := fun s => missed ((labels i s).trans (ap.trans paid))
  exact h ((eq _ j early).mpr (iff_of_false p2 p1))

/-- At a right record the class itself separates at the last address.
No auxiliary union of components is needed. -/
theorem special_pure (r : Costs T fee) (arm : Arms T) (o : 0<v)
    (g : Joint T (C v) (2*(2^40*threshold v)-1) c) : PairedPure.Pure T (C v) c := by
  have a := untouched r arm o g
  refine ⟨g.last.1.1,a,?_⟩
  intro q
  have s := ((g.last.2 _ (stable _) a).mp q).mp ⟨0,0,rfl⟩
  obtain ⟨P,i,b,f⟩ := g.last.1.2
  exact f ((g.last.2 _ i b).mpr (labels i s))

private theorem member (r : Costs T fee) (arm : Arms T) (o : 0<v)
    (g : Joint T (C v) (2*(2^40*threshold v)-1) c) :
    (∃ p, 0<p ∧ c=left p ∧ p<threshold v ∧ Same (C v) (B p)) ∨
    (∃ w, 0<w ∧ c=right w ∧ threshold w=threshold v ∧ Same (C v) (C w)) := by
  obtain ⟨p,y,a,_,low,e,h⟩ := arm g.last.1
  have cheap := right_price r o g a low
  have pure := special_pure r arm o g
  obtain ⟨P,i,b,f⟩ := g.last.1.2
  have root := g.low (show 0<A p by unfold A;omega) (by unfold A;omega) i b
  have different : ¬(P (C v) ↔ P 1) := fun w => f ((g.last.2 _ i b).mpr w)
  have absent : ¬Same (C v) (A p) := fun w => different ((labels i w).trans root)
  have own : Same (C v) y := by
    by_contra no
    exact pure.2.2 ((h _ (stable _) pure.2.1).mpr (iff_of_false no absent))
  rcases e with w|⟨w,rfl,cap⟩|⟨rfl,t⟩
  · refine .inl ⟨p,a,w,cheap,?_⟩
    by_contra no
    have z := pure.2.2
    rw [w] at z
    exact z ((r.first (stable _) a).mpr (iff_of_false no absent))
  · have lo : threshold v ≤ threshold p := by
      by_contra! lt
      have z := wide p a
      have y := g.early _ _ (.special a) (by omega) P i b
      exact f ((h _ i b).mpr (y.trans root.symm))
    have hi : threshold p ≤ threshold v := by
      by_contra! lt
      have z := wide v o
      have j := right_price r o g (show 0<threshold v by omega)
        (cap _ (by omega) lt).le
      omega
    exact .inr ⟨p,a,w,le_antisymm hi lo,own⟩
  have z : 0<2*p := by omega
  have small := right_price r o g z t.le
  have u := g.low (show 0<A (2*p) by unfold A;omega) (by unfold A;omega) i b
  exact (different ((labels i own).trans ((first_paid r z t i b).trans u))).elim

def Block (T : ℕ → ℕ) (v : ℕ) : Prop :=
  0<v ∧ Joint T (C v) (2*(2^40*threshold v)-1) (right v) ∧
  PairedPure.Pure T (C v) (right v)

def PayOrdinary {α : Type} (T : ℕ → ℕ) (d : α → ℕ) (U Affordable : α → Prop) : Prop :=
  ∀ x c, Joint T x (2*x) c → ∃ a, U a ∧ d a=c ∧ Affordable a

/-- The equal-price right case can be recentered at its own address.
The other possibility is an actual ordinary orbit meeting, at full price. -/
theorem dichotomy (r : Costs T fee) (arm : Arms T) (o : 0<v)
    (g : Joint T (C v) (2*(2^40*threshold v)-1) c) :
    (∃ p, 0<p ∧ c=left p ∧ p<threshold v ∧ Same (C v) (B p)) ∨
    (∃ w, Block T w ∧ c=right w ∧ threshold w=threshold v ∧ Same (C v) (C w)) := by
  rcases member r arm o g with h|⟨w,k,rfl,e,t⟩
  · exact .inl h
  have h : Joint T (C w) (2*(2^40*threshold w)-1) (right w) := by
    refine ⟨.special k,⟨g.last.1,?_⟩,?_⟩
    · intro P j a
      rw [g.last.2 _ j a,labels j t]
    rw [e]
    exact g.early
  exact .inr ⟨w,⟨k,h,special_pure r arm k h⟩,rfl,e,t⟩

/-- Any surviving right-hand block is an actual J failure. -/
theorem blocked (r : Costs T fee) (arm : Arms T) (h : Block T v) :
    2^40*threshold v ≤ C v ∧ ¬Hit (C v) (threshold v) := by
  obtain ⟨o,g,_⟩ := h
  obtain ⟨P,i,b,f⟩ := g.last.1.2
  have no : ¬(P (C v) ↔ P 1) := fun m => f ((g.last.2 _ i b).mpr m)
  have bound : 2^40*threshold v ≤ C v :=
    le_of_not_gt (fun l => no (g.low g.req.pos l i b))
  refine ⟨bound,?_⟩
  rintro (a|⟨p,k,l,w⟩)
  · exact no (labels i a)
  have root := g.low (show 0<A p by unfold A;omega) (by unfold A;omega) i b
  obtain ⟨u,y,s,_,low,e,step⟩ := arm g.last.1
  rcases e with d|⟨d,_,cap⟩|⟨rfl,t⟩
  · unfold left right at d;omega
  · have eq : v=u := by unfold right at d;omega
    subst u
    exact no ((labels i w).trans ((first_paid r k (cap p k l) i b).trans root))
  have a : 0<2*u := by omega
  have small := right_price r o g a t.le
  have up := g.low (show 0<A (2*u) by unfold A;omega) (by unfold A;omega) i b
  have down := g.low (show 0<A u by unfold A;omega) (by unfold A;omega) i b
  exact f ((step _ i b).mpr (((first_paid r a t i b).trans up).trans down.symm))

theorem gap_iff_two (r : Costs T fee) (s : Sites T d m label U Affordable)
    (valid : ∀ a, U a → Valid (d a)) (z : Distinct T) (arm : Arms T) :
    (∀ a, U a → Affordable a) ↔
    PayOrdinary T d U Affordable ∧ ∀ v, ¬Block T v := by
  constructor
  · intro h
    have e := (gap_iff r s valid z arm).mp h
    exact ⟨fun _ _ g => e _ _ _ g,
      fun v b => (blocked r arm b).2 (((PairedGapTransfer.gapA_iff r s).mp h).2 v b.1)⟩
  rintro ⟨h,stop⟩
  apply (gap_iff r s valid z arm).mpr
  intro x t c g
  have req := g.req
  cases req with
  | ordinary => exact h _ _ g
  | special o =>
    rcases dichotomy r arm o g with ⟨p,k,rfl,l,_⟩|⟨w,b,_⟩
    · obtain ⟨a,u,e⟩ := s.realize g.last.1
      rw [← e] at g
      have lim := (g.interval s u).1
      have small : 2^40*p ≤ m a := by omega
      have f := s.frame u
      refine ⟨a,u,e,s.grant u k small ?_ ?_⟩
      · intro v _ b
        rw [e] at b
        unfold left right at b
        omega
      intro paid
      have j := f.fail
      rw [e] at j
      exact j ((r.first f.stable k).mpr (iff_of_true paid
        (f.earlier _ (by unfold A;omega) (by unfold A;omega))))
    exact (stop _ b).elim

#print axioms Joint.ordinary
#print axioms Joint.interval
#print axioms dominates
#print axioms right_price
#print axioms physical
#print axioms gap_iff
#print axioms special_pure
#print axioms dichotomy
#print axioms blocked
#print axioms gap_iff_two
end CollatzConjecture.PairedMixed
