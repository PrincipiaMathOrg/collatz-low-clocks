import Collatz.Community.Ledger.PairedGapTransfer

/-!
# S46. Last separation from 1, n-da9e6c94b6

Select the latest first discrepancy among all invariant predicates
separating a point from 1. Every site over the resulting address must
omit that point. The site need not retain the original predicate.
-/
namespace CollatzConjecture.PairedLast
open PairedOrbitCover PairedGapTransfer
set_option maxHeartbeats 2800000
set_option maxRecDepth 54000

def Distinct (T : ℕ → ℕ) : Prop :=
  ∀ {b c}, Active T b → Active T c → T b=T c → b=c

def Last (T : ℕ → ℕ) (x c : ℕ) : Prop :=
  Active T c ∧ ∀ P : ℕ → Prop, Stable P → Below T P c → (Q P c ↔ (P x ↔ P 1))

def Minimum (x : ℕ) := 0<x ∧ ¬Same x 1 ∧ ∀ n, 0<n → Same x n → x≤n

/-- A cheap arm suffices. For the right comparison first replace
B(v) by A(v) via its cheaper left comparison. -/
def Arms (T : ℕ → ℕ) : Prop :=
  ∀ {c}, Active T c → ∃ v y, 0<v ∧ 0<y ∧ T (left v) ≤ T c ∧
    (c=left v ∨ (c=right v ∧ y=C v ∧ ∀ p, 0<p → p<threshold v → T (left p) < T c) ∨
      (y=B (2*v) ∧ T (left (2*v)) < T c)) ∧
    ∀ P : ℕ → Prop, Stable P → Below T P c → (Q P c ↔ (P y ↔ P (A v)))

def Numerical (T : ℕ → ℕ) : Prop :=
  ∀ x c, Minimum x → Last T x c → ∃ p, 0<p ∧ c=left p ∧ 2^40*p ≤ x

def Selected {α : Type} (T : ℕ → ℕ) (d : α → ℕ) (U Affordable : α → Prop) : Prop :=
  ∀ x c, Minimum x → Last T x c → ∃ a, U a ∧ d a=c ∧ Affordable a

variable {α : Type} {T fee : ℕ → ℕ} {d m : α → ℕ} {label : α → ℕ → Prop}
  {U Affordable : α → Prop} {P : ℕ → Prop} {x y n p v k c b : ℕ}

private def Hold (T : ℕ → ℕ) (P : ℕ → Prop) (k : ℕ) :=
  ∀ c, 0<c → c%9=1 → T c < k → Q P c

private def Sep (T : ℕ → ℕ) (x k : ℕ) :=
  ∃ P, Stable P ∧ Hold T P k ∧ ¬(P x ↔ P 1)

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

private theorem minimum (o : 0<n) (h : ¬Same n 1) :
    ∃ x, Minimum x ∧ Same n x := by
  classical
  have a : ∃ x, 0<x ∧ Same n x := ⟨n,o,0,0,rfl⟩
  obtain ⟨p,r⟩ := Nat.find_spec a
  have add (y) (g : Same (Nat.find a) y) : Same n y := by
    obtain ⟨i,j,e⟩ := r
    obtain ⟨u,w,f⟩ := g
    exact ⟨u+i,j+w,by rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,
      add_comm u j,Function.iterate_add_apply,f,Function.iterate_add_apply]⟩
  exact ⟨_,⟨p,fun g => h (add _ g),fun y q f => Nat.find_min' a ⟨q,add y f⟩⟩,r⟩

private theorem at_rank (r : Costs T fee) (o : 0<x) (j : Stable P)
    (h : Hold T P k) (l : ¬(P x ↔ P 1)) :
    ∃ c, Valid c ∧ Below T P c ∧ ¬Q P c ∧ k ≤ T c ∧ T c ≤ fee x := by
  classical
  have ex : ∃ t, ∃ c, Valid c ∧ ¬Q P c ∧ T c=t := by
    by_contra none
    have g : Below T P (left (fee x+1)) := by
      intro b z f _
      by_contra bad
      exact none ⟨_,b,⟨z,f⟩,bad,rfl⟩
    apply l
    apply r.compare j g o
    rw [r.left_eq (by omega)]
    unfold left
    omega
  obtain ⟨c,z,f,w⟩ := Nat.find_spec ex
  have g : Below T P c := by
    intro b p q t
    by_contra bad
    exact (Nat.find_min ex (t.trans_eq w)) ⟨b,⟨p,q⟩,bad,rfl⟩
  exact ⟨c,z,g,f,le_of_not_gt (fun u => f (h _ z.1 z.2 u)),
    le_of_not_gt (fun u => l (r.compare j g o u))⟩

/-- Last exists unconditionally for a nonprincipal component. -/
theorem exists_last (r : Costs T fee) (z : Distinct T) (o : 0<x) (e : ¬Same x 1) :
    ∃ c, Last T x c := by
  classical
  have a : Sep T x 0 :=
    ⟨Same x,stable x,fun _ _ _ w => by omega,fun u => e (u.mp ⟨0,0,rfl⟩)⟩
  let height := Nat.findGreatest (Sep T x) (fee x)
  have b : Sep T x height := Nat.findGreatest_spec (Nat.zero_le _) a
  have hit (P : ℕ → Prop) (j : Stable P) (h : Hold T P height) (l : ¬(P x ↔ P 1)) :
      ∃ c, Active T c ∧ T c=height ∧ ¬Q P c := by
    obtain ⟨c,f,g,t,u,v⟩ := at_rank r o j h l
    have s : Sep T x (T c) := ⟨P,j,g,l⟩
    exact ⟨c,⟨f,P,j,g,t⟩,le_antisymm (Nat.le_findGreatest v s) u,t⟩
  obtain ⟨R,i,g,bad⟩ := b
  obtain ⟨c,ac,eq,f⟩ := hit R i g bad
  have unique (P : ℕ → Prop) (j : Stable P) (l : Below T P c)
      (m : ¬(P x ↔ P 1)) : ¬Q P c := by
    have s : Hold T P height := by rw [←eq]; exact l
    obtain ⟨d,ad,w,t⟩ := hit P j s m
    exact z ad ac (w.trans eq.symm) ▸ t
  refine ⟨c,ac,?_⟩
  intro P j l
  constructor
  · intro q
    by_contra u
    exact unique P j l u q
  intro u
  by_contra no
  let F := fun n => (P n ↔ R n)
  have inv : Stable F := fun n => iff_congr (j n) (i n)
  have prior : Below T F c := by
    intro d p q w
    exact iff_congr (l _ p q w) (g _ p q (w.trans_eq eq))
  have sep : ¬(F x ↔ F 1) := by unfold F; tauto
  apply unique F inv prior sep
  unfold Q at no f ⊢; unfold F
  tauto

theorem Last.omitted (s : Sites T d m label U Affordable)
    {a : α} (l : Last T x (d a)) (u : U a) : ¬label a x := by
  have f := s.frame u
  exact fun y => f.fail ((l.2 _ f.stable (s.prior u)).mpr
    (iff_of_true y (f.earlier 1 (by decide) f.high)))

theorem Last.bounds (s : Sites T d m label U Affordable)
    {a : α} (l : Last T x (d a)) (u : U a) (o : 0<x) : m a ≤ x :=
  le_of_not_gt fun w => l.omitted s u ((s.frame u).earlier x o w)

/-- A record price for the initial interval. All earlier integers have
already been identified with 1, for *every* surviving predicate. -/
def Record (T : ℕ → ℕ) (x c : ℕ) : Prop :=
  Minimum x ∧ Last T x c ∧
    ∀ y, 0<y → y<x → ∀ P : ℕ → Prop, Stable P → Below T P c → (P y ↔ P 1)

def AtRecords (T : ℕ → ℕ) : Prop :=
  ∀ x c, Record T x c → ∃ p, 0<p ∧ c=left p ∧ 2^40*p ≤ x

def PayRecords {α : Type} (T : ℕ → ℕ) (d : α → ℕ) (U Affordable : α → Prop) : Prop :=
  ∀ x c, Record T x c → ∃ a, U a ∧ d a=c ∧ Affordable a

theorem Record.exact (s : Sites T d m label U Affordable)
    {a : α} (g : Record T x (d a)) (u : U a) : m a=x := by
  have f := s.frame u
  apply le_antisymm (g.2.1.bounds s u g.1.1)
  by_contra! l
  have hi := f.high
  exact f.missing ((g.2.2 _ (by omega) l _ f.stable (s.prior u)).mpr
    (f.earlier 1 (by decide) hi))

/-- Every remaining distinction is dominated by a record on a no
larger input, at a no smaller cost. -/
theorem dominates (r : Costs T fee) (z : Distinct T) (o : 0<n) (i : Stable P)
    (a : Below T P b) (f : ¬(P n ↔ P 1)) :
    ∃ x c, Record T x c ∧ x≤n ∧ T b ≤ T c := by
  classical
  have ex : ∃ k, 0<k ∧ ∃ R, Stable R ∧ Below T R b ∧ ¬(R k ↔ R 1) :=
    ⟨n,o,P,i,a,f⟩
  let x := Nat.find ex
  have up : x≤n := Nat.find_min' ex ⟨o,P,i,a,f⟩
  obtain ⟨p,R,j,g,t⟩ := Nat.find_spec ex
  have early (y : ℕ) (u : 0<y) (v : y<x) (S : ℕ → Prop)
      (w : Stable S) (l : Below T S b) : S y ↔ S 1 := by
    by_contra h
    exact Nat.find_min ex v ⟨u,S,w,l,h⟩
  have extra : Minimum x := by
    refine ⟨p,fun h => t (labels j h),?_⟩
    intro y u w
    by_contra! v
    exact t ((labels j w).trans (early y u v R j g))
  obtain ⟨c,h⟩ := exists_last r z extra.1 extra.2.1
  have cost : T b ≤ T c := by
    by_contra! low
    have l : Below T R c := fun k m e d => g _ m e (d.trans low)
    exact t ((h.2 R j l).mp (g _ h.1.1.1 h.1.1.2 low))
  refine ⟨x,c,⟨extra,h,?_⟩,up,cost⟩
  intro y u v S w l
  exact early y u v S w (fun k m e d => l _ m e (d.trans_le cost))

theorem physical (r : Costs T fee) (z : Distinct T) (pay : AtRecords T)
    (o : 0<n) (i : Stable P) (a : Below T P b) (f : ¬(P n ↔ P 1)) :
    ∃ p, 0<p ∧ 2^40*p ≤ n ∧ T b ≤ T (left p) := by
  obtain ⟨x,c,g,u,w⟩ := dominates r z o i a f
  obtain ⟨p,t,rfl,l⟩ := pay _ _ g
  exact ⟨p,t,l.trans u,w⟩

theorem earlier (r : Costs T fee) (z : Distinct T) (pay : AtRecords T)
    (o : 0<v) (cost : T (left v) ≤ T b)
    (i : Stable P) (a : Below T P b) (u : 0<n) (l : n<2^40*v) : P n ↔ P 1 := by
  by_contra f
  obtain ⟨p,s,t,w⟩ := physical r z pay u i a f
  have e := cost.trans w
  rw [r.left_eq o,r.left_eq s] at e
  unfold left at e
  omega

/-- The record test forces every active address to be a last separation. -/
theorem all_last (r : Costs T fee) (z : Distinct T) (arm : Arms T) (pay : AtRecords T)
    (act : Active T c) : ∃ x, Minimum x ∧ Last T x c := by
  obtain ⟨v,y,o,u,l,_,h⟩ := arm act
  have root (P : ℕ → Prop) (i : Stable P) (a : Below T P c) :
      Q P c ↔ (P y ↔ P 1) := by
    have w : P (A v) ↔ P 1 :=
      earlier r z pay o l i a (by unfold A;omega) (by unfold A;omega)
    rw [h _ i a,w]
  obtain ⟨P,i,a,f⟩ := act.2
  have no : ¬Same y 1 := fun g => f ((root _ i a).mpr (labels i g))
  obtain ⟨x,e,t⟩ := minimum u no
  refine ⟨x,e,act,?_⟩
  intro R j g
  rw [root R j g,labels j t]

/-- The extra right test is only at the endpoint's own last separation
and only where the minimum-price floor can fit below C(v). -/
def RightTest (T : ℕ → ℕ) : Prop :=
  ∀ v, 0<v → 2^40*threshold v ≤ C v → ¬Last T (C v) (right v)

theorem left_only (r : Costs T fee) (z : Distinct T) (arm : Arms T)
    (pay : AtRecords T) (stop : RightTest T) (act : Active T c) :
    ∃ q, 0<q ∧ c=left q := by
  obtain ⟨v,y,o,u,l,cases,h⟩ := arm act
  have root (P : ℕ → Prop) (i : Stable P) (a : Below T P c) :
      Q P c ↔ (P y ↔ P 1) := by
    have w : P (A v) ↔ P 1 :=
      earlier r z pay o l i a (by unfold A;omega) (by unfold A;omega)
    rw [h _ i a,w]
  obtain ⟨P,i,a,f⟩ := act.2
  have no : ¬(P y ↔ P 1) := fun g => f ((root _ i a).mpr g)
  rcases cases with e|⟨rfl,rfl,cap⟩|⟨rfl,b⟩
  · exact ⟨v,o,e⟩
  · obtain ⟨p,k,w,g⟩ := physical r z pay u i a no
    have q : threshold v ≤ p := le_of_not_gt fun t => (cap _ k t).not_ge g
    exact (stop v o ((Nat.mul_le_mul_left _ q).trans w) ⟨act,root⟩).elim
  have pos : 0<2*v := by omega
  have low := earlier r z pay pos b.le i a (n:=A (2*v))
    (by unfold A;omega) (by unfold A;omega)
  have eq := a (left (2*v)) (by unfold left;omega) (by unfold left;omega) b
  exact (no (((r.first i pos).mp eq).trans low)).elim

theorem of_records (r : Costs T fee) (s : Sites T d m label U Affordable)
    (valid : ∀ a, U a → Valid (d a))
    (z : Distinct T) (arm : Arms T) (pay : AtRecords T) (stop : RightTest T) :
    ∀ a, U a → Affordable a := by
  intro a u
  have f := s.frame u
  have hi := f.high
  have val := valid a u
  have act : Active T (d a) := ⟨val,label a,f.stable,s.prior u,f.fail⟩
  obtain ⟨q,o,eq⟩ := left_only r z arm pay stop act
  have one := f.earlier 1 (by decide) hi
  obtain ⟨p,k,l,w⟩ := physical r z pay (show 0 < m a by omega) f.stable (s.prior u)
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

theorem numerical_of_selected (s : Sites T d m label U Affordable)
    (sel : Selected T d U Affordable) : Numerical T := by
  intro x c e h
  obtain ⟨a,u,rfl,k⟩ := sel x c e h
  obtain ⟨p,o,g,l⟩ := s.pin u k
  exact ⟨p,o,g,l.trans (h.bounds s u e.1)⟩

theorem records_of_numerical (num : Numerical T) : AtRecords T ∧ RightTest T := by
  refine ⟨fun _ _ e => num _ _ e.1 e.2.1,?_⟩
  intro v o _ h
  have outside : ¬Same (C v) 1 := by
    intro g
    obtain ⟨P,i,b,f⟩ := h.1.2
    exact f ((h.2 P i b).mpr (labels i g))
  obtain ⟨x,e,k⟩ := minimum (show 0<C v by unfold C;omega) outside
  have atx : Last T x (right v) := by
    refine ⟨h.1,?_⟩
    intro P i b
    rw [h.2 P i b,labels i k]
  obtain ⟨p,f,w,_⟩ := num _ _ e atx
  unfold left right at w
  omega

theorem selected_of_gap (s : Sites T d m label U Affordable)
    (all : ∀ a, U a → Affordable a) : Selected T d U Affordable := by
  intro x c _ h
  obtain ⟨a,u,g⟩ := s.realize h.1
  exact ⟨a,u,g,all a u⟩

variable (r : Costs T fee) (s : Sites T d m label U Affordable)
    (valid : ∀ a, U a → Valid (d a)) (z : Distinct T) (arm : Arms T)
include r s valid z arm

theorem gap_iff_records : (∀ a, U a → Affordable a) ↔ AtRecords T ∧ RightTest T :=
  ⟨fun h => records_of_numerical (numerical_of_selected s (selected_of_gap s h)),
    fun h => of_records r s valid z arm h.1 h.2⟩

theorem gap_iff_numerical : (∀ a, U a → Affordable a) ↔ Numerical T :=
  ⟨fun h => numerical_of_selected s (selected_of_gap s h),
    fun h => (gap_iff_records r s valid z arm).mpr (records_of_numerical h)⟩

theorem gap_iff_selected : (∀ a, U a → Affordable a) ↔ Selected T d U Affordable :=
  ⟨selected_of_gap s,fun h => (gap_iff_numerical r s valid z arm).mpr (numerical_of_selected s h)⟩

theorem gap_iff_pay_records : (∀ a, U a → Affordable a) ↔ PayRecords T d U Affordable ∧ RightTest T := by
  constructor
  · intro g
    exact ⟨fun _ _ h => selected_of_gap s g _ _ h.1 h.2.1,
      ((gap_iff_records r s valid z arm).mp g).2⟩
  rintro ⟨g,h⟩
  refine of_records r s valid z arm ?_ h
  intro x c w
  obtain ⟨a,u,rfl,f⟩ := g x c w
  obtain ⟨p,o,e,l⟩ := s.pin u f
  exact ⟨p,o,e,l.trans_eq (w.exact s u)⟩

theorem covers_iff_records : Covers threshold ↔ AtRecords T ∧ RightTest T :=
  (gapA_iff r s).symm.trans (gap_iff_records r s valid z arm)

#print axioms exists_last
#print axioms Last.bounds
#print axioms Record.exact
#print axioms dominates
#print axioms physical
#print axioms earlier
#print axioms all_last
#print axioms left_only
#print axioms of_records
#print axioms gap_iff_numerical
#print axioms gap_iff_selected
#print axioms gap_iff_pay_records
#print axioms covers_iff_records
end CollatzConjecture.PairedLast
