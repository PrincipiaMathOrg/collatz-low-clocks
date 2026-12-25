import Collatz.Community.Ledger.TieCost
import Collatz.Ledger.HLPhaseFlux
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Restricting the support of the signed phase sum
See n-54e86f81fc. Whenever all mixed dates and their immediate successors
have all finite costs at most seven, one can choose a single HLPhaseFlux
chain whose nontrivial pairs occupy five explicit types. Other dates
have no imposed cost bound. This proof makes no assertion that the
resulting signed totals stay bounded.
-/

namespace CollatzConjecture.SparseFlux

private theorem one_cofinal {P : ℕ → ℕ → Prop} (N : ℕ)
    (hit : ∀ t : ℕ, ∃ n ≥ t, ∃ x < N, P x n) :
    ∃ x < N, ∀ t : ℕ, ∃ n ≥ t, P x n := by
  classical
  induction N with
  | zero =>
    obtain ⟨_, _, x, hx, _⟩ := hit 0
    exact (Nat.not_lt_zero x hx).elim
  | succ N ih =>
    by_cases last : ∀ t : ℕ, ∃ n ≥ t, P N n
    · exact ⟨N, Nat.lt_succ_self _, last⟩
    push Not at last
    obtain ⟨cut, absent⟩ := last
    have rest : ∀ t : ℕ, ∃ n ≥ t, ∃ x < N, P x n := by
      intro t
      obtain ⟨n, hn, x, hx, p⟩ := hit (max t cut)
      have different : x ≠ N := fun eq => absent n (Nat.le_trans (Nat.le_max_right _ _) hn) (eq ▸ p)
      exact ⟨n, Nat.le_trans (Nat.le_max_left _ _) hn, x, by omega, p⟩
    obtain ⟨x, hx, p⟩ := ih rest
    exact ⟨x, Nat.lt_succ_of_lt hx, p⟩

private def extendsFor (A : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → Prop) :
    ℕ → ℕ → ℕ → Prop
  | 0, i, x => A i x
  | k+1, i, x => A i x ∧ ∃ y, R i x y ∧ extendsFor A R k (i+1) y

private theorem extendsFor_mem {A R k i x} (h : extendsFor A R k i x) : A i x := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

/-- A graph with finite nonempty levels and a parent for each vertex admits an infinite path. -/
theorem path (A : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → Prop)
    (ne : ∀ i, ∃ x, A i x) (fin : ∀ i, ∃ N, ∀ x, A i x → x < N)
    (back : ∀ i y, A (i+1) y → ∃ x, A i x ∧ R i x y) :
    ∃ X : ℕ → ℕ, (∀ i, A i (X i)) ∧ (∀ i, R i (X i) (X (i+1))) := by
  classical
  have long (k : ℕ) : ∀ i, ∃ x, extendsFor A R k i x := by
    induction k with
    | zero => exact ne
    | succ k ih =>
      intro i
      obtain ⟨y, tail⟩ := ih (i+1)
      obtain ⟨x, mem, edge⟩ := back i y (extendsFor_mem tail)
      exact ⟨x, mem, y, edge, tail⟩
  let live (i x : ℕ) := ∀ t : ℕ, ∃ k ≥ t, extendsFor A R k i x
  have root : ∃ x, live 0 x := by
    obtain ⟨N, bound⟩ := fin 0
    have hit (t : ℕ) : ∃ k ≥ t, ∃ x < N, extendsFor A R k 0 x := by
      obtain ⟨x, p⟩ := long t 0
      exact ⟨t, le_rfl, x, bound x (extendsFor_mem p), p⟩
    obtain ⟨x, _, p⟩ := one_cofinal N hit
    exact ⟨x, p⟩
  have child (i x : ℕ) (p : live i x) : ∃ y, R i x y ∧ live (i+1) y := by
    obtain ⟨N, bound⟩ := fin (i+1)
    have hit (t : ℕ) : ∃ k ≥ t, ∃ y < N, R i x y ∧ extendsFor A R k (i+1) y := by
      obtain ⟨k, hk, ext⟩ := p (t+1)
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨y, edge, tail⟩ := ext.2
        exact ⟨k, by omega, y, bound y (extendsFor_mem tail), edge, tail⟩
    obtain ⟨y, _, cofinal⟩ := one_cofinal N hit
    obtain ⟨_, _, edge, _⟩ := cofinal 0
    refine ⟨y, edge, fun t => ?_⟩
    obtain ⟨k, hk, _, ext⟩ := cofinal t
    exact ⟨k, hk, ext⟩
  let seq : (i : ℕ) → {x // live i x} :=
    Nat.rec ⟨root.choose, root.choose_spec⟩ fun i x =>
      ⟨(child i x.1 x.2).choose, (child i x.1 x.2).choose_spec.2⟩
  refine ⟨fun i => (seq i).1, ?_, fun i => (child i (seq i).1 (seq i).2).choose_spec.1⟩
  intro i
  obtain ⟨_, _, ext⟩ := (seq i).2 0
  exact extendsFor_mem ext


end CollatzConjecture.SparseFlux

namespace CollatzConjecture.SparseFlux

def Lift (d y z : ℕ) : Prop :=
  (d=1 ∧ 3*z+1=2*y) ∨ (d=2 ∧ 3*z+1=4*y) ∨
  (d=2 ∧ y%9=5 ∧ 3*z+1=4*y+2) ∨ (d=3 ∧ y%9=7 ∧ 3*z+1=8*y+2)

def Small (x : ℕ) : Prop :=
  ∃ s : ℕ, s%2=1 ∧ (3*x+1=2*s ∨ 3*x+1=4*s)

/-- The unchanged lift or one of the five possible mixed rows.
The flag records whether the preceding digit was one. -/
def Table (prev : Prop) (d x z y : ℕ) : Prop :=
  Lift d y z ∧ (x=z ∨
    (d=2 ∧ y%9=7 ∧ z%3=0 ∧ (x+2=z ∨ z+2=x)) ∨
    (d=2 ∧ y%9=1 ∧ prev ∧ x%3=2 ∧ z%3=1 ∧ x+2=z) ∨
    (d=2 ∧ y%9=5 ∧ prev ∧ x%3=2 ∧ z%3=1 ∧ z+4=x) ∨
    (d=3 ∧ y%9=7 ∧ prev ∧ x%3=2 ∧ z%3=1 ∧ x+2=z) ∨
    (d=3 ∧ y%9=7 ∧ prev ∧ x%3=2 ∧ z%3=1 ∧ z+4=x))

theorem table {prev : Prop} {d x z y : ℕ} (l : Lift d y z) (u : y%2=1)
    (o : x%2=1) (sx : Small x) (sz : Small z)
    (a : x≠z → d≠1 ∧ (z%3=0 ∨ (prev ∧ x%3=2 ∧ z%3=1)) ∧ x<z+6 ∧ z<x+6) :
    Table prev d x z y := by
  refine ⟨l,?_⟩
  by_cases eq : x=z
  · exact Or.inl eq
  obtain ⟨nd,res,lt,gt⟩ := a eq
  obtain ⟨s,hs,es⟩ := sx
  obtain ⟨t,ht,et⟩ := sz
  have oz : z%2=1 := by omega
  clear et ht t
  rcases l with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,r,h⟩|⟨rfl,r,h⟩
  · exact (nd rfl).elim
  · have two : x+2=z ∨ z+2=x := by omega
    rcases res with k|⟨p,f,k⟩
    · exact .inr (.inl ⟨rfl,by omega,k,two⟩)
    · exact .inr (.inr (.inl ⟨rfl,by omega,p,f,k,by omega⟩))
  · rcases res with k|⟨p,f,k⟩
    · omega
    · exact .inr (.inr (.inr (.inl ⟨rfl,r,p,f,k,by omega⟩)))
  · rcases res with k|⟨p,f,k⟩
    · omega
    · right; right; right; right
      rcases (show x+2=z ∨ z+4=x by omega) with v|v
      · exact .inl ⟨rfl,r,p,f,k,v⟩
      · exact .inr ⟨rfl,r,p,f,k,v⟩

theorem fees {prev : Prop} {d x z y : ℕ} (h : Table prev d x z y) :
    (3*(x:ℤ)+1-2^d*(y:ℤ)) ∈ ([-6,-4,0,2,6,14] : List ℤ) := by
  obtain ⟨l,rows⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases l with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,r,h⟩|⟨rfl,r,h⟩ <;> norm_num <;> omega


end CollatzConjecture.SparseFlux

namespace CollatzConjecture.SparseFlux
def Prev (d : ℕ → ℕ) (i : ℕ) := ∃ j, i=j+1 ∧ d j=1

def Eligible (P : ℕ → ℕ → Prop) (d : ℕ → ℕ) (i x : ℕ) :=
  P i x ∧ x%3 ≠ 0 ∧ (Prev d i → x%3=2)

structure Rules (P : ℕ → ℕ → Prop) (d : ℕ → ℕ) : Prop where
  base : ∀ i, ∃ x, P i x ∧ x%3 ≠ 0
  fin : ∀ i, ∃ N, ∀ x, P i x → x<N
  odd : ∀ {i x}, P i x → x%2=1
  small : ∀ {i x}, P i x → Small x
  one : ∀ i, d i=1 → ∃ y, P (i+1) y ∧ y%3=2
  flat : ∀ {i x z}, P i x → P i z → d i=1 → x%3=z%3
  width : ∀ {i x z}, P i x → P i z → x%3≠z%3 → x<z+6 ∧ z<x+6
  back : ∀ i y, Eligible P d (i+1) y → ∃ z, P i z ∧ Lift (d i) y z

variable {P : ℕ → ℕ → Prop} {d : ℕ → ℕ}

theorem Rules.possible (r : Rules P d) (i : ℕ) : ∃ x, Eligible P d i x := by
  by_cases prev : Prev d i
  · obtain ⟨j,rfl,h⟩ := prev
    obtain ⟨y,t,m⟩ := r.one j h
    exact ⟨y,t,by omega,fun _ => m⟩
  obtain ⟨x,p,u⟩ := r.base i
  exact ⟨x,p,u,fun e => (prev e).elim⟩

theorem Rules.select (r : Rules P d) :
    ∃ X Z : ℕ → ℕ, (∀ i, Eligible P d i (X i)) ∧ (∀ i, P i (Z i)) ∧
      (∀ i, d i=1 → Z i=X i) ∧
      (∀ i, X i≠Z i → X i%3≠Z i%3) ∧
      (∀ i, Table (Prev d i) (d i) (X i) (Z i) (X (i+1))) := by
  let A := Eligible P d
  let R := fun i x y => ∃ z, P i z ∧ (d i=1 → z=x) ∧
    (x≠z → x%3≠z%3) ∧ Table (Prev d i) (d i) x z y
  have fin : ∀ i, ∃ N, ∀ x, A i x → x<N := by
    intro i
    obtain ⟨N,p⟩ := r.fin i
    exact ⟨N,fun x h => p x h.1⟩
  have back : ∀ i y, A (i+1) y → ∃ x, A i x ∧ R i x y := by
    intro i y h
    obtain ⟨z,v,l⟩ := r.back i y h
    by_cases e : A i z
    · exact ⟨z,e,z,v,fun _ => rfl,fun w => (w rfl).elim,l,Or.inl rfl⟩
    obtain ⟨x,w⟩ := r.possible i
    have diff : x%3≠z%3 := by
      intro eq
      exact e ⟨v,eq ▸ w.2.1,fun p => eq ▸ w.2.2 p⟩
    have nd : d i≠1 := fun f => diff (r.flat w.1 v f)
    have sub : z%3=0 ∨ (Prev d i ∧ x%3=2 ∧ z%3=1) := by
      by_cases t : z%3=0
      · exact Or.inl t
      have prev : Prev d i := by
        by_contra p
        exact e ⟨v,t,fun f => (p f).elim⟩
      have two := w.2.2 prev
      exact Or.inr ⟨prev,two,by omega⟩
    exact ⟨x,w,z,v,fun f => (nd f).elim,fun _ => diff,
      table l (r.odd h.1) (r.odd w.1) (r.small w.1) (r.small v)
        (fun _ => ⟨nd,sub,r.width w.1 v diff⟩)⟩
  obtain ⟨X,v,m⟩ := path A R r.possible fin back
  change ∀ i, ∃ z, P i z ∧ (d i=1 → z=X i) ∧
    (X i≠z → X i%3≠z%3) ∧ Table (Prev d i) (d i) (X i) z (X (i+1)) at m
  let Z i := Classical.choose (m i)
  have q (i : ℕ) := Classical.choose_spec (m i)
  exact ⟨X,Z,v,fun i => (q i).1,fun i => (q i).2.1,
    fun i => (q i).2.2.1,fun i => (q i).2.2.2⟩

end CollatzConjecture.SparseFlux

namespace CollatzConjecture.SparseFlux
open TieCost

variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U : ℕ → ℝ} {x y : ℕ}

/-- A finite-cost cap at just the chosen phase controls its width. -/
theorem narrow (r : Track P S E d K U) (cost : ℕ → ℕ → ℝ)
    (step : ∀ i k, 3*cost i (k+1) = 1+2^d i * cost (i+1) k)
    (zero : ∀ i, cost i 0 = 0) (small : ∀ k, cost 0 k ≤ 7)
    (px : P 0 x) (kx : K x=U 0) (py : P 0 y) (ky : K y=U 0) :
    x<y+6 ∧ y<x+6 := by
  let F : ℕ → ℝ := Nat.rec 7 (fun i u => (3*u-1)/2^d i)
  have eq (i : ℕ) : 3*F i=1+2^d i*F (i+1) := by
    change 3*F i=1+2^d i*((3*F i-1)/2^d i)
    field_simp
    ring
  have bd (i k : ℕ) : cost i k ≤ F i := by
    induction i generalizing k with
    | zero => exact small k
    | succ i ih =>
      apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^d i by positivity)
      linarith only [step i k,eq i,ih (k+1)]
  have fp (i : ℕ) : 0 < F i := by
    have v := step i 0
    rw [zero,mul_zero] at v
    linarith only [v,bd i 1]
  have b := r.budget fp eq
  obtain ⟨lx,hx⟩ := b.zero (x:=x) (i:=0) ⟨px,by simpa using kx⟩
  obtain ⟨ly,hy⟩ := b.zero (x:=y) (i:=0) ⟨py,by simpa using ky⟩
  have F0 : F 0=7 := rfl
  have left : (x:ℝ)<y+6 := by linarith only [lx,hy,F0]
  have right : (y:ℝ)<x+6 := by linarith only [ly,hx,F0]
  exact ⟨by exact_mod_cast left,by exact_mod_cast right⟩

/-- A mixed tie on a digit one forces a spike on the very next date. -/
theorem flat_eq (r : Track P S E d K U) (p : P 0 x) (kx : K x=U 0)
    (q : P 0 y) (ky : K y=U 0) (one : d 0=1)
    (width : ∀ v w, P 1 v → K v=U 1 → P 1 w → K w=U 1 → v<w+6 ∧ w<v+6) :
    x=y := by
  have shift {z} (h : P 0 z) (k : K z=U 0) : 2*S z=3*z+1 ∧ P 1 (S z) ∧ K (S z)=U 1 := by
    have v : Visit P K U 0 z 0 := ⟨h,by simpa using k⟩
    have e : E z=1 := by have := r.count v; have := r.gap h; omega
    obtain ⟨m,price⟩ := r.move v (k:=0) (by omega)
    exact ⟨by simpa [e] using r.val h,m,by simpa using price⟩
  obtain ⟨u,v,w⟩ := shift p kx
  obtain ⟨t,j,k⟩ := shift q ky
  have := width _ _ v w j k
  have := r.odd v
  have := r.odd j
  omega

end CollatzConjecture.SparseFlux

namespace CollatzConjecture.SparseFlux
open Function Erdos1135.Tao HLPhaseBudget HLPhaseFlux

variable {a i x y z : ℕ} {b : ℤ} {n d : Seq}

def Here (a : ℕ) (b : ℤ) (n : Seq) (i x : ℕ) : Prop :=
  Odd x ∧ Visit a (b+i) x (K (n i))

/-- Only mixed dates and their immediate successors are capped. -/
def Quiet (a : ℕ) (b : ℤ) (n : Seq) : Prop :=
  ∀ i, HLRestartTies.Tied a b n i →
    (∀ k, cost n i k ≤ 7) ∧ (∀ k, cost n (i+1) k ≤ 7)

theorem eligible_at (p : Eligible (Here a b n) d i x) : At a b n i x 0 :=
  ⟨⟨p.1.1,fun t => p.2.1 (Nat.mod_eq_zero_of_dvd t),p.1.2.1⟩,
    by simpa using p.1.2.2⟩

theorem here_at (p : At a b n i x 0) : Here a b n i x :=
  ⟨p.1.odd,p.1.phase,by simpa using p.2⟩

private theorem mixed (p : Here a b n i x) (q : Here a b n i y) (t : x%3≠y%3) :
    HLRestartTies.Tied a b n i := by
  by_cases e : x%3=n i%3
  · exact ⟨y,q.1,q.2,by omega⟩
  exact ⟨x,p.1,p.2,e⟩

theorem here_width (r : Row a b n d) (c : ∀ k, cost n i k ≤ 7)
    (p : Here a b n i x) (q : Here a b n i y) : x<y+6 ∧ y<x+6 :=
  narrow (TieCost.track r i) (fun j => cost n (i+j))
    (fun j => r.cost_step _) (fun j => by simp [cost]) c
    ⟨p.1,p.2.1⟩ p.2.2 ⟨q.1,q.2.1⟩ q.2.2

private theorem here_small (r : Row a b n d) (p : Here a b n i x) : Small x := by
  have e : syracuseExponent x ≤ 2 :=
    (TieCost.track r i).cap (i:=0) (x:=x) ⟨⟨p.1,p.2.1⟩,by simpa using p.2.2⟩
  have lo := syracuseExponent_pos_of_odd p.1
  have val := two_pow_syracuseExponent_mul_syracuse x
  refine ⟨syracuse x,Nat.odd_iff.mp (syracuse_odd x),?_⟩
  rcases (show syracuseExponent x=1 ∨ syracuseExponent x=2 by omega) with h|h <;>
    rw [h] at val <;> omega

private theorem price_parent (r : Row a b n d) (q : At a b n (i+1) y 0)
    (o : Odd z) (h : 3*z+1=2^d i*y) : Here a b n i z := by
  have v : Visit a ((b+i)+1) y (K (n (i+1))) := by
    rw [add_assoc,← Nat.cast_one (R:=ℤ),← Nat.cast_add]
    exact (here_at q).2
  have w : 2^d i * K (n (i+1)) = 3*K (n i) := by
    rw [r.step]
    field_simp
  exact ⟨o,(Visit.affine r.escape o (r.pos i) h w).mp v⟩

private theorem back (r : Row a b n d) (p : Eligible (Here a b n) d (i+1) y) :
    ∃ z, Here a b n i z ∧ Lift (d i) y z := by
  have q := eligible_at p
  have cap := q.cap r
  have lo := r.pos i
  rcases (show d i=1 ∨ d i=2 ∨ d i=3 by omega) with h|h|h
  · have trit := p.2.2 ⟨i,rfl,h⟩
    have eq : 3*((2*y-1)/3)+1=2*y := by omega
    exact ⟨_,price_parent (z:=(2*y-1)/3) r q (by rw [Nat.odd_iff];omega)
      (by rw [h,pow_one]; exact eq : 3*((2*y-1)/3)+1=2^d i*y),Or.inl ⟨h,eq⟩⟩
  · by_cases e : y%3=1
    · have eq : 3*((4*y-1)/3)+1=4*y := by omega
      exact ⟨_,price_parent (z:=(4*y-1)/3) r q (by rw [Nat.odd_iff];omega)
        (by rw [h]; exact eq : 3*((4*y-1)/3)+1=2^d i*y),Or.inr (Or.inl ⟨h,eq⟩)⟩
    have cheap := q.cheap r
    have u := q.1.unit
    have t : y%9=5 := by
      unfold leastOddUnitParentExponent at cheap
      split_ifs at cheap <;> omega
    exact ⟨_,here_at ((q.five r t).2 h),.inr (.inr (.inl ⟨h,t,by omega⟩))⟩
  have t := cap.2 h
  exact ⟨_,here_at ((q.seven r t).2 h),.inr (.inr (.inr ⟨h,t,by omega⟩))⟩

theorem rules (r : Row a b n d) (c : Quiet a b n) : Rules (Here a b n) d := by
  refine ⟨fun j => ⟨_,here_at (r.arrival j),
      fun t => (r.point j).unit (Nat.dvd_of_mod_eq_zero t)⟩,?_,
    fun p => Nat.odd_iff.mp p.1,fun p => here_small r p,?_,?_,?_,fun _ _ h => back r h⟩
  · intro j
    obtain ⟨N,h⟩ := exists_nat_gt (K (n j))
    refine ⟨N,fun u v => ?_⟩
    have e := shortcutLimitScore_ge_start v.1.pos (v.2.1.hasUnboundedOrbit r.escape)
    have l : (u:ℝ) < (N:ℝ) := lt_of_le_of_lt e (v.2.2.trans_lt h)
    exact_mod_cast l
  · intro j h
    obtain ⟨v,_,e⟩ := (r.arrival j).unit_step r h
    exact ⟨_,here_at v,e⟩
  · intro j x z p q h
    by_contra t
    have m := (c j (mixed p q t)).2
    have eq := flat_eq (TieCost.track r j) (x:=x) (y:=z)
      ⟨p.1,p.2.1⟩ p.2.2 ⟨q.1,q.2.1⟩ q.2.2 h
      (fun u v e f g k => here_width r m (x:=u) (y:=v) ⟨e.1,e.2,f⟩ ⟨g.1,g.2,k⟩)
    exact t (congrArg (·%3) eq)
  · intro j x z p q t
    exact here_width r (c j (mixed p q t)).1 p q

private theorem first_clock {e : ℕ} (o : Odd y)
    (eq : 3*z+1=2^e*y) (k : ℕ) : C z (k+1)=e+C y k := by
  obtain ⟨g,h⟩ := two_pow_mul_odd_cancel (syracuse_odd _) o
    ((two_pow_syracuseExponent_mul_syracuse z).trans eq)
  rw [C,g,h]

theorem clocks (r : Row a b n d) (p : At a b n (i+1) y 0)
    (l : Lift (d i) y z) (k : ℕ) : C z (k+1) = d i + C y k := by
  rcases l with ⟨h,e⟩|⟨h,e⟩|⟨h,t,e⟩|⟨h,_,e⟩
  · rw [h]
    exact first_clock (e:=1) p.1.odd e k
  · rw [h]
    exact first_clock (e:=2) p.1.odd e k
  · have good := HLRestartRaise.Good.run (p.twice r (by omega)).1
    have o : Odd (2*y+1) := by rw [Nat.odd_iff]; omega
    have f : 3*z+1=2^1*(2*y+1) := by omega
    rw [first_clock o f,Cdouble good p.1.odd]
    omega
  · have o : Odd (4*y+1) := by rw [Nat.odd_iff]; omega
    have f : 3*z+1=2^1*(4*y+1) := by omega
    rw [first_clock o f,Cquad p.1.odd]
    omega

/-- A single choice of pairs for the entire row. The cap in Quiet is
only on mixed phases and the immediately following phases. -/
theorem five_types (r : Row a b n d) (c : Quiet a b n) :
    ∃ X Z, HLPhaseFlux.Chain a b n d X Z ∧
      (∀ i, X i≠Z i → X i%3≠Z i%3) ∧
      (∀ i, Table (Prev d i) (d i) (X i) (Z i) (X (i+1))) ∧
      ∀ i, (3*(X i:ℤ)+1-2^(d i)*(X (i+1):ℤ)) ∈ ([-6,-4,0,2,6,14] : List ℤ) := by
  obtain ⟨X,Z,p,q,w,v,t⟩ := (rules r c).select
  have unit : ∀ i, At a b n i (X i) 0 := fun i => eligible_at (p i)
  exact ⟨X,Z,⟨unit,q,w,fun i k => clocks r (unit (i+1)) (t i).1 k⟩,
    v,t,fun i => fees (t i)⟩

theorem high_on_five (r : Row a b n d) (c : Quiet a b n) (p : Point a (b+i) x)
    (big : ∀ m B : ℕ, ∃ j ≥ m, B < syracuseExponent (syracuse^[j] x)) :
    ∃ X Z, HLPhaseFlux.Chain a b n d X Z ∧
      (∀ j, X j≠Z j → X j%3≠Z j%3) ∧
      (∀ j, Table (Prev d j) (d j) (X j) (Z j) (X (j+1))) ∧
      ∀ m w B : ℕ, ∃ k ≥ m, ∀ t ≤ w, (B:ℤ) < total X Z i (k+t) := by
  obtain ⟨X,Z,h,v,t,_⟩ := five_types r c
  exact ⟨X,Z,h,v,t,h.high r p big⟩

#print axioms five_types
#print axioms high_on_five
end CollatzConjecture.SparseFlux
