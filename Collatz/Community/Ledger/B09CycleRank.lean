import Collatz.Community.Ledger.B09LateReturn
import Collatz.Community.Ledger.B09DescentClock

/-! A rank for actual convergence disagreements. The arm that fails to
reach 1 may be replaced using paid comparisons. Only the other arm
requires positive net progress and a test that rules out clock overshoot. -/
namespace CollatzConjecture.B09CycleRank
open AdjacentSmoothTransport B09BottomDescent B09LateReturn
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
local notation "T" => shortcutStep

/-- The first argument is the allegedly failing arm. -/
def Bad (x y : ℕ) : Prop := ¬ Reaches x ∧ Reaches y

/-- Written using an explicit proof of convergence. The definition
never needs to decide whether a general input reaches 1. -/
noncomputable def rank (y : ℕ) (h : Reaches y) : ℕ :=
  Nat.find (show ∃ k : ℕ, T^[k] y = 1 from h)

theorem exact_rank (y : ℕ) (h : Reaches y) : T^[rank y h] y = 1 :=
  Nat.find_spec (show ∃ k : ℕ, T^[k] y = 1 from h)

theorem height (y n : ℕ) : y ≤ 2^n*(T^[n] y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    have h : y ≤ 2*T y := by
      rcases show y%2=0 ∨ y%2=1 by omega with e|e
      · rw [shortcutStep_of_mod_two_eq_zero e];omega
      · rw [shortcutStep_of_mod_two_eq_one e];omega
    rw [Function.iterate_succ_apply,pow_succ',Nat.mul_assoc]
    exact h.trans (Nat.mul_le_mul_left 2 (ih (T y)))

/-- Safe on the destination pair. The clock offset n is the number
of steps taken by the new convergent arm to meet the old one. -/
def Safe (H n x y : ℕ) : Prop :=
  (T^[n] y=1 ∨ T^[n] y=2) → 2048*x<H

theorem affine {H n x y A C : ℕ} (line : x≤A*y+C)
    (budget : 2048*(A*2^(n+1)+C)<H) : Safe H n x y := by
  intro e
  have bound := (height y n).trans (Nat.mul_le_mul_left (2^n)
    (show T^[n] y≤2 by omega))
  rw [←pow_succ] at bound
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2048
    (line.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A bound) C))) budget

/-- All named A,D,N,E,I,F,L,J,K,M,R pairs and the two comparisons
of X,Y,Z have this envelope in either orientation. -/
def Envelope (x y : ℕ) : Prop := x≤27*y+9 ∧ y≤27*x+9

theorem standard {j n x y : ℕ} (e : Envelope x y) (lag : n≤1) :
    Safe (b9 j) n x y := by
  apply affine e.1
  unfold b9
  rcases show n=0 ∨ n=1 by omega with rfl|rfl <;> omega

theorem wide {j n x y : ℕ} (e : x≤243*y+81) (lag : n≤1)
    (big : 7≤j) : Safe (b9 j) n x y := by
  apply affine e
  unfold b9
  rcases show n=0 ∨ n=1 by omega with rfl|rfl <;> omega

/-- A lower-rank rewrite in the oriented relation R. The first arm
can use any transport proving the indicated implication. -/
def Lower (H : ℕ) (R : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  ∃ x' y' m n : ℕ, R x' y' ∧ 0<x' ∧ (Reaches x' → Reaches x) ∧
    T^[m] y=T^[n] y' ∧ n < m ∧ Safe H n x' y'

theorem smaller {H x y x' y' m n : ℕ} (paid : Paid Reaches H)
    (bad : Bad x y) (pos : 0<x') (pull : Reaches x' → Reaches x)
    (meet : T^[m] y=T^[n] y') (net : n < m) (safe : Safe H n x' y') :
    ∃ bad' : Bad x' y', rank y' bad'.2 + (m-n) ≤ rank y bad.2 := by
  have fail : ¬ Reaches x' := fun h => bad.1 (pull h)
  have early : m<rank y bad.2 := by
    by_contra! ge
    have hit := late (exact_rank y bad.2) ge
    rw [meet] at hit
    exact fail ((interval inv paid pos (safe hit)).mpr ⟨0,rfl⟩)
  have h : T^[rank y bad.2-m+n] y'=1 := by
    rw [Function.iterate_add_apply,←meet,←Function.iterate_add_apply,
      Nat.sub_add_cancel early.le,exact_rank]
  have yes : Reaches y' := ⟨_,h⟩
  refine ⟨⟨fail,yes⟩,?_⟩
  have bound : rank y' yes ≤ rank y bad.2-m+n :=
    Nat.find_min' (show ∃ k : ℕ, T^[k] y'=1 from yes) h
  change rank y' yes + (m-n) ≤ rank y bad.2
  omega

theorem descend {H : ℕ} {R : ℕ → ℕ → Prop} (paid : Paid Reaches H)
    (progress : ∀ x y, R x y → Bad x y → Lower H R x y)
    {x y : ℕ} (node : R x y) (bad : Bad x y) : False := by
  suffices ∀ k x y, R x y → ∀ b : Bad x y, rank y b.2=k → False from
    this _ x y node bad rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x y mem b eq
    obtain ⟨x',y',m,n,mem',pos,pull,meet,net,safe⟩ := progress x y mem b
    obtain ⟨b',dec⟩ := smaller paid b pos pull meet net safe
    exact ih (rank y' b'.2) (by omega) x' y' mem' b' rfl

theorem residual {H : ℕ} {R : ℕ → ℕ → Prop} (paid : Paid Reaches H)
    {x y : ℕ} (node : R x y) (bad : Bad x y) :
    ∃ a b, R a b ∧ Bad a b ∧ ¬Lower H R a b := by
  by_contra! h
  exact descend paid h node bad

theorem b09 {j b q g : ℕ} {R : ℕ → ℕ → Prop} (paid : Paid Reaches (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (a : R g (9*g-1)) (c : R (9*g-1) g)
    (progress : ∀ x y, R x y → Bad x y → Lower (b9 j) R x y) :
    Q Reaches (b9 j) := by
  apply (B09OddReturn.at_depth inv paid scale run).mpr
  constructor
  · intro h
    by_contra bad
    exact descend paid progress c ⟨bad,h⟩
  · intro h
    by_contra bad
    exact descend paid progress a ⟨bad,h⟩

/-- Clearing the powers of two and restoring them after the next odd
step. The old and new anchors meet with one unit of net progress. -/
theorem strip (d u : ℕ) : T^[d] (2^d*u) = u := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply,
      shortcutStep_two_mul,ih]

theorem inflate {C x y d u : ℕ} (bound : x≤C*y) (pos : 0<x)
    (e : y=2^d*u) (odd : Odd u) (big : 1<u) :
    T x ≤ C*(2^d*T u) ∧ T^[d+1] y=T^[d] (2^d*T u) ∧ 2<T^[d] (2^d*T u) := by
  have o := Nat.odd_iff.mp odd
  have t : 2*T u=3*u+1 := by rw [shortcutStep_of_mod_two_eq_one o];omega
  have s : 2*T x≤3*x+1 := by
    rcases show x%2=0 ∨ x%2=1 by omega with b|b
    · rw [shortcutStep_of_mod_two_eq_zero b];omega
    · rw [shortcutStep_of_mod_two_eq_one b];omega
  have cp : 0<C := Nat.pos_of_mul_pos_right (pos.trans_le bound)
  have gd : 0<C*2^d := by positivity
  have f : 2*(C*(2^d*T u))=3*(C*y)+C*2^d := by
    rw [show 2*(C*(2^d*T u))=C*2^d*(2*T u) by ring,t,e];ring
  rw [Function.iterate_succ_apply',e,strip,strip]
  exact ⟨by omega,rfl,by omega⟩

/-- An actual step or a pause of the failing arm. -/
def Shift (a b : ℕ) : Prop := b=a ∨ b=T a

theorem shifted {x v : ℕ} (pos : 0<x) (s : Shift x v) :
    0<v ∧ (Reaches v → Reaches x) := by
  rcases s with rfl|rfl
  · exact ⟨pos,id⟩
  refine ⟨?_,(inv _).mpr⟩
  rcases show x%2=0 ∨ x%2=1 by omega with b|b
  · rw [shortcutStep_of_mod_two_eq_zero b];omega
  · rw [shortcutStep_of_mod_two_eq_one b];omega

/-- The normalized residual. -/
def Edge (C x y : ℕ) : Prop :=
  (∃ d : ℕ, y=2^d) ∧ x%2=1 ∧ C*y<2*x ∧ x≤C*y

theorem step_or_edge {C H x y : ℕ} (paid : Paid Reaches H)
    (budget : 2048*(C*2+0)<H) (pos : 0<x) (py : 0<y)
    (bound : x≤C*y) (bad : Bad x y) :
    Edge C x y ∨ ∃ v w, Shift x v ∧ 0<v ∧ 0<w ∧ v≤C*w ∧
       ∃ b : Bad v w, rank w b.2 < rank y bad.2 := by
  obtain ⟨d,u,o,e⟩ := Nat.exists_eq_two_pow_mul_odd py.ne'
  by_cases small : u=1
  · rw [small,mul_one] at e
    cases d with
    | zero =>
      rw [pow_zero] at e
      have h := affine (n:=0) (show x≤C*y+0 by omega) budget
      exact False.elim (bad.1 ((interval inv paid pos (h (Or.inl e))).mpr ⟨0,rfl⟩))
    | succ k =>
      rw [pow_succ'] at e
      have es : C*y=2*(C*2^k) := by rw [e];ring
      by_cases keep : x%2=1 ∧ C*y<2*x
      · exact Or.inl ⟨⟨k+1,by rw [pow_succ'];exact e⟩,keep.1,keep.2,bound⟩
      obtain ⟨v,sh,bv⟩ : ∃ v, Shift x v ∧ v≤C*2^k := by
        by_cases h : x%2=1
        · exact ⟨x,Or.inl rfl,by omega⟩
        exact ⟨T x,Or.inr rfl,by rw [shortcutStep_of_mod_two_eq_zero (by omega : x%2=0)];omega⟩
      obtain ⟨pv,pull⟩ := shifted pos sh
      have meet : T^[1] y=T^[0] (2^k) := by
        rw [e,Function.iterate_one,shortcutStep_two_mul];rfl
      obtain ⟨b,drop⟩ := smaller paid bad pv pull meet (by decide)
        (affine (show v≤C*2^k+0 by omega) budget)
      exact Or.inr ⟨v,2^k,sh,pv,by positivity,bv,b,by omega⟩
  have posu : 0<u := by by_contra! h;rw [show u=0 by omega,mul_zero] at e;omega
  obtain ⟨bd,meet,h⟩ := inflate bound pos e o (by omega)
  have sh : Shift x (T x) := Or.inr rfl
  obtain ⟨pv,pull⟩ := shifted pos sh
  obtain ⟨b,drop⟩ := smaller paid bad pv pull meet (by omega) (by intro h';omega)
  exact Or.inr ⟨T x,2^d*T u,sh,pv,Nat.pos_of_mul_pos_left (pv.trans_le bd),bd,b,by omega⟩

/-- Every actual mismatch reaches an edge on the original failing
orbit before the original anchor reaches 1. The remaining anchor is
a power of two. No step count is bounded in advance. -/
theorem terminal {C H x y : ℕ} (paid : Paid Reaches H)
    (budget : 2048*(C*2+0)<H) (pos : 0<x) (py : 0<y)
    (bound : x≤C*y) (bad : Bad x y) :
    ∃ k w, Edge C (T^[k] x) w ∧ ∃ b : Bad (T^[k] x) w,
      k+rank w b.2 ≤ rank y bad.2 := by
  generalize eq : rank y bad.2 = r
  induction r using Nat.strong_induction_on generalizing x y with
  | ind r ih =>
    rcases step_or_edge paid budget pos py bound bad with e|⟨v,w,sh,p,q,l,b,drop⟩
    · exact ⟨0,y,e,bad,by omega⟩
    obtain ⟨k,a,e,b',h⟩ := ih (rank w b.2) (by omega) p q l b rfl
    rcases sh with rfl|rfl
    · exact ⟨k,a,e,b',by omega⟩
    refine ⟨k+1,a,?_⟩
    rw [Function.iterate_succ_apply]
    exact ⟨e,b',by omega⟩

#print axioms smaller
#print axioms b09
#print axioms terminal
end CollatzConjecture.B09CycleRank
