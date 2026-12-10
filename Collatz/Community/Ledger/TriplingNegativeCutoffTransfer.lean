import Collatz.Community.Ledger.TriplingMinusFiveGradeClosure

/-! Uniform exact smaller-negative cutoff. Low0 and the strict smaller
cofactor premise remain explicit. This canonical edition packages only
the required checked support: CofactorBoundary source386944e1..., ordinary
normalization from NegativeOneGradeClosure25eb4bb6..., and factor helpers
from N1SmallerCofactoredc6e7e3.../D1BoundedCompositionc1db296e....
The cutoff construction is root/313's, with independent native synthesis.
No paid negative-one closure, positive R=S interface, D1 theorem or old
unpublished module is imported. -/
namespace CollatzConjecture.NegativeCutoffTransfer
open TriplingAffineRoute TriplingTowerForkRoute
open private plain from Collatz.Community.Ledger.TriplingPairedCycleMerger
set_option maxHeartbeats 2000000

def R (P : ℕ → Prop) (n : ℕ) : Prop := P (2*3^11*n-5)
def N (P : ℕ → Prop) (k t : ℕ) : Prop := R P t ↔ R P (3^k*t-1)

private theorem double_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) : P (2*n) ↔ P n := by
  have he : Even (2*n) := ⟨n,by omega⟩
  simpa [shortcutStep,he] using hp (2*n)

private theorem power_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (a n : ℕ) : P (2^a*n) ↔ P n := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := double_label hp (2^a*n)
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h.trans ih

private theorem physical_interface {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P) (t : ℕ) :
    P (1+27*t) ↔ P (76+2187*t) := by
  have a := plain hp (10,288) (1,27) (digits "HOHHH") (by decide +kernel) t
  have b := plain hp (89,2592) (76,2187) (digits "OHOOH") (by decide +kernel) t
  simp only [value] at a b
  have c := low (10+288*t) (by omega) (by omega)
  rw [show 9*(10+288*t)-1=89+2592*t by omega] at c
  exact a.symm.trans (c.trans b)

private theorem phase_table : ∀ r : Fin 27, r.val%3≠0 →
    ∃ a : Fin 18, (2^(12+a.val)*r.val)%27=1 := by decide +kernel

/-- Every positive3-unit label is its canonical negative-five cofactor label. -/
private theorem unit_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P) (n : ℕ) (hn : 0<n) (unit : n%3≠0) :
    P n ↔ R P n := by
  obtain ⟨a,ha⟩ := phase_table ⟨n%27,Nat.mod_lt _ (by decide)⟩ (by
    simpa only [Nat.mod_mod_of_dvd n (by decide : 3∣27)] using unit)
  let A := 12+a.val
  have hphase : (2^A*n)%27=1 := by
    dsimp [A]
    simpa only [Nat.mul_mod,Nat.mod_mod] using ha
  have hx : 2^A*n=1+27*((2^A*n)/27) := by omega
  have mid := physical_interface hp low ((2^A*n)/27)
  have endeq : 76+2187*((2^A*n)/27)=81*(2^A*n)-5 := by omega
  rw [←hx,endeq] at mid
  have tail := MinusFiveGradeClosure.low0_high_grade hp low A 4 n hn (by dsimp [A]; omega)
  have tail' : P (81*(2^A*n)-5) ↔ R P n := by
    simpa [R,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using tail
  exact (power_label hp A n).symm.trans (mid.trans tail')

private def MinusOneState (P : ℕ → Prop) (H E w : ℕ) : Prop := P (2^H*3^E*w-1)

private theorem ordinary {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (ht : 0<t) :
    P (2*t-1) ↔ P (3*t-1) := by
  have p := plain hp (1,2) (2,3) (digits "O") (by decide +kernel) (t-1)
  have a : 1+2*(t-1)=2*t-1 := by omega
  have b : 2+3*(t-1)=3*t-1 := by omega
  simpa only [value,a,b] using p

private theorem ordinary_shift {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (H E w : ℕ) (hw : 0<w) :
    MinusOneState P (H+1) E w ↔ MinusOneState P H (E+1) w := by
  have h := ordinary hp (2^H*3^E*w) (by positivity)
  simpa [MinusOneState,pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

private theorem normalize {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (H E w : ℕ) (hw : 0<w) :
    MinusOneState P H E w ↔ MinusOneState P 0 (H+E) w := by
  induction H generalizing E with
  | zero => simp
  | succ H ih =>
    have a := ordinary_shift hp H E w hw
    have b := ih (E+1)
    have ee : H+(E+1)=(H+1)+E := by omega
    rw [ee] at b
    exact a.trans b

private theorem two_factor (n : ℕ) (hn : 0<n) :
    ∃ a z : ℕ, 0<z ∧ z%2=1 ∧ n=2^a*z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases even : n%2=0
    · have smaller : n/2<n := by omega
      have positive : 0<n/2 := by omega
      obtain ⟨a,z,hz,odd,shape⟩ := ih (n/2) smaller positive
      refine ⟨a+1,z,hz,odd,?_⟩
      have split : n=2*(n/2) := by omega
      rw [split,shape,pow_succ]
      ring
    · refine ⟨0,n,hn,?_,?_⟩
      · omega
      · simp

private theorem three_factor (n : ℕ) (hn : 0<n) :
    ∃ e z : ℕ, 0<z ∧ z%3≠0 ∧ n=3^e*z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases div : n%3=0
    · obtain ⟨e,z,hz,uz,shape⟩ := ih (n/3) (by omega) (by omega)
      refine ⟨e+1,z,hz,uz,?_⟩
      have split : n=3*(n/3) := by omega
      rw [split,shape,pow_succ]; ring
    · exact ⟨0,n,hn,div,by simp⟩

private theorem pow_lower (p e : ℕ) (hp : 1≤p) (he : 1≤e) : p≤p^e := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add,pow_one]
  have pp : 0<p := by omega
  have positive : 0<p^d := pow_pos pp d
  have bound : 1≤p^d := by omega
  nlinarith

def SmallerNegative (P : ℕ → Prop) (u : ℕ) : Prop :=
  ∀ t, 0<t → t<u → t%2=1 → t%3≠0 → ∀ k, 1≤k → N P k t

/-- The actual 2/3-free cofactor of x+1, for odd positive x. -/
theorem odd_crest_factor (x : ℕ) (hx : 0<x) (ox : x%2=1) :
    ∃ a b t : ℕ, 1≤a ∧ 0<t ∧ t%2=1 ∧ t%3≠0 ∧
      x+1=2^a*3^b*t ∧ 2*t≤x+1 := by
  obtain ⟨b,z,hz,uz,sz⟩ := three_factor (x+1) (by omega)
  have ze : z%2=0 := by
    have hm := congrArg (fun y : ℕ => y%2) sz
    simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,ox] at hm
    omega
  obtain ⟨a,t,ht,ot,st⟩ := two_factor z hz
  have ha : 1≤a := by
    by_contra bad
    have zero : a=0 := by omega
    rw [zero] at st
    simp only [pow_zero,one_mul] at st
    omega
  have ut : t%3≠0 := by
    intro bad
    have hm := congrArg (fun y : ℕ => y%3) st
    simp [Nat.mul_mod,bad] at hm
    exact uz hm
  have shape : x+1=2^a*3^b*t := by
    calc x+1=3^b*z := sz
         _=2^a*3^b*t := by rw [st]; ring
  have p2 := pow_lower 2 a (by decide) ha
  have p3 : 1≤(3:ℕ)^b := pow_pos (by decide : 0<(3:ℕ)) b
  have coeff : 2≤2^a*3^b := by nlinarith
  have bound := Nat.mul_le_mul_right t coeff
  exact ⟨a,b,t,ha,ht,ot,ut,shape,by omega⟩

/-- One negative-grade hypothesis transports an arbitrary odd label to its crest core. -/
theorem crest_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P)
    (x a b t : ℕ) (ha : 1≤a) (ht : 0<t)
    (shape : x+1=2^a*3^b*t) (negative : N P (a+b) t) :
    P x ↔ R P t := by
  have hk : 1≤a+b := by omega
  have kg : (3:ℕ)^(a+b)=3*3^(a+b-1) := by
    calc 3^(a+b)=3^((a+b-1)+1) := by congr 1; omega
         _=3*3^(a+b-1) := by rw [pow_succ]; ring
  have ep : 0<3^(a+b-1)*t := by positivity
  have yp : 0<3^(a+b)*t-1 := by
    rw [kg,show 3*3^(a+b-1)*t=3*(3^(a+b-1)*t) by ring]
    omega
  have yu : (3^(a+b)*t-1)%3≠0 := by
    rw [kg,show 3*3^(a+b-1)*t=3*(3^(a+b-1)*t) by ring]
    omega
  have norm := normalize hp a b t ht
  simp only [MinusOneState,pow_zero,Nat.one_mul] at norm
  have left : 2^a*3^b*t-1=x := by omega
  rw [left] at norm
  exact norm.trans ((unit_label hp low _ yp yu).trans negative.symm)

/-- Every smaller odd unit already has the label of one. -/
theorem units_below {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P)
    (u : ℕ) (negative : SmallerNegative P u) :
    ∀ t, 0<t → t<u → t%2=1 → t%3≠0 → (R P t ↔ P 1) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht cutoff ot ut
    by_cases one : t=1
    · subst t
      exact (unit_label hp low 1 (by decide) (by decide)).symm
    · have big : 1<t := by omega
      obtain ⟨a,b,v,ha,hv,ov,uv,shape,bound⟩ := odd_crest_factor t ht ot
      have smaller : v<t := by omega
      have vc : v<u := by omega
      have nv := negative v hv vc ov uv (a+b) (by omega)
      have crest := crest_label hp low t a b v ha hv shape nv
      exact (unit_label hp low t ht ut).symm.trans
        (crest.trans (ih v smaller hv vc ov uv))

/-- The cutoff is applied after removing powers of two from n, then to the
2/3-free core of that odd part plus one. -/
def CrestCoreBelow (n u : ℕ) : Prop :=
  ∃ d x a b t : ℕ, n=2^d*x ∧ 0<x ∧ x%2=1 ∧
    1≤a ∧ x+1=2^a*3^b*t ∧ 0<t ∧ t%2=1 ∧ t%3≠0 ∧ t<u

theorem label_below_cutoff {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P)
    (u : ℕ) (negative : SmallerNegative P u)
    (n : ℕ) (core : CrestCoreBelow n u) : P n ↔ P 1 := by
  obtain ⟨d,x,a,b,t,head,hx,ox,ha,shape,ht,ot,ut,cutoff⟩ := core
  have nv := negative t ht cutoff ot ut (a+b) (by omega)
  have crest := crest_label hp low x a b t ha ht shape nv
  rw [head]
  exact (power_label hp d x).trans
    (crest.trans (units_below hp low u negative t ht cutoff ot ut))

/-- Every positive input has an exact canonical-factor presentation; only its
final cofactor's strict cutoff remains conditional. -/
theorem all_positive_factorization {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P)
    (u : ℕ) (negative : SmallerNegative P u) (n : ℕ) (hn : 0<n) :
    ∃ d x a b t : ℕ, n=2^d*x ∧ 0<x ∧ x%2=1 ∧ 1≤a ∧
      x+1=2^a*3^b*t ∧ 0<t ∧ t%2=1 ∧ t%3≠0 ∧ 2*t≤x+1 ∧
      (t<u → (P n ↔ P 1)) := by
  obtain ⟨d,x,hx,ox,head⟩ := two_factor n hn
  obtain ⟨a,b,t,ha,ht,ot,ut,shape,bound⟩ := odd_crest_factor x hx ox
  refine ⟨d,x,a,b,t,head,hx,ox,ha,shape,ht,ot,ut,bound,?_⟩
  intro cutoff
  exact label_below_cutoff hp low u negative n
    ⟨d,x,a,b,t,head,hx,ox,ha,shape,ht,ot,ut,cutoff⟩

/-- In particular the boundary unit u itself is paid by smaller negative
obligations; this does not assert the label of 3u. -/
theorem boundary_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P)
    (u : ℕ) (hu : 1<u) (ou : u%2=1) (uu : u%3≠0)
    (negative : SmallerNegative P u) : R P u ↔ P 1 := by
  obtain ⟨a,b,t,ha,ht,ot,ut,shape,bound⟩ := odd_crest_factor u (by omega) ou
  have cutoff : t<u := by omega
  have h := label_below_cutoff hp low u negative u
    ⟨0,u,a,b,t,by simp,by omega,ou,ha,shape,ht,ot,ut,cutoff⟩
  exact (unit_label hp low u (by omega) uu).symm.trans h

/-- A numerical consequence of the exact core cutoff, without a unit premise on n. -/
theorem initial_segment {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P)
    (u : ℕ) (negative : SmallerNegative P u)
    (n : ℕ) (hn : 0<n) (cutoff : n+1<2*u) : P n ↔ P 1 := by
  obtain ⟨d,x,a,b,t,head,hx,ox,ha,shape,ht,ot,ut,bound,result⟩ :=
    all_positive_factorization hp low u negative n hn
  have p : 1≤(2:ℕ)^d := pow_pos (by decide : 0<(2:ℕ)) d
  have scaled := Nat.mul_le_mul_right x p
  have xn : x≤n := by omega
  exact result (by omega)

#print axioms odd_crest_factor
#print axioms crest_label
#print axioms units_below
#print axioms label_below_cutoff
#print axioms all_positive_factorization
#print axioms boundary_label
#print axioms initial_segment
end CollatzConjecture.NegativeCutoffTransfer
