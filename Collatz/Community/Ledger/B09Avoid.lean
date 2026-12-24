import Collatz.Community.Ledger.B09Grammar

/-! A necessary orbit-wide condition on a first failure of the five tests. -/
namespace CollatzConjecture.B09Avoid
open AdjacentSmoothTransport B09BottomDescent B09Grammar
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def Meet (y n : ℕ) : Prop := ∃ a b : ℕ, shortcutStep^[a] y = shortcutStep^[b] n

/-- Includes all forward and backward representatives in the component.
The last inequality holds for every block of d odd steps and e halvings
where d ≥ 3 and 2^e = 4 mod 27, including e=2. -/
def Avoid (y r : ℕ) : Prop :=
  ∀ n, 0<n → Meet y n →
    r+288 ≤ 43*n ∧
    (∀ k, n=32*k+23 → r≤253*(k+1)) ∧
    (∀ k, n=24*k-7 → r≤253*k) ∧
    (∀ d q e u : ℕ, 3≤d → 2^e%27=4 → n+1=2^d*q → 3^d*q=2^e*u+1 →
      27*r ≤ 253*(u+7))

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem along (x a : ℕ) : P x ↔ P (shortcutStep^[a] x) := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply]; exact (inv x).trans (ih _)

private theorem loop (v : ℕ) (pos : 0<v) :
    P (8*v-7) ↔ P (9*v-7) := by
  have h : shortcutStep (shortcutStep (shortcutStep (8*v-7)))=9*v-7 := by
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega
  exact (inv _).trans ((inv _).trans ((inv _).trans (iff_of_eq (congrArg P h))))

private theorem guard {H r y : ℕ} (paid : Paid P H) (base : 2048*9<H)
    (ih : Earlier P r) (bad : ¬(P y ↔ P 1)) : Avoid y r := by
  have small (n : ℕ) (p : 0<n) (h : 43*n<r+288) : P n ↔ P 1 := by
    induction n using Nat.strong_induction_on with
    | ind n prev =>
      by_cases sm : n≤9
      · exact interval inv paid p (by omega)
      have k := ih (Node.node1plus9 (n-9)) (by omega) (by omega) (by omega)
      rw [show 1*(n-9)+9=n by omega] at k
      exact k.symm.trans (prev (n-9) (by omega) (by omega) (by omega))
  rintro n p ⟨a,b,eq⟩
  have fail : ¬(P n ↔ P 1) := by
    intro f
    apply bad
    rw [along inv y a,eq,←along inv n b,f]
  have block (d q e u : ℕ) (hd : 3≤d) (he : 2^e%27=4)
      (hn : n+1=2^d*q) (hu : 3^d*q=2^e*u+1) : 27*r ≤ 253*(u+7) := by
    have k : 27 ∣ 3^d*q := dvd_mul_of_dvd_left
      (show (3:ℕ)^3 ∣ 3^d from pow_dvd_pow 3 hd) q
    rw [hu,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,he] at k
    obtain ⟨v,hv⟩ : ∃ v, u=27*v+20 := ⟨u/27,by omega⟩
    by_contra! lt
    apply fail
    have label := shortcutLabel_two_pow_mul_sub_one inv d q
    rw [←hn,hu,Nat.add_sub_cancel,Nat.add_sub_cancel,shortcutLabel_two_pow_mul inv] at label
    have s := ih (Node.node27minus7 (v+1)) (by omega) (by omega) (by omega)
    rw [show 27*(v+1)-7=u by omega] at s
    exact label.trans (s.symm.trans (small _ (by omega) (by omega)))
  have jump (k : ℕ) (h : n=24*k-7) : r≤253*k := by
    by_contra! lt
    have c := ih (Node.node27minus7 k) (by omega) (by omega) lt
    have m := loop inv (3*k) (by omega)
    rw [show 8*(3*k)-7=n by omega,show 9*(3*k)-7=27*k-7 by omega] at m
    exact fail (m.trans (c.symm.trans (small _ (by omega) (by omega))))
  refine ⟨?_,?_,jump,block⟩
  · by_contra! t
    exact fail (small n p t)
  · intro k hk
    have h := block 3 (4*k+3) 2 (27*k+20) le_rfl (by decide) (by omega) (by omega)
    omega

def Restricted (y r : ℕ) : Prop :=
  y%32≠23 ∧ (∀ k, y=24*k-7 → r≤253*k) ∧
  (∀ k, y=243*k-7 → r≤253*(8*k))

theorem first {H L : ℕ} (paid : Paid P H) (base : 2048*3173<H)
    (failure : ¬ Test P L) :
    ∃ x y r, Core x y r ∧ 118≤x ∧ r≤L ∧ Earlier P r ∧ ¬(P y ↔ P 1) ∧
      Avoid y r ∧ Restricted y r := by
  obtain ⟨x,y,r,hy,hx,hr,ih,bad⟩ := first_core inv paid base failure
  have avoid := guard inv paid (by omega) ih bad
  refine ⟨x,y,r,hy,hx,hr,ih,bad,avoid,?_⟩
  have pos : 0<y := by cases hy <;> omega
  have m := avoid y pos ⟨0,0,rfl⟩
  refine ⟨?_,m.2.2.1,?_⟩
  · intro h
    have f := m.2.1 (y/32) (by omega)
    cases hy <;> omega
  · intro k e
    by_contra! cheap
    have h := loop inv (27*k) (by omega)
    rw [show 9*(27*k)-7=y by omega,show 8*(27*k)-7=27*(8*k)-7 by omega] at h
    have c := ih (Node.node27minus7 (8*k)) (by omega) (by omega) cheap
    have sm := (guard inv paid (by omega) ih (y:=8*k)
      (fun l => bad (h.symm.trans (c.symm.trans l))) (8*k) (by omega) ⟨0,0,rfl⟩).1
    omega

omit inv in
theorem cut {y r : ℕ} (h : Restricted y r) :
    (∀ x, 118≤x → y=9*x-19 → r=148*x → x%8≠4) ∧
    (∀ x, 118≤x → y=3*x+14 → r=85*x+157 → x%8≠1) ∧
    (∀ x, 118≤x → y=27*x-7 → r=253*x → x%9≠0) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx hy hr e
    have p := h.2.1 ((3*x-4)/8) (by omega)
    omega
  · intro x hx hy hr e
    have p := h.2.1 ((x+7)/8) (by omega)
    omega
  · intro x hx hy hr e
    have p := h.2.2 (x/9) (by omega)
    omega

theorem b09 {j : ℕ} (paid : Paid P (b9 j)) (large : 22≤j)
    (tests : ∀ {x y r}, Core x y r → 118≤x → r≤43*(48341+59049*j)-287 →
      Earlier P r → Avoid y r → Restricted y r → (P y ↔ P 1)) : Q P (b9 j) := by
  apply all_indices inv paid large
  by_contra f
  obtain ⟨_,_,_,c,h,l,i,b,a,t⟩ := first inv paid (by unfold b9;omega) f
  exact b (tests c h l i a t)

omit inv in
theorem cheaper {P' : ℕ → Prop} (inv' : ∀ n, P' n ↔ P' (shortcutStep n))
    {H X z : ℕ} (paid : Paid P' H) (base : 2048*3173<H) (p : 0<X)
    (link : 3*z+2=8*X) (tests : Test P' (253*X)) :
    Q P' z ∧ 253*X<148*(z+2) := by
  have c := induction_bound inv' paid base tests (Node.node27minus7 X) p (by omega) le_rfl
  have m := loop inv' (3*X) (by omega)
  rw [show 8*(3*X)-7=9*z-1 by omega,show 9*(3*X)-7=27*X-7 by omega] at m
  have small (n : ℕ) (pos : 0<n) (cost : 43*n<253*X+288) : P' n ↔ P' 1 := by
    induction n using Nat.strong_induction_on with
    | ind n prev =>
      by_cases sm : n≤9
      · exact interval inv' paid pos (by omega)
      have k := induction_bound inv' paid base tests (Node.node1plus9 (n-9))
        (by omega) (by omega) (by omega)
      rw [show 1*(n-9)+9=n by omega] at k
      exact k.symm.trans (prev (n-9) (by omega) (by omega) (by omega))
  exact ⟨(small z (by omega) (by omega)).trans
    ((small X p (by omega)).symm.trans (c.trans m.symm)),by omega⟩

#print axioms cheaper
#print axioms cut
#print axioms first
#print axioms b09
end CollatzConjecture.B09Avoid
