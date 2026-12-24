import Collatz.Community.Ledger.B09ThreeSmaller

/-! Joint, reversible, strictly decreasing recursion for the two auxiliary
comparisons after the B09 split. UpTo is a sufficient hypothesis, not Paid.
Includes the local pair, one and even identities for independent checking. -/
namespace CollatzConjecture.B09LoopKernel
open AdjacentSmoothTransport B09BottomDescent B09ThreeSmaller
set_option autoImplicit false
set_option maxHeartbeats 1200000
def R (P : ℕ → Prop) (m : ℕ) := P (2*m-1) ↔ P m
def A (P : ℕ → Prop) (u : ℕ) := P (3*u-2) ↔ P (3*u-1)
def UpTo (P : ℕ → Prop) (L : ℕ) := ∀ x, 0<x → 4*x≤L → Q P x
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
theorem pair {u : ℕ} (ok : u%4=3) : P (3*u-1) ↔ P (u-1) := by
  have eq : shortcutStep (shortcutStep (3*u-1))=shortcutStep (shortcutStep (u-1)) := by
    simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
  exact ((inv _).trans (inv _)).trans
    ((iff_of_eq (congrArg P eq)).trans ((inv _).trans (inv _)).symm)

theorem down (m : ℕ) : P (4*m+1) ↔ P (3*m+1) := by
  rw [odd_label inv (x:=4*m+1) (y:=2*(3*m+1)) (by omega) (by omega),double_label inv]

theorem one (a : ℕ) : R P (4*a+1) ↔ R P (3*a+1) := by
  unfold R
  rw [show 2*(4*a+1)-1=4*(2*a)+1 by omega,show 2*(3*a+1)-1=3*(2*a)+1 by omega,
    down inv,down inv a]

theorem even {m c : ℕ} (eq : m=2*c) : R P m ↔ Q P c := by
  rw [eq,R,Q,double_label inv,show 2*(2*c)=2^2*c by omega,
    shortcutLabel_two_pow_mul_sub_one inv,show (3:ℕ)^2=9 by rfl]
  exact iff_comm

theorem edge (v : ℕ) : Q P v ↔ (P v ↔ P (4*v-1)) := by
  rw [Q,show 4*v=2^2*v by omega,shortcutLabel_two_pow_mul_sub_one inv];rfl

theorem rOdd (v : ℕ) (pos : 0<v) :
    R P (4*v-1) ↔ (R P v ↔ Q P v) := by
  rw [edge inv,R,R,
    odd_label inv (x:=2*(4*v-1)-1) (y:=3*(4*v-1)-1) (by omega) (by omega),
    pair inv (by omega : (4*v-1)%4=3),
    show 4*v-1-1=2*(2*v-1) by omega,double_label inv]
  tauto

theorem rAll (u : ℕ) (pos : 0<u) (prev : UpTo P (2*u)) : R P u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases e : u%2=0
    · rw [even inv (show u=2*(u/2) by omega)]
      exact prev _ (by omega) (by omega)
    by_cases z : u=1
    · subst u;exact Iff.rfl
    by_cases h : u%4=1
    · obtain ⟨t,rfl⟩ : ∃ t,u=4*t+1 := ⟨u/4,by omega⟩
      rw [one inv]
      exact ih _ (by omega) (by omega) (fun x p f => prev x p (by omega))
    obtain ⟨v,rfl⟩ : ∃ v,u=4*v-1 := ⟨(u+1)/4,by omega⟩
    rw [rOdd inv v (by omega)]
    exact iff_of_true (ih _ (by omega) (by omega) (fun x p f => prev x p (by omega)))
      (prev _ (by omega) (by omega))
theorem bridge (j : ℕ) : Q P (b j) ↔ (Q P (c j) ↔ R P (U j)) := by
  rw [two inv,three inv,R,odd_label inv (x:=2*U j-1) (y:=48341+59049*j)
    (by unfold U;omega) (by unfold U;omega)]
  tauto

theorem cancel (j : ℕ) : Q P (b9 j) ↔ (Q P (a j) ↔ R P (U j)) := by
  rw [B09ThreeSmaller.split inv,bridge inv]
  tauto

theorem smallB (j : ℕ) (prev : UpTo P (2*U j)) : Q P (b j) := by
  rw [bridge inv]
  exact iff_of_true (prev (c j) (by unfold c;omega) (by unfold c U;omega))
    (rAll inv _ (by unfold U;omega) prev)

theorem twice (v : ℕ) (pos : 0<v) : A P (2*v) ↔ (R P v ↔ Q P v) := by
  rw [A,R,edge inv,show 3*(2*v)-2=2*(3*v-1) by omega,double_label inv,
    odd_label inv (x:=2*v-1) (y:=3*v-1) (by omega) (by omega),
    odd_label inv (x:=4*v-1) (y:=3*(2*v)-1) (by omega) (by omega)]
  tauto

theorem turn (t : ℕ) : A P (4*t+1) ↔ A P (3*t+1) := by
  rw [A,A,show 3*(4*t+1)-2=4*(3*t)+1 by omega,down inv,
    show 3*(4*t+1)-1=2*(6*t+1) by omega,double_label inv,
    odd_label inv (x:=6*t+1) (y:=3*(3*t+1)-1) (by omega) (by omega),
    show 3*(3*t)+1=3*(3*t+1)-2 by omega]

theorem endOdd (t : ℕ) : A P (4*t+3) ↔ Q P (3*t+2) := by
  rw [A,edge inv,show 3*(4*t+3)-1=2^2*(3*t+2) by omega,
    shortcutLabel_two_pow_mul inv,show 3*(4*t+3)-2=4*(3*t+2)-1 by omega]
  exact iff_comm

theorem all (u : ℕ) (pos : 0<u) (prev : UpTo P (3*u-1)) : A P u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases e : u%2=0
    · obtain ⟨v,rfl⟩ : ∃ v,u=2*v := ⟨u/2,by omega⟩
      rw [twice inv v (by omega)]
      exact iff_of_true (rAll inv v (by omega) (fun x p f => prev x p (by omega)))
        (prev _ (by omega) (by omega))
    by_cases z : u=1
    · subst u;exact (double_label inv 1).symm
    by_cases h : u%4=1
    · obtain ⟨t,rfl⟩ : ∃ t,u=4*t+1 := ⟨u/4,by omega⟩
      rw [turn inv]
      exact ih _ (by omega) (by omega) (fun x p f => prev x p (by omega))
    obtain ⟨t,rfl⟩ : ∃ t,u=4*t+3 := ⟨u/4,by omega⟩
    rw [endOdd inv]
    exact prev _ (by omega) (by omega)

theorem root (j : ℕ) : Q P (b9 j) ↔ A P (U j) := by
  rw [nine inv,Near,A,U]
  rw [show 1+(48339+59049*j)=3*(16114+19683*j)-2 by omega,
    show 2+(48339+59049*j)=3*(16114+19683*j)-1 by omega]

def limit (u : ℕ) : ℕ :=
  if u%2=0 then 2*u else if u%4=1 then (9*u-1)/4 else 3*u-1

theorem together (j : ℕ) (prev : UpTo P (limit (U j))) :
    Q P (a j) ∧ Q P (b j) ∧ Q P (c j) ∧ Q P (b9 j) := by
  have hp : 1<U j := by unfold U;omega
  have sm : UpTo P (2*U j) := fun x p f => prev x p (by unfold limit;split_ifs <;> omega)
  have r := rAll inv _ (by omega : 0<U j) sm
  have h : Q P (b9 j) := by
    rw [root inv]
    generalize U j=u at *
    unfold limit at prev
    split_ifs at prev with e b
    · obtain ⟨v,rfl⟩ : ∃ v,u=2*v := ⟨u/2,by omega⟩
      rw [twice inv v (by omega)]
      exact iff_of_true (rAll inv _ (by omega) (fun x p f => prev x p (by omega)))
        (prev _ (by omega) (by omega))
    · obtain ⟨t,rfl⟩ : ∃ t,u=4*t+1 := ⟨u/4,by omega⟩
      rw [turn inv]
      exact all inv _ (by omega) (fun x p f => prev x p (by omega))
    exact all inv _ (by omega) prev
  exact ⟨((cancel inv j).mp h).mpr r,smallB inv j sm,
    sm _ (by unfold c;omega) (by unfold c U;omega),h⟩
#print axioms together
end CollatzConjecture.B09LoopKernel
