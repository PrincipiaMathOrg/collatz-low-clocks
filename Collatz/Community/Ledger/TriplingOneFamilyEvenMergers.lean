import Collatz.Community.Ledger.TriplingProfile214Core

/-! Ordinary positive comparisons for the one-family callback. Anton's relative
certificate supplies target_iff. The new one-family paper identifies the pair
u and 81u. The parity derivative below lifts a true finite equality to the
whole arithmetic progression and uses no comparisons from Below. -/
namespace CollatzConjecture.TriplingOneFamilyEvenMergers
open TriplingProfile214

set_option maxHeartbeats 1200000

def iter : ℕ → ℕ → ℕ
  | 0,x => x
  | n+1,x => iter n (stepN x)

def factor (x : ℕ) : ℕ := if x%2=0 then 1 else 3

def derivative : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,x => derivative n (stepN x) * factor x

private theorem step_shift (x y : ℕ) : stepN (x+2*y) = stepN x + factor x*y := by
  have mod2 : (x+2*y)%2=x%2 := by omega
  unfold stepN factor
  rw [mod2]; split_ifs <;> omega

/-- The denominator of the derivative is 2^n. Its numerator is exactly the
product of the odd-step factors along the parity word of the first input. -/
theorem affine_iter (n x a t : ℕ) : iter n (x+2^n*a*t)=iter n x+derivative n x*a*t := by
  induction n generalizing x a with
  | zero => simp [iter,derivative]
  | succ n ih =>
    rw [show 2^(n+1)*a*t=2*(2^n*a*t) by rw [pow_succ]; ring, iter,step_shift]
    rw [show factor x*(2^n*a*t)=2^n*(factor x*a)*t by ring,ih]
    simp only [iter,derivative]; ring

theorem lift_meet {d u D : ℕ} (hh : 2^d ∣ D)
    (point : iter d u=iter d (81*u)) (slope : derivative d u=81*derivative d (81*u)) (t : ℕ) :
    iter d (u+D*t)=iter d (81*(u+D*t)) := by
  obtain ⟨a,ha⟩ := hh
  rw [ha,show 81*(u+2^d*a*t)=81*u+2^d*(81*a)*t by ring,affine_iter,affine_iter,point,slope]; ring

private theorem label_iter {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (d u : ℕ) : P u↔P (iter d u) := by
  induction d generalizing u with
  | zero => exact Iff.rfl
  | succ d ih => exact (by simpa only [stepN_eq] using hp u : P u↔P (stepN u)).trans (ih (stepN u))

private theorem quad_label {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {v : ℕ} (odd : v%2=1) : P (4*v+1)↔P v := by
  have l₁ : stepN (4*v+1)=6*v+2 := by unfold stepN; split_ifs <;> omega
  have l₂ : stepN (6*v+2)=3*v+1 := by unfold stepN; split_ifs <;> omega
  have l₃ : stepN (3*v+1)=stepN v := by unfold stepN; split_ifs <;> omega
  have eq : iter 3 (4*v+1)=iter 1 v := by simp only [iter,l₁,l₂,l₃]
  rw [label_iter hp 3 (4*v+1),eq]; exact (label_iter hp 1 v).symm

theorem target_pair {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (k : ℕ) :
    Q P (10+144*k) ↔ (P (5+72*k) ↔ P (81*(5+72*k))) := by
  rw [target_iff hp]
  have hp' := quad_label hp (show (101+1458*k)%2=1 by omega)
  rw [show 4*(101+1458*k)+1=81*(5+72*k) by ring] at hp'
  exact iff_congr Iff.rfl hp'.symm

/-- A bound of 27 steps suffices to check a listed progression using its
intercept, its stride and the two parity derivatives. -/
def good27 (r h : ℕ) : Bool := (List.range 28).any fun d =>
  decide (2^d ∣ 72*h ∧ iter d (5+72*r)=iter d (81*(5+72*r)) ∧
    derivative d (5+72*r)=81*derivative d (81*(5+72*r)))

theorem all_cofactors {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {r h : ℕ}
    (good : good27 r h=true) (t : ℕ) : Q P (10+144*(r+h*t)) := by
  obtain ⟨d,hd,ok⟩ := List.any_eq_true.mp good
  obtain ⟨hs,he,hh⟩ := of_decide_eq_true ok
  have e := lift_meet hs he hh t
  have form : 5+72*(r+h*t)=(5+72*r)+(72*h)*t := by ring
  apply (target_pair hp _).mpr
  rw [form]
  exact (label_iter hp d _).trans (e ▸ (label_iter hp d _).symm)

theorem example1076 {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(1076+8192*t)) := all_cofactors hp (by decide +kernel) t

def Solved (k : ℕ) : Prop := ∃ r h t, good27 r h=true ∧ k=r+h*t

/-- A sufficient sparse callback can omit every proven ordinary merger. -/
theorem remove_solved {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {S : ℕ → Prop}
    (remaining : ∀ k, S k → ¬Solved k → Q P (10+144*k)) {k : ℕ} (hk : S k) : Q P (10+144*k) := by
  by_cases h : Solved k
  · obtain ⟨r,d,t,good,rfl⟩ := h; exact all_cofactors hp good t
  · exact remaining k hk h

#print axioms affine_iter
#print axioms all_cofactors
#print axioms example1076
#print axioms remove_solved
end CollatzConjecture.TriplingOneFamilyEvenMergers
