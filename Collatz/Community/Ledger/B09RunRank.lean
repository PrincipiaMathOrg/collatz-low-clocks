import Collatz.Community.Ledger.B09DirectRank

/-! The first failure must survive an arbitrary odd run. -/
namespace CollatzConjecture.B09RunRank
open AdjacentSmoothTransport B09BottomDescent B09DirectRank
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def Single (n : ℕ) : Prop :=
  ∃ d q : ℕ, n+1=2^(d+1)*q ∧ q%2=1 ∧ 3^(d+1)*q%4=3

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem pair {u : ℕ} (ok : u%4=3) : P (3*u-1) ↔ P (u-1) := by
  have eq : shortcutStep (shortcutStep (3*u-1))=shortcutStep (shortcutStep (u-1)) := by
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega
  exact ((inv _).trans (inv _)).trans
    ((iff_of_eq (congrArg P eq)).trans ((inv _).trans (inv _)).symm)

theorem fork {n : ℕ} (odd : n%2=1) :
    (P n ↔ P (n/2)) ∨ (Single n ∧ (P n ↔ P (3*(n+1)-1))) := by
  obtain ⟨k,q,hq,e⟩ := Nat.exists_eq_two_pow_mul_odd (show n+1≠0 by omega)
  rw [Nat.odd_iff] at hq
  cases k with
  | zero => simp at e; omega
  | succ d =>
    have m := shortcutLabel_two_pow_mul_sub_one inv (d+1) q
    rw [←e,Nat.add_sub_cancel] at m
    have h : 3^d*q%2=1 := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow.mul (Nat.odd_iff.mpr hq))
    by_cases r : 3^d*q%4=3
    · left
      rw [pow_succ',mul_assoc] at m e
      rw [m,pair inv r,←shortcutLabel_two_pow_mul_sub_one inv]
      rw [show n/2=2^d*q-1 by omega]
    have f : 3^(d+1)*q%4=3 := by rw [pow_succ',mul_assoc];omega
    refine Or.inr ⟨⟨d,q,e,hq,f⟩,m.trans ((pair inv f).symm.trans ?_)⟩
    rw [e,show 3*(2^(d+1)*q)=2^(d+1)*(3*q) by ring,
        shortcutLabel_two_pow_mul_sub_one inv,mul_left_comm]

theorem guard {y r : ℕ}
    (floor : ∀ m, 0 < m → (P y ↔ P m) → r≤37*m+333)
    {n : ℕ} (pos : 3≤n) (odd : n%2=1) (same : P y ↔ P n)
    (le : 37*(n/2)+333<r) : Single n := by
  rcases fork inv odd with h|h
  · have := floor _ (by omega : 0<n/2) (same.trans h)
    omega
  exact h.1

theorem beforeA {x : ℕ} (hx : 3≤x) : P (9*x-19) ↔ P (4*x-9) := by
  symm
  exact (odd_label inv (x:=4*x-9) (y:=6*x-13) (by omega) (by omega)).trans
    (odd_label inv (by omega) (by omega))

#print axioms fork
#print axioms guard
end CollatzConjecture.B09RunRank
