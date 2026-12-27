import Collatz.Community.Ledger.B09ThreeTails

/-! Comparisons at a strictly earlier rank, coupled by one common odd part. -/
namespace CollatzConjecture.B09ForkGraph
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

def norm (k a m : ℕ) : Form :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

def valid (a m c k l : ℕ) (x y : Form) : Bool :=
  let step := 2^k*3^l
  decide (0<c ∧ c<b9 a ∧ step ≤ 294912*2^m ∧
    (c%144=91 ∧ step%144=0 ∨ (c%288=244 ∨ c%288=82) ∧ step%288=0) ∧
    norm k c (3^l)=x ∧ norm k (9*c-1) (9*3^l)=y)

def jet (a d i : ℕ) : Form := (3^i*a-1,3^i*d)
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem nf (k a m t : ℕ) (x : Form) (h : norm k a m=x) :
    P (a+2^k*m*t) ↔ P (value x t) := by
  subst x
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

theorem edge (a m c k l : ℕ) (x y : Form) (ok : valid a m c k l x y=true)
    (t : ℕ) (paid : Paid P (b9 (a+2^m*t))) : P (value x t) ↔ P (value y t) := by
  simp only [valid,decide_eq_true_eq] at ok
  obtain ⟨pos,lo,ds,mod,hx,hy⟩ := ok
  have h : Q P (c+2^k*3^l*t) := by
    refine paid _ (Nat.add_pos_left pos _) ?_ ?_
    · rcases mod with ⟨u,v⟩|⟨u|u,v⟩
      · exact Or.inl (test_mod _ _ _ _ _ u v)
      · exact Or.inr (Or.inl (test_mod _ _ _ _ _ u v))
      · exact Or.inr (Or.inr (test_mod _ _ _ _ _ u v))
    · rw [show b9 (a+2^m*t)=b9 a+294912*2^m*t by unfold b9;ring]
      exact Nat.add_lt_add_of_lt_of_le lo (Nat.mul_le_mul_right _ ds)
  unfold Q at h
  have e : 9*(c+2^k*3^l*t)-1=9*c-1+2^k*(9*3^l)*t := by
    rw [mul_add,show 9*(2^k*3^l*t)=2^k*(9*3^l)*t by ring];omega
  rw [e,nf inv _ _ _ t _ hx,nf inv _ _ _ t _ hy] at h
  exact h

theorem finish (a m : ℕ) (x y : Form)
    (ok : norm m (48340+59049*a) 59049=x ∧ norm m (48341+59049*a) 59049=y)
    (t : ℕ) (eq : P (value x t) ↔ P (value y t)) : Q P (b9 (a+2^m*t)) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(a+2^m*t))=48340+59049*a+2^m*59049*t by ring,
      show 2+(48339+59049*(a+2^m*t))=48341+59049*a+2^m*59049*t by ring,
      nf inv _ _ _ t _ ok.1, nf inv _ _ _ t _ ok.2]
  exact eq

private theorem pair {u : ℕ} (ok : u%4=3) : P (3*u-1) ↔ P (u-1) := by
  have eq : shortcutStep (shortcutStep (3*u-1))=shortcutStep (shortcutStep (u-1)) := by
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega
  exact ((inv _).trans (inv _)).trans
    ((iff_of_eq (congrArg P eq)).trans ((inv _).trans (inv _)).symm)

/-- All adjacent joins with the appropriate parity hold simultaneously. -/
theorem coupled (a d t : ℕ) (ha : 0<a) :
    ∃ r : ℕ, r%2=1 ∧ ∀ i : ℕ, 3^i*r%4=3 →
      (P (value (jet a d i) t) ↔ P (value (jet a d (i+1)) t)) := by
  obtain ⟨k,q,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (show a+d*t≠0 by omega)
  have h (i : ℕ) : P (value (jet a d i) t) ↔ P (3^i*(3^k*q)-1) := by
    have pos : 0 < 3^i*a := by positivity
    have h' : value (jet a d i) t=3^i*(a+d*t)-1 := by
      unfold value jet
      dsimp
      rw [mul_add,←mul_assoc]
      omega
    rw [h', e, mul_left_comm,shortcutLabel_two_pow_mul_sub_one inv, mul_left_comm]
  refine ⟨3^k*q, Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow.mul odd), ?_⟩
  intro i ok
  rw [h,h,pow_succ',mul_assoc]
  exact (pair inv ok).symm

end CollatzConjecture.B09ForkGraph
