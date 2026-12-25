import Collatz.Community.Ledger.B09DescentCore

namespace CollatzConjecture.B09WideInterval
open B09BottomDescent
set_option maxHeartbeats 15000000
set_option maxRecDepth 50000
set_option autoImplicit false

/-! The same three earlier rows as in B09DescentCore, with a fourfold
larger interval. Reuse its word semantics and cover type. -/
def gate (a d : ℕ) (c : Form) : Bool :=
  decide ((c.1 % 144 = 91 ∧ c.2 % 144 = 0 ∨
      (c.1 % 288 = 244 ∨ c.1 % 288 = 82) ∧ c.2 % 288 = 0) ∧
    c.1 ≤ 512*a ∧ c.2 ≤ 512*d)

theorem gate_ok {P : ℕ → Prop} {B a d t : ℕ}
    (paid : Paid P B) (fee : 512*(a+d*t)<B) (c : Form)
    (pos : 0 < value c t) (_ : value c t%9=1) (ok : gate a d c=true) :
    P (value c t) ↔ P (9*value c t - 1) := by
  simp only [gate,decide_eq_true_eq] at ok
  apply paid _ pos
  · unfold Bottom value
    rcases ok.1 with ⟨h,g⟩ | ⟨h|h,g⟩
    · exact Or.inl (test_mod _ _ _ _ _ h g)
    · exact Or.inr (Or.inl (test_mod _ _ _ _ _ h g))
    · exact Or.inr (Or.inr (test_mod _ _ _ _ _ h g))
  · have u := Nat.mul_le_mul_right t ok.2.2
    rw [Nat.mul_assoc] at u
    have v := ok.2.1
    unfold value
    omega


def Solved (P : ℕ → Prop) (B n : ℕ) :=
  512*n<B → Drop P n

def check : Cover → ℕ → ℕ → Bool
  | .leaf l,a,d =>
    match follow (gate a d) (a,d) (unpack 1024 l) with
    | some y => decide (0<y.1 ∧ y.1<a ∧ y.2≤d)
    | none => false
  | .two x y,a,d => check x a (2*d) && check y (a+d) (2*d)
  | .three x y z,a,d => check x a (3*d) && check y (a+d) (3*d) && check z (a+2*d) (3*d)

theorem sound {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B : ℕ} (paid : Paid P B) :
    ∀ (c : Cover) (a d : ℕ), 0<a → check c a d=true → ∀ t, Solved P B (a+d*t)
  | .leaf l,a,d,_,ok,t => by
    intro fee
    simp only [check] at ok
    split at ok
    · rename_i y hy
      obtain ⟨p,q,r⟩ := of_decide_eq_true ok
      have n := Nat.mul_le_mul_right t r
      refine ⟨value y t, ?_, ?_, walk_label hp (gate_ok paid fee) _ _ _ hy⟩ <;>
        unfold value <;> omega
    · contradiction
  | .two x y,a,d,ha,ok,t => by
    simp only [check,Bool.and_eq_true] at ok
    rcases Nat.mod_two_eq_zero_or_one t with h|h
    · have eq : t=2*(t/2) := by omega
      rw [eq,←Nat.mul_assoc,mul_comm d]
      exact sound hp paid x _ _ ha ok.1 _
    · have eq : t=1+2*(t/2) := by omega
      rw [eq, Nat.mul_add, mul_one, ←Nat.add_assoc, ←Nat.mul_assoc,mul_comm d 2]
      exact sound hp paid y _ _ (by omega) ok.2 _
  | .three x y z,a,d,ha,ok,t => by
    simp only [check,Bool.and_eq_true] at ok
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h
    · have eq : t=3*(t/3) := by omega
      rw [eq,←Nat.mul_assoc,mul_comm d]
      exact sound hp paid x _ _ ha ok.1.1 _
    · have eq : t=1+3*(t/3) := by omega
      rw [eq, Nat.mul_add, mul_one, ←Nat.add_assoc, ←Nat.mul_assoc,mul_comm d 3]
      exact sound hp paid y _ _ (by omega) ok.1.2 _
    · have eq : t=2+3*(t/3) := by omega
      rw [eq, Nat.mul_add, mul_comm d 2, ←Nat.add_assoc, ←Nat.mul_assoc,mul_comm d 3]
      exact sound hp paid z _ _ (by omega) ok.2 _


theorem join2 {x y : Cover} {a d : ℕ} (l : check x a (2*d)=true)
    (r : check y (a+d) (2*d)=true) : check (.two x y) a d=true := by
  simp only [check,Bool.and_eq_true];exact ⟨l,r⟩
theorem join3 {x y z : Cover} {a d : ℕ} (l : check x a (3*d)=true)
    (m : check y (a+d) (3*d)=true) (r : check z (a+2*d) (3*d)=true) :
    check (.three x y z) a d=true := by
  simp only [check,Bool.and_eq_true];exact ⟨⟨l,m⟩,r⟩


end CollatzConjecture.B09WideInterval
