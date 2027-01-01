import Collatz.Community.Ledger.B09JoinedCore
/-! The first 9-to-8 descent leaves the endpoints 429201+524288j
and 429198+524288j. The comparison budget stays at the original H. -/
namespace CollatzConjecture.B09TritPath
open B09BottomDescent AdjacentSmoothTransport B09ExactJoin
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 9000

def Meet (P : ℕ → Prop) (j : ℕ) := P (429201+524288*j) ↔ P (429198+524288*j)
def test (p : Join) : Bool :=
  follow (B09ExactJoin.allow p) (429201+524288*p.a,524288*p.d) (unpack 1024 p.word)
     == some (429198+524288*p.a,524288*p.d)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem along (p : Join) (ok : test p=true) (t : ℕ)
    (paid : Paid P (b9 (p.a+p.d*t))) : Meet P (p.a+p.d*t) := by
  have g (c : Form) (pos : 0<value c t) (_ : value c t%9=1)
      (go : B09ExactJoin.allow p c = true) :
      P (value c t) ↔ P (9*value c t-1) := by
    simp only [B09ExactJoin.allow,decide_eq_true_eq] at go
    apply paid _ pos
    · unfold Bottom value
      rcases go.1 with ⟨a,b⟩ | ⟨a|a,b⟩
      · exact Or.inl (test_mod _ _ _ _ _ a b)
      · exact Or.inr (Or.inl (test_mod _ _ _ _ _ a b))
      · exact Or.inr (Or.inr (test_mod _ _ _ _ _ a b))
    rw [show b9 (p.a+p.d*t)=b9 p.a+294912*p.d*t by unfold b9;ring]
    exact Nat.add_lt_add_of_lt_of_le go.2.1 (Nat.mul_le_mul_right _ go.2.2)
  simp only [test,beq_iff_eq] at ok
  have e := walk_label inv g _ _ _ ok
  unfold Meet
  unfold value at e
  simp only [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc] at e ⊢
  exact e

theorem meet {j : ℕ} {rows : List Join} (paid : Paid P (b9 j))
    (ok : rows.all test=true) (hit : Found rows j) : Meet P j := by
  obtain ⟨p,h,e⟩ := List.any_eq_true.mp hit
  have eq : j=p.a+p.d*(j/p.d) := by
    rw [←show j%p.d=p.a from beq_iff_eq.mp e,Nat.mod_add_div]
  have a := along inv p (List.all_eq_true.mp ok p h) (j/p.d)
  rw [←eq] at a
  exact a paid

end CollatzConjecture.B09TritPath
