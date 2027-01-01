import Collatz.Ledger.PowerOddInterval

/-!
# Moves on the finite positive progression

Both the input and the output must be within the local recovery
budget. In particular the fast move does not require its input to
be a ternary unit. Only the output uses recovery.
-/
namespace CollatzConjecture.PowerResidueMove
open PowerPairTransfer (Inv)
open PowerOddPrefix (Before F fee)
open PowerOddInterval (recover)
open PowerSixShort (turn)
set_option maxHeartbeats 4500000
set_option maxRecDepth 40000

inductive Move
 | half | third | ordinary | reverse | lower | raise | twice | triple

structure Form where
  a : ℕ
  add : ℕ
  sub : ℕ
  k : ℕ

def read : ℕ → Move
 | 0 => .half
 | 1 => .third
 | 2 => .ordinary
 | 3 => .reverse
 | 4 => .lower
 | 5 => .raise
 | 6 => .twice
 | _ => .triple

def form (q : ℕ) : Move → Form
 | .half => ⟨1,0,0,2⟩
 | .third => ⟨1,0,0,3⟩
 | .ordinary => ⟨3,1,0,2⟩
 | .reverse => ⟨2,0,1,3⟩
 | .lower => ⟨1,0,1,q⟩
 | .raise => ⟨q,1,0,1⟩
 | .twice => ⟨2,0,0,1⟩
 | .triple => ⟨3,0,0,1⟩

def guard (x : ℕ) : Move → Bool
 | .ordinary => decide (x%2=1 ∧ x%3≠0)
 | .reverse => decide (x%9=2 ∨ x%9=8)
 | _ => true

def Eqn (f : Form) (x y : ℕ) := f.k*y+f.sub=f.a*x+f.add

instance (f : Form) (x y : ℕ) : Decidable (Eqn f x y) := by
  unfold Eqn
  infer_instance

variable {s x y V L : ℕ} {m : Move} {P : ℕ → Prop}

theorem lift_guard (h : 18∣L) (ok : guard (x%L) m=true) : guard x m=true := by
  have a:=Nat.mod_mod_of_dvd x (dvd_trans (show 2∣18 by decide) h)
  have b:=Nat.mod_mod_of_dvd x (dvd_trans (show 3∣18 by decide) h)
  have c:=Nat.mod_mod_of_dvd x (dvd_trans (show 9∣18 by decide) h)
  cases m <;> simp only [guard,a,b,c] at ok ⊢ <;> exact ok

theorem paid (b : fee s*x < V) : x < V :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by unfold fee PowerOddPrefix.B;positivity)) b

theorem fast (i : Inv P) (a : 1 ≤ s) (l : Before P s V)
    (e : y=1+3^s*x) (b : fee s*y < V) : F P s x ↔ F P s y := by
  have u : y%3≠0 := by
    obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
    rw [pow_succ',mul_assoc] at e
    omega
  exact (show F P s x ↔ P y by rw [e];rfl).trans (recover i a l u b).symm

theorem ordinary (i : Inv P) (a : 1 ≤ s) (l : Before P s V)
    (o : x%2=1) (u : x%3≠0) (e : 3*x+1=2*y)
    (b : fee s*x < V) (d : fee s*y < V) : F P s x ↔ F P s y :=
  (recover i a l u b).trans ((turn i o e).trans (recover i a l (by omega) d).symm)

theorem preserves (i : Inv P) (a : 1 ≤ s) (l : Before P s V)
    (h : guard x m=true) (e : Eqn (form (3^s) m) x y)
    (b : fee s*x < V) (d : fee s*y < V) : F P s x ↔ F P s y := by
  have t:=paid b
  have r:=paid d
  cases m <;> simp only [guard,decide_eq_true_eq,Eqn,form,add_zero,one_mul] at h e
  · rw [←e]
    exact (l y r).symm
  · rw [←e]
    exact PowerOddPrefix.three i l (by omega)
  · exact ordinary i a l h.1 h.2 e.symm b d
  · exact (ordinary i a l (x:=y) (y:=x) (by omega) (by omega) e d b).symm
  · exact (fast i a l (by omega) b).symm
  · exact fast i a l (by omega) d
  · rw [e]
    exact l x t
  · rw [e]
    exact (PowerOddPrefix.three i l (by omega)).symm

#print axioms lift_guard
#print axioms paid
#print axioms fast
#print axioms ordinary
#print axioms preserves
end CollatzConjecture.PowerResidueMove
