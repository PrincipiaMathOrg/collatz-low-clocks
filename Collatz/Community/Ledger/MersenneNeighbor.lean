import Collatz.Community.Ledger.MersennePairTest
import Collatz.Community.Ledger.MersenneResidues

/-!
# Consecutive-state transfers for S52a
The two recurrences Adj and Side close additional families. The repunit
transition also transfers all certified valuation exclusions to the first
failed Mersenne exponent.
-/
namespace CollatzConjecture.MersennePairTest
open Function
local notation "T" => shortcutStep
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def Meet (x y : ℕ) : Prop := ∃ n : ℕ, T^[n] x = T^[n] y
def Adj (z : ℕ) : Prop := Meet z (z+1)
def Side (q : ℕ) : Prop := Meet q (9*q-1)
def Pair (x : ℕ) : Prop := Meet x (9*x+1)

theorem Meet.swap {x y : ℕ} (m : Meet x y) : Meet y x := by
  obtain ⟨n,h⟩ := m
  exact ⟨n,h.symm⟩

theorem Meet.pull {n x y u v : ℕ} (a : T^[n] x = u) (b : T^[n] y = v)
    (m : Meet u v) : Meet x y := by
  obtain ⟨j,h⟩ := m
  exact ⟨j+n,by rw [iterate_add_apply,a,iterate_add_apply,b,h]⟩

theorem Meet.labels {x y : ℕ} (m : Meet x y) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (T n)) : P x ↔ P y := by
  obtain ⟨j,h⟩ := m
  rw [MersennePairTest.labels inv j x,MersennePairTest.labels inv j y,h]

theorem Pair.left {u : ℕ} (a : Adj (9*u+7)) : Pair (4*u+3) := by
  apply Meet.pull (n:=2) _ _ (Meet.swap a)
  all_goals
    change T (T _) = _
    unfold shortcutStep
    simp only [Nat.even_iff]
    split_ifs <;> omega

theorem Pair.right {u : ℕ} (a : Side (3*u+1)) : Pair (4*u+1) := by
  apply Meet.pull (n:=2) _ _ a
  all_goals
    change T (T _) = _
    unfold shortcutStep
    simp only [Nat.even_iff]
    split_ifs <;> omega

theorem Adj.next {q : ℕ} (a : Adj (3*q+1)) : Adj (4*q+1) := by
  apply Meet.pull (n:=2) _ _ a
  all_goals
    change T (T _) = _
    unfold shortcutStep
    simp only [Nat.even_iff]
    split_ifs <;> omega

theorem Adj.side {q : ℕ} (p : 0<q) (a : Side q) : Adj (4*q-1) := by
  apply Meet.pull (n:=2) _ _ (Meet.swap a)
  all_goals
    change T (T _) = _
    unfold shortcutStep
    simp only [Nat.even_iff]
    split_ifs <;> omega

theorem Side.next {q : ℕ} (a : Side (3*q+2)) : Side (8*q+5) := by
  apply Meet.pull (n:=3) _ _ a
  all_goals
    change T (T (T _)) = _
    unfold shortcutStep
    simp only [Nat.even_iff]
    split_ifs <;> omega

theorem Side.adj {q : ℕ} (a : Adj (9*q+1)) : Side (8*q+1) := by
  apply Meet.pull (n:=3) _ _ (Meet.swap a)
  all_goals
    change T (T (T _)) = _
    unfold shortcutStep
    simp only [Nat.even_iff]
    split_ifs <;> omega

theorem Adj.loop (h m : ℕ) (a : Adj (3^h*m+1)) : Adj (4^h*m+1) := by
  induction h generalizing m with
  | zero => exact a
  | succ h ih =>
    rw [pow_succ',mul_assoc]
    apply Adj.next
    rw [mul_left_comm]
    apply ih
    rwa [pow_succ,mul_assoc] at a

theorem Adj.exit {z d v : ℕ} (e : z+2=2^(d+1)*v) (res : (3^d*v)%4=3) : Adj z := by
  have vp : 0 < v := by
    by_contra! a
    rw [show v=0 by omega,mul_zero] at e
    omega
  rw [pow_succ',mul_assoc] at e
  have lo : T z = 2^d*v-1 := by
    unfold shortcutStep
    simp only [Nat.even_iff]
    split <;> omega
  have hi : T (z+1) = 2^d*(3*v)-1 := by
    rw [show 2^d*(3*v)=3*(2^d*v) by ring]
    unfold shortcutStep
    simp only [Nat.even_iff]
    split <;> omega
  refine ⟨2+(d+1),?_⟩
  rw [iterate_add_apply T 2 (d+1) z,iterate_succ_apply T d z,lo,TriplingSparseWitness.tower _ _ vp,
      iterate_add_apply T 2 (d+1) (z+1),iterate_succ_apply T d (z+1),hi,TriplingSparseWitness.tower _ _ (by positivity),
      mul_left_comm (3^d) 3]
  exact (join_two res).symm

theorem Adj.four {z : ℕ} (h : z%8=4) : Adj z := by
  exact Adj.exit (d:=0) (v:=(z+2)/2) (by omega) (by omega)

theorem Adj.deep {u h m d v : ℕ} (e : 9*u+6=4^h*m)
    (f : 3^h*m+3=2^(d+1)*v) (res : (3^d*v)%4=3) : Pair (4*u+3) := by
  apply Pair.left
  rw [show 9*u+7=4^h*m+1 from by omega]
  apply Adj.loop
  exact Adj.exit (d:=d) (v:=v) (by omega) res

theorem Pair.mod59 {x : ℕ} (p : x%128=59) : Pair x := by
  rw [show x=4*(x/4)+3 by omega]
  apply Pair.left
  rw [show 9*(x/4)+7=4*((9*(x/4)+6)/4)+1 by omega]
  exact Adj.next (Adj.four (by omega))

theorem Pair.mod33 {x : ℕ} (p : x%256=33) : Pair x := by
  rw [show x=4*(x/4)+1 by omega]
  apply Pair.right
  rw [show 3*(x/4)+1=8*((3*(x/4))/8)+1 by omega]
  exact Side.adj (Adj.four (by omega))

theorem Pair.mod499 {x : ℕ} (p : x%1024=499) : Pair x := by
  rw [show x=4*(x/4)+3 by omega]
  apply Pair.left
  rw [show 9*(x/4)+7=4*((9*(x/4)+8)/4)-1 by omega]
  apply Adj.side (by omega)
  rw [show (9*(x/4)+8)/4=8*((9*(x/4)+8)/4/8)+1 by omega]
  exact Side.adj (Adj.four (by omega))

open MersenneResidues (X X_eq X_mod_iff ExactTwos Clocks Certified)
variable {P : ℕ → Prop} {k : ℕ}

theorem repunit_label (inv : ∀ n, P n ↔ P (T n)) (j : ℕ) :
    P (2^(2*j)-1) ↔ P (X j) := by
  rw [tower inv,pow_mul,show (3:ℕ)^2=9 by decide,X_eq,Nat.add_sub_cancel,
    labels inv 3 (8*X j),halve_three]

theorem repunit_transition (inv : ∀ n, P n ↔ P (T n)) (even : k%2=0)
    (prev : P (2^k-1)) (bad : ¬P (2^(k+1)-1)) :
    P (X (k/2)) ∧ ¬P (X (k/2+1)) := by
  have no := (first_repunit inv even prev bad).2.2.1
  rw [show k=2*(k/2) by omega,repunit_label inv] at prev
  rw [show k+2=2*(k/2+1) by omega,repunit_label inv] at no
  exact ⟨prev,no⟩

theorem avoid_clocks (inv : ∀ n, P n ↔ P (T n)) (even : k%2=0) (pos : 0<k)
    (prev : ∀ j : ℕ, 0<j → j≤k → P (2^j-1)) (bad : ¬P (2^(k+1)-1))
    {h : ℕ} (val : ExactTwos (k/2+1) h) : ¬ Certified h := by
  have no := (repunit_transition inv even (prev k pos le_rfl) bad).2
  intro cert
  apply MersenneResidues.first_avoids inv _ no val cert
  intro j p lt
  exact (repunit_label inv j).mp (prev _ (by omega) (by omega))

theorem skip_classes (inv : ∀ n, P n ↔ P (T n)) (even : k%2=0)
    (prev : P (2^k-1)) (bad : ¬P (2^(k+1)-1)) :
    k%256 ≠ 198 ∧ k%512 ≠ 322 ∧ k%2048 ≠ 630 := by
  obtain ⟨yes,no⟩ := repunit_transition inv even prev bad
  have forbid : ¬Pair (X (k/2)) := fun a => no ((Meet.labels a inv).mp yes)
  refine ⟨fun h => forbid (Pair.mod59 ?_),fun h => forbid (Pair.mod33 ?_),
    fun h => forbid (Pair.mod499 ?_)⟩
  · exact ((X_mod_iff 7 (k/2) 99).mpr (by omega)).trans (by decide +kernel)
  · exact ((X_mod_iff 8 (k/2) 161).mpr (by omega)).trans (by decide +kernel)
  · exact ((X_mod_iff 10 (k/2) 315).mpr (by omega)).trans (by decide +kernel)

#print axioms Adj.deep
#print axioms Side.next
#print axioms skip_classes
#print axioms avoid_clocks
end CollatzConjecture.MersennePairTest
