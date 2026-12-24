import Collatz.Ledger.PowerPairedSplit

/-!
# Calls at which neither argument is below the first omission

The proof tree uses just the earlier interval, ordinary moves, forks
and paired calls in [m,144m]. No trit licence or extra seed is used.
-/
namespace CollatzConjecture.PowerPairedHigh
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerTritWalk (mul)
open PowerPairedMix (Tree)
set_option maxHeartbeats 4700000
set_option maxRecDepth 65000

def Band (P : ℕ → Prop) (m v : ℕ) :=
  ∀ r, r%2=1 → m ≤ r → r<v → P r → P (3*r) → P (6*r+1)

def check (A B : ℕ) : Tree → ℕ → ℕ → Bool
  | .L,a,b => decide (a ≤ A ∧ 0<b ∧ b<B)
  | .E p,a,b => check A B p (2*a) (2*b)
  | .H p,a,b => decide (a%2=0 ∧ b%2=0) && check A B p (a/2) (b/2)
  | .O p,a,b => decide (a%2=0 ∧ b%2=1) && check A B p (3*a/2) ((3*b+1)/2)
  | .I p,a,b => decide (a%3=0 ∧ b%3=2) && check A B p (2*a/3) ((2*b-1)/3)
  | .D _,_,_ => false
  | .F p q,a,b =>
    decide (a%2=0 ∧ b%2=1) &&
      (check A B p (a/2) (b/2) && check A B q (2*a) (2*b+1))
  | .J p q,a,b =>
    decide (a%12=0 ∧ b%12=7 ∧ A ≤ a/6 ∧ B ≤ b/6 ∧ a/6 ≤ 144*A ∧ b/6 ≤ 144*B) &&
      (check A B p (a/6) (b/6) && check A B q (3*(a/6)) (3*(b/6)))

variable {P : ℕ → Prop} {A B a b j : ℕ}

theorem sound (p : Tree) (i : Inv P) (f : First P (val A B j))
    (l : Band P (val A B j) (144*val A B j+1)) (h : check A B p a b=true) :
    P (val a b j) := by
  induction p generalizing a b with
  | L =>
    simp only [check,decide_eq_true_eq] at h
    exact f.earlier _ (by unfold val;omega)
      (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j h.1) h.2.2)
  | E p ih =>
    rw [check] at h
    have q:=ih h
    rw [show val (2*a) (2*b) j=2*val a b j by unfold val;ring] at q
    exact (halves i _).mp q
  | H p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have e:=same a b (a/2) (b/2) 1 2 0 j (by omega) (by omega)
    simp only [one_mul,add_zero] at e
    rw [e]
    exact (halves i _).mpr (ih h.2)
  | O p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have e:=same a b (3*a/2) ((3*b+1)/2) 3 2 1 j (by omega) (by omega)
    exact (turn i (odd h.1.1 h.1.2 j) e).mpr (ih h.2)
  | I p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have e:=same (2*a/3) ((2*b-1)/3) a b 3 2 1 j (by omega) (by omega)
    exact (turn i (odd (by omega) (by omega) j) e).mp (ih h.2)
  | D _ _ => simp [check] at h
  | F p q left right =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨s,t⟩,hp,hq⟩:=h
    rcases PowerSixTriple.triple i (odd s t j) with f|f
    · have e:=same (a/2) (b/2) a b 2 1 1 j (by omega) (by omega)
      rw [one_mul] at e
      apply f.mpr
      rw [show val a b j/2=val (a/2) (b/2) j by omega]
      exact left hp
    apply f.mpr
    rw [show 2*val a b j+1=val (2*a) (2*b+1) j by unfold val;ring]
    exact right hq
  | J p q left right =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨u,v,c,d,s,t⟩,hp,hq⟩:=h
    have e:=same (a/6) (b/6) a b 6 1 1 j (by omega) (by omega)
    rw [one_mul] at e
    rw [← e]
    have a₀ : val A B j ≤ val (a/6) (b/6) j :=
      Nat.add_le_add (Nat.mul_le_mul_right j c) d
    have b₀ : val (a/6) (b/6) j ≤ 144*val A B j := PowerPairedMix.rate (e:=0) s t j
    apply l _ (odd (by omega) (by omega) j) a₀ (Nat.lt_succ_of_le b₀) (left hp)
    rw [←mul]
    exact right hq

def Solves (A B : ℕ) :=
  ∀ j (P : ℕ → Prop), PowerPairTransfer.Inv P → First P (val A B j) →
    Band P (val A B j) (144*val A B j+1) → False

theorem leaf (p : Tree) (h : check A B p A B=true) : Solves A B :=
  fun _ _ i f l => f.missing (sound p i f l h)

theorem split3 (x : Solves (3*A) B) (y : Solves (3*A) (A+B))
    (z : Solves (3*A) (2*A+B)) : Solves A B := by
  intro j
  obtain ⟨k,h⟩:∃ k, j=3*k ∨ j=3*k+1 ∨ j=3*k+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*k)=val (3*A) B k by unfold val;ring]
    exact x k
  · rw [show val A B (3*k+1)=val (3*A) (A+B) k by unfold val;ring]
    exact y k
  rw [show val A B (3*k+2)=val (3*A) (2*A+B) k by unfold val;ring]
  exact z k

#print axioms sound
#print axioms leaf
#print axioms split3
end CollatzConjecture.PowerPairedHigh
