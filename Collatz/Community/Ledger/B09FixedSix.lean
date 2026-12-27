import Collatz.Community.Ledger.B09FixedChain
import Collatz.Community.Ledger.B09OddPrice

/-! An exact list of at most six comparisons at any one B09 caller.
The list is independent of P. Two failures can cancel. -/
namespace CollatzConjecture.B09FixedSix
open AdjacentSmoothTransport B09BottomDescent B09FixedHop B09FixedChain
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

def oddArms (s : ℕ) : ℕ × ℕ :=
  if s%2=1 then (s,3*s)
  else if s%4=2 then (s/2,3*(s/2))
  else if s%8=4 then (s/4,9*(s/4))
  else (s/8,27*(s/8)+1)

def arms (W : ℕ) : ℕ × ℕ :=
  if W%2=0 then
    if flag W then (1,1) else (W/2-1,W/2)
  else if W%8=1 then oddArms (W/8) else (1,1)

def w (j : ℕ) := 48341+59049*j

def tests (j : ℕ) :=
  chain (b9 j) (arms (w j)).1 ++ chain (b9 j) (arms (w j)).2

theorem sizes {W : ℕ} (big : 100≤W) :
    0<(arms W).1 ∧ 2*(arms W).1≤W ∧ 0<(arms W).2 ∧ 2*(arms W).2≤W := by
  unfold arms oddArms
  split_ifs <;> dsimp only <;> omega

theorem three {j n : ℕ} (small : 2*n≤w j) : (chain (b9 j) n).length≤3 := by
  apply B09FixedChain.length
  unfold w at small
  unfold b9;norm_num;omega

theorem six (j : ℕ) : (tests j).length≤6 := by
  have h := sizes (W:=w j) (by unfold w;omega)
  unfold tests
  rw [List.length_append]
  exact Nat.add_le_add (three h.2.1) (three h.2.2.2)

theorem range {j v : ℕ} (mem : v ∈ tests j) : v%8=5 ∧ 13*v<b9 j := by
  obtain ⟨_,a,_,b⟩ := sizes (W:=w j) (by unfold w;omega)
  have aux : ∀ n, 2*n≤w j → v ∈ chain (b9 j) n → v%8=5 ∧ 13*v<b9 j := by
    intro n h m
    have e := B09FixedChain.range m
    clear * - e h
    unfold w at h;unfold b9;omega
  exact (List.mem_append.mp mem).elim (aux _ a) (aux _ b)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem posTurn (a : ℕ) : P (4*a+1) ↔ P (3*a+1) :=
  (odd_label inv (y:=2*(3*a+1)) (by omega) (by omega)).trans (double_label inv _)

private theorem peel {a : ℕ} (o : a%2=1) : P (3*a+1) ↔ P a := by
  rw [show 3*a+1=2*((3*a+1)/2) by omega,double_label inv]
  exact (odd_label inv o (by omega)).symm

/-- Includes the second arm at W=33 mod 64. -/
theorem odd (s : ℕ) (swap : P (8*s+1) ↔ P (3*(8*s+1)-1)) :
    (P (8*s) ↔ P (oddArms s).1) ∧ (P (8*s+1) ↔ P (oddArms s).2) := by
  rw [show 8*s=2*(2*(2*s)) by omega,double_label inv,double_label inv,double_label inv]
  rw [show 2*(2*(2*s))+1=8*s+1 by omega]
  have a : P (8*s+1) ↔ P (3*(3*s)+1) := by
    rw [swap,show 3*(8*s+1)-1=2*(4*(3*s)+1) by omega,double_label inv,posTurn inv]
  unfold oddArms
  split_ifs with h g k <;> dsimp only
  · exact ⟨Iff.rfl,a.trans (peel inv (by omega))⟩
  · refine ⟨by simpa only [shortcutStep_of_mod_two_eq_zero (by omega : s%2=0)] using inv s,?_⟩
    rw [show 8*s+1=4*(2*s)+1 by omega,posTurn inv,
      show 3*(2*s)+1=4*(3*(s/2))+1 by omega,posTurn inv,peel inv (by omega : (3*(s/2))%2=1)]
  · refine ⟨?_,?_⟩
    · have e := shortcutLabel_two_pow_mul inv 2 (s/4)
      rwa [show 2^2*(s/4)=s by omega] at e
    rw [a,show 3*(3*s)+1=4*(9*(s/4))+1 by omega,posTurn inv,peel inv (by omega : (9*(s/4))%2=1)]
  · refine ⟨?_,?_⟩
    · have e := shortcutLabel_two_pow_mul inv 3 (s/8)
      rwa [show 2^3*(s/8)=s by omega] at e
    rw [show 8*s+1=4*(2*s)+1 by omega,posTurn inv,
      show 3*(2*s)+1=4*(3*(s/2))+1 by omega,posTurn inv,
      show 3*(3*(s/2))+1=4*(9*(s/8))+1 by omega,posTurn inv,
      show 3*(9*(s/8))+1=27*(s/8)+1 by omega]

theorem reduce {W : ℕ} (big : 100≤W) (swap : P W ↔ P (3*W-1)) :
    (P (W-1) ↔ P W) ↔ (P (arms W).1 ↔ P (arms W).2) := by
  unfold arms
  split_ifs with ev f g <;> try dsimp only
  · have e := (B09FixedHop.fork inv (show (W-1)%2=1 by omega)).1 (by
      rw [Nat.sub_add_cancel (by omega : 1≤W)];exact f)
    have l : P (2*(W-1)+1) ↔ P (3*W-1) := odd_label inv (by omega) (by omega)
    exact iff_of_true (e.trans (l.trans swap.symm)) Iff.rfl
  · have e := (B09FixedHop.fork inv (show (W-1)%2=1 by omega)).2 (by
      rw [Nat.sub_add_cancel (by omega : 1≤W)];simpa using f)
    have l : P W ↔ P (W/2) := by simpa only [shortcutStep_of_mod_two_eq_zero ev] using inv W
    rw [e,l,show (W-1)/2=W/2-1 by omega]
  · have eq : 8*(W/8)+1=W := by omega
    have a := odd inv (W/8) (by rw [eq];exact swap)
    rw [eq,show 8*(W/8)=W-1 by omega] at a
    rw [a.1,a.2]
  · exact iff_of_true (B09OddPrice.immediate inv swap (by omega)) Iff.rfl

theorem exact_parity {j : ℕ} (paid : Paid P (b9 j)) :
    Q P (b9 j) ↔ Balance P (tests j) := by
  have big : 100≤w j := by unfold w;omega
  have s := sizes big
  have swap := B09OddPrice.transfer inv paid (W:=w j) (by unfold w;omega) (by unfold w b9;omega)
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=w j-1 by unfold w;omega,
      show 2+(48339+59049*j)=w j by unfold w;omega,reduce inv big swap]
  exact (B09FixedChain.pair inv paid s.1 s.2.2.1).symm

theorem b09 {j : ℕ} (paid : Paid P (b9 j))
    (rest : ∀ v ∈ tests j, Triple P v) : Q P (b9 j) :=
  (exact_parity inv paid).mpr (B09FixedChain.all P _ rest)

#print axioms sizes
#print axioms three
#print axioms six
#print axioms range
#print axioms odd
#print axioms reduce
#print axioms exact_parity
#print axioms b09
end CollatzConjecture.B09FixedSix
