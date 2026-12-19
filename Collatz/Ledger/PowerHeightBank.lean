import Collatz.Ledger.PowerHeightCenters

/-!
# The smaller calls that a center transfer really needs

A failed positive comparison with a contact has a strictly smaller
failed comparison of the form 2 + 2^26*u with u positive and 4 ∤ u.
The same statement holds at a central index with 4 ∣ u.
This preserves any chosen set of original comparisons and any
caller-specific bound on them.
-/
namespace CollatzConjecture.PowerHeightBank
open PowerHeightAnchor (M C F G seed phase1 phase2 Address Contact)
open PowerOneHeight (After)
open PowerPairTransfer (Inv)
open Row314PositiveFloor (line)
set_option maxHeartbeats 98000000
set_option maxRecDepth 68000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {N x w a u n m : ℕ} {S : ℕ → Prop}

def Core (n : ℕ) := ∃ t, 0 < t ∧ t%4 ≠ 0 ∧ n = 2+M*t
def Bank (P : ℕ → Prop) (n : ℕ) := ∀ j, Core j → j < n → After P j
def Short (n : ℕ) := ∃ t, 0 < t ∧ n = 2+M*(4*t)
def Skip (n : ℕ) := Contact n ∨ Short n

theorem four (inv : Inv P) (v : ℕ) : F P (4*v) ↔ F P (3*v) := by
  have h:=phase1 inv (2*v)
  rw [show 2*(2*v)=4*v by omega,Nat.mul_left_comm 3] at h
  exact h.trans (phase2 inv (3*v))

theorem shrink (inv : Inv P) (v : ℕ) :
    After P (2+M*(4*v)) ↔ After P (2+M*(3*v)) := by
  rw [seed inv,seed inv,show 2*(4*v)=4*(2*v) by omega,show 2*(3*v)=3*(2*v) by omega]
  exact iff_congr (four inv v) (four inv (2*v))

theorem all_seeds (inv : Inv P) (low : Bank P N) (fit : 2+M*u < N) :
    After P (2+M*u) := by
  induction u using Nat.strong_induction_on with
  | _ t ih =>
    by_cases z : t=0
    · rw [z,seed inv,Nat.mul_zero]
    by_cases div : t%4=0
    · obtain ⟨v,e⟩ : ∃ v,t=4*v := ⟨t/4,by omega⟩
      rw [e,shrink inv]
      exact ih (3*v) (by omega) (by unfold M at *;omega)
    exact low _ ⟨t,by omega,div,rfl⟩ fit

theorem twice (inv : Inv P) (low : Bank P N) (fit : 2+M*u < N) :
    F P (2*u) ↔ F P u := ((seed inv u).mp (all_seeds inv low fit)).symm

theorem second_phase (inv : Inv P) (low : Bank P N) (fit : 2+M*u<N) :
    G P (3*u) ↔ F P u := (phase1 inv u).symm.trans (twice inv low fit)

theorem first_phase (inv : Inv P) (low : Bank P N) (fit : 2+2*M*u<N) :
    F P (3*u) ↔ F P u := by
  have a:=(phase2 inv (3*u)).symm
  rw [Nat.mul_left_comm 2] at a
  have f : 2+M*(2*u)<N := by unfold M at *;omega
  exact a.trans ((second_phase inv low f).trans (twice inv low (by unfold M at *;omega)))

theorem down (inv : Inv P) (low : Bank P N) (fit : 2+M*(3^a*w)<N) :
    F P (3^a*w) ↔ F P w := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',Nat.mul_assoc] at fit ⊢
    unfold M at *
    exact (first_phase inv low (by unfold M;omega)).trans (ih (by omega))

theorem arrive (inv : Inv P) (low : Bank P N) (hit : Address N w x) : P x ↔ F P w := by
  obtain ⟨j,r,s,phase,h,fit⟩:=hit
  have v:=line inv j x
  rw [h,show (3:ℕ)^16=C*3 by decide,Nat.mul_assoc] at v
  rcases phase with rfl|rfl
  · have b : 2+2*M*(3^r*w)<N := by unfold M at *;omega
    exact v.trans ((first_phase inv low b).trans (down inv low (by unfold M at *;omega)))
  have b : 2+M*(3^r*w)<N := by unfold M at *;omega
  exact v.trans ((second_phase inv low b).trans (down inv low b))

theorem settle (inv : Inv P) (low : Bank P N) (hit : Skip N) : After P N := by
  rcases hit with ⟨v,_,l,r⟩|⟨t,p,h⟩
  · exact (arrive inv low l).trans (arrive inv low r).symm
  rw [h,shrink inv]
  exact all_seeds inv low (by unfold M at *;omega)

def Reach (S : ℕ → Prop) (n : ℕ) :=
  S n ∨ Core n ∧ ∃ j, S j ∧ Skip j ∧ n < j

theorem below (start : Reach S n) (hit : Skip n) (small : Core m) (lt : m < n) :
    Reach S m := by
  right
  refine ⟨small,?_⟩
  rcases start with s|⟨_,j,s,h,l⟩
  · exact ⟨n,s,hit,lt⟩
  exact ⟨j,s,h,lt.trans l⟩

def Remaining (S : ℕ → Prop) (P : ℕ → Prop) :=
  ∀ n, Reach S n → ¬Skip n → (∀ j, Reach S j → j < n → After P j) → After P n

theorem reduce (inv : Inv P) (ok : Remaining S P) : ∀ n, S n → After P n := by
  have all (n : ℕ) : Reach S n → After P n := by
    induction n using Nat.strong_induction_on with
    | _ i ih =>
      intro a
      by_cases b : Skip i
      · exact settle inv (fun j s lt => ih j lt (below a b s lt)) b
      exact ok i a b (fun j s lt => ih j lt s)
  exact fun n h => all _ (Or.inl h)

theorem fee (limit : ∀ j, S j → j < N) (h : Reach S n) : n < N := by
  rcases h with h|⟨_,j,s,_,lt⟩
  · exact limit _ h
  exact lt.trans (limit _ s)

theorem save (a : ∀ j, S j → j%16=2) (h : Reach S n) : n%16=2 := by
  rcases h with h|⟨⟨t,_,_,e⟩,_⟩
  · exact a _ h
  unfold M at e
  omega

#print axioms four
#print axioms shrink
#print axioms all_seeds
#print axioms twice
#print axioms down
#print axioms arrive
#print axioms settle
#print axioms below
#print axioms reduce
#print axioms fee
#print axioms save
end CollatzConjecture.PowerHeightBank
