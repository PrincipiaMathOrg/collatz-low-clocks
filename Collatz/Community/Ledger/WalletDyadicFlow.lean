import Mathlib
namespace CollatzConjecture.WalletDyadicFlow

/-- The positive-grade process is killed on its first visit to grade zero. -/
structure State where
  grade : ℕ
  offset : ℤ

def child (s : State) (leftOdd : Bool) : State :=
  match s.grade with
  | 0 => s
  | k+1 =>
    if s.offset % 2 = 0 then
      if leftOdd then ⟨k+1,(3*s.offset+1-3^(k+1))/2⟩ else ⟨k+1,s.offset/2⟩
    else if leftOdd then ⟨k,(s.offset-3^k)/2⟩ else ⟨k+2,(3*s.offset+1)/2⟩

theorem harmonic (s : State) : (child s false).grade+(child s true).grade=2*s.grade := by
  rcases s with ⟨_|k,c⟩
  · rfl
  · simp only [child]; split <;> simp <;> omega

theorem grows (s : State) (b : Bool) : (child s b).grade ≤ s.grade+1 := by
  rcases s with ⟨_|k,c⟩
  · simp [child]
  · cases b <;> simp only [child] <;> split <;> simp <;> omega

inductive Cut where
  | leaf
  | split (left right : Cut)

/-- Sum of the dyadic cylinder weights of surviving leaves, where a leaf
at depth d contributes (initial grade + d)/2^d in root coordinates. -/
def coverCost (initial depth : ℕ) : Cut → State → ℚ
  | .leaf, s => if s.grade=0 then 0 else (initial+depth : ℕ)
  | .split l r, s => (coverCost initial (depth+1) l (child s false) +
    coverCost initial (depth+1) r (child s true))/2

theorem lower (initial depth : ℕ) (t : Cut) (s : State) (cap : s.grade ≤ initial+depth) :
    (s.grade : ℚ) ≤ coverCost initial depth t s := by
  induction t generalizing depth s with
  | leaf =>
    simp only [coverCost]; split
    next h => simp [h]
    next => exact_mod_cast cap
  | split l r hl hr =>
    have low := hl (depth+1) (child s false) (by have := grows s false; omega)
    have high := hr (depth+1) (child s true) (by have := grows s true; omega)
    have avg : ((child s false).grade:ℚ)+(child s true).grade=2*s.grade := by exact_mod_cast harmonic s
    simp only [coverCost];linarith

theorem covering (t : Cut) (s : State) : (s.grade : ℚ) ≤ coverCost s.grade 0 t s :=
  lower _ _ _ _ (by omega)

#print axioms covering
end CollatzConjecture.WalletDyadicFlow
