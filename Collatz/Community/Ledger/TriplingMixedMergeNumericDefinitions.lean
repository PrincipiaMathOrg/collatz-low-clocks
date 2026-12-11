import Mathlib

namespace CollatzConjecture.TriplingMixedMergeAffine
namespace OrbitScreen

/-- A time cap reports possible. Only a contradiction on the deterministic
reverse signed walk can report impossible. -/
def signedPossible : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, h, v =>
    if v=1 then h==0
    else if v%2=0 then h != 0 && signedPossible fuel (h-1) (v/2)
    else signedPossible fuel h ((3*v-1)/2)

def clear (y : ℕ) : Bool :=
  if y<9592 then true else
  let h := (y/9592).log2
  let c := 9593*2^h
  if c≤y then true else !signedPossible (5*h+1) h (c-y)

def orbitNext (m : ℕ) : ℕ := if m%2=0 then m/2 else (3*m+1)/2

def orbitSafe : ℕ → ℕ → Bool
  | 0, m => m≤2
  | fuel+1, m => if m≤2 then true else clear m && orbitSafe fuel (orbitNext m)

def raySafe (i : ℕ) : Bool := orbitSafe 498 (20479+497664*i)

def block (first width : ℕ) : Bool := (List.range width).all fun i => raySafe (first+i)

/-- Every successful checked block certifies each of its translated indices. -/
theorem block_iff (first width : ℕ) : block first width = true ↔
    ∀ j < width, raySafe (first+j) = true := by
  simp only [block,List.all_eq_true,List.mem_range]

theorem clear_of_checked_ray {i : ℕ} (p : raySafe i=true) : clear (20479+497664*i)=true := by
  have large : ¬20479+497664*i≤2 := by omega
  change orbitSafe (497+1) (20479+497664*i)=true at p
  rw [orbitSafe,if_neg large,Bool.and_eq_true_iff] at p
  exact p.1

#print axioms block_iff
#print axioms clear_of_checked_ray
end OrbitScreen
end CollatzConjecture.TriplingMixedMergeAffine
