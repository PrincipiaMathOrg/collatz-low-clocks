import Collatz.Community.Ledger.SparseTowerSeeds
namespace CollatzConjecture.SparseTowerLast
open Function TriplingSparseSignedPrefix TriplingSparseInverseWords
open SparseTowerSeeds (hits)
set_option maxHeartbeats 1650000
set_option maxRecDepth 30000

theorem adjust (H i o : ℕ) (sm : o≤H+i+6) (r : ℤ) :
    ∃ z : ℤ, 3^o*z=6*(17-(17+3^(H+5)*r))*3^i := by
  let a:=H+i+6-o
  have eq : H+5+i+1=o+a := by unfold a;omega
  refine ⟨-(2*3^a*r),?_⟩
  calc
    _ = -(2*(3:ℤ)^(o+a)*r) := by rw [pow_add];ring
    _ = _ := by rw [←eq,pow_succ,pow_add];ring

theorem restrict {Y : ℤ} {s : ℕ} {w : List Bool}
    (repr : ((step^[s] Y : ℤ):ℚ)=102*(3:ℚ)^(evens w)+inverse w (-1))
    (pos : 0<Y) (cap : Y≤89) : evens w=0 ∧ hits Y.toNat s := by
  have ci : step^[s] Y=(shortcutStep^[s] Y.toNat:ℤ) := by
    convert cast_iter s Y.toNat using 2;omega
  rw [ci] at repr
  obtain ⟨lo,hi⟩:=signed_bounds w
  apply SparseTowerSeeds.only (by omega)
  · exact_mod_cast (show 102*(3:ℚ)^(evens w)≤((shortcutStep^[s] Y.toNat:ℕ):ℚ)+2^(evens w) by
      push_cast at repr;linarith)
  · exact_mod_cast (show ((shortcutStep^[s] Y.toNat:ℕ):ℚ)+1≤102*(3:ℚ)^(evens w) by
      push_cast at repr;linarith)

theorem select {t y z : ℤ} {s : ℕ} (a : hits (y+2^s*z).toNat s)
    (pos : 0<y+2^s*z) (rem : y%16=9) (hit : step^[s] y=6*t-1) :
    3*y=16*t-5 ∧ s=3 := by
  rcases a with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨h,rfl⟩
  · omega
  · omega
  · change step y=6*t-1 at hit
    unfold step at hit;split at hit <;> omega
  · omega
  · omega
  have orig : y=89+2^3*(-z) := by omega
  rw [orig,shift] at hit
  change 101+9*(-z)=6*t-1 at hit
  omega

/-- Unlike the 81-congruence proof, keep all 89 possible positive seeds and use
    the actual binary condition at an upper 214 gate to exclude the other five. -/
theorem only_self {H i g : ℕ} {B t y r : ℤ}
    (ht : 1024≤t) (pos : 0<y) (tr : t=17+3^(H+5)*r)
    (parent : 27*B=16*t-2) (sm : oddCount g y≤H+i+6)
    (allowed : y≤B ∨ (y≤9*B-1 ∧ y%16=9))
    (meet : 2^i*(step^[g] y+1)=6*t*3^i) : y=9*B-1 ∧ g=i+3 := by
  have late:=SparseRelativeOdds.delay (t:=t) pos (by omega) meet
  let s := g-i
  have gs : g=s+i := by dsimp [s]; omega
  let x := step^[s] y
  have xi : step^[i] x=step^[g] y := by
    change step^[i] (step^[s] y)=_; rw [←iterate_add_apply]; congr 1; omega
  have mx : 2^i*(step^[i] x+1)=6*t*3^i := by rwa [xi]
  obtain ⟨z,cz⟩:=adjust H i (oddCount g y) sm r
  rw [←tr] at cz
  let Y := y+2^s*z
  have rep := seed_representation i s y z t x rfl mx (by rwa [gs,word_add_odds] at cz)
  have seed := suffix_seed _ _ rep
  have yp : 0<Y := positive_of_iter_positive seed.1
  have bound := seed_upper i s y z t (by omega) (by rwa [←gs]) (by rwa [←gs])
  change t*(Y+1)≤17*(y+1) at bound
  have cap : Y≤89 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show 91 ≤ Y+1 by omega) (by omega : 0 ≤ t)
    omega
  obtain ⟨e,ok⟩:=restrict rep yp cap
  have bot : 9<Y := by
    change hits Y.toNat s at ok
    unfold hits at ok;omega
  have no : B<y := by
    have := mul_le_mul_of_nonneg_left (show 11 ≤ Y+1 by omega) (by omega : 0 ≤ t)
    omega
  have a:=select ok yp (allowed.resolve_left no.not_ge).2 (odd_suffix_cancel i x t e mx)
  omega

#print axioms select
#print axioms only_self
end CollatzConjecture.SparseTowerLast
