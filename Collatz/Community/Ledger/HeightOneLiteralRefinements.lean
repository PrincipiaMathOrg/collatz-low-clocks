import Collatz.Community.Ledger.HeightOneRelativeAffines

namespace CollatzConjecture.HeightOneRelativeWords
open Function

/-- Every arithmetic prefix with specified binary and ternary digits has an
explicitly refinable synchronous-merger subprogression. The high binary bits
chosen inside the remaining natural parameter leave its odd stride intact. -/
theorem mixed (a b m n u v t d z : ℕ) (odd : m%2=1) :
    ∃ r e h : ℕ, ∀ j : ℕ,
      let i := t+2^d*3^z*(r+2^e*j)
      shortcutStep^[h] (a+2^n*3^u*m*i)=shortcutStep^[h] (b+2^n*3^v*m*i) := by
  have ho : (m*3^z)%2=1 := by
    have hh : (3^z:ℕ)%2=1 := by
      induction z with
      | zero => decide
      | succ z ih => rw [pow_succ,Nat.mul_mod]; simp [ih]
    rw [Nat.mul_mod,odd,hh]
  obtain ⟨r,e,h,hit⟩ := natural (n+d) u v (m*3^z)
    (a+2^n*3^u*m*t) (b+2^n*3^v*m*t) ho
  refine ⟨r,e,h,?_⟩; intro j
  dsimp only
  convert hit j using 1 <;> congr 1 <;> rw [pow_add] <;> ring

theorem adjacent (t d z : ℕ) :
    ∃ r e h : ℕ, ∀ j : ℕ, let i := t+2^d*3^z*(r+2^e*j)
      shortcutStep^[h] (39+288*i)=shortcutStep^[h] (40+288*i) := by
  exact mixed 39 40 9 5 0 0 t d z (by decide)

/-- B is the literal marked-candidate buyer. Equality needs only ordinary
invariance. The larger constant is exactly 9*B(0)-1. -/
theorem buyer (t d z : ℕ) :
    ∃ r e h : ℕ, ∀ j : ℕ, let i := t+2^d*3^z*(r+2^e*j)
      let B := 3030740778559762+10968475320188928*i
      shortcutStep^[h] B=shortcutStep^[h] (9*B-1) := by
  obtain ⟨r,e,h,hit⟩:=mixed 3030740778559762 27276667007037857 10460353203 20 0 2 t d z (by decide)
  refine ⟨r,e,h,?_⟩; intro j
  dsimp only at hit ⊢
  convert hit j using 1 <;> congr 1 <;> norm_num <;> omega

/-- S is the sole possible original marking issuer. Its unweighted synchronous
contact instantiates the Merged disjunct of the original Paid predicate. -/
theorem issuer (t d z : ℕ) :
    ∃ r e h : ℕ, ∀ j : ℕ, let i := t+2^d*3^z*(r+2^e*j)
      let S := 273737926450+990677827584*i
      shortcutStep^[h] S=shortcutStep^[h] (9*S-1) := by
  obtain ⟨r,e,h,hit⟩:=mixed 273737926450 2463641338049 59049 24 0 2 t d z (by decide)
  refine ⟨r,e,h,?_⟩; intro j
  dsimp only at hit ⊢
  convert hit j using 1 <;> congr 1 <;> norm_num <;> omega

#print axioms adjacent
#print axioms buyer
#print axioms issuer
end CollatzConjecture.HeightOneRelativeWords
