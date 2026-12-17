import Collatz.Community.Ledger.HeightOneLiteralRefinements

namespace CollatzConjecture.HeightOneUnequalClocks
open Function HeightOneRelativeWords

private def parity (a : ℕ) : ℕ := if a%2=0 then 0 else 1

private theorem advance (a x : ℕ) :
    shortcutStep (a+2*x)=shortcutStep a+3^(parity a)*x := by
  by_cases even : Even a
  · have e:=Nat.even_iff.mp even
    have e' : Even (a+2*x) := Nat.even_iff.mpr (by omega)
    simp only [shortcutStep,ite_eq_left even,ite_eq_left e',parity,ite_eq_left e,pow_zero,one_mul]
    omega
  · have e : a%2≠0 := fun h => even (Nat.even_iff.mpr h)
    have e' : ¬Even (a+2*x) := fun h => e (by have := Nat.even_iff.mp h; omega)
    simp only [shortcutStep,ite_eq_right even,ite_eq_right e',parity,ite_eq_right e,pow_one]
    omega

private theorem strip (d u m a : ℕ) : ∃ A U : ℕ, ∀ i : ℕ,
    shortcutStep^[d] (a+2^d*3^u*m*i)=A+3^U*m*i := by
  induction d generalizing a u with
  | zero => exact ⟨a,u,by intro i;simp⟩
  | succ d ih =>
    obtain ⟨A,U,ih⟩:=ih (u+parity a) (shortcutStep a)
    refine ⟨A,U,?_⟩;intro i
    rw [Function.iterate_succ_apply]
    rw [show 2^(d+1)*3^u*m*i=2*(2^d*3^u*m*i) by rw [pow_succ];ring,advance]
    convert ih i using 2
    rw [pow_add];ring

/-- Arbitrary independent powers of two and three with a common odd factor.
The two original physical rails may take different numbers of steps. -/
theorem natural (l r u v m a b : ℕ) (odd : m%2=1) :
    ∃ j e h k : ℕ, ∀ i : ℕ,
      shortcutStep^[h] (a+2^l*3^u*m*(j+2^e*i))=
      shortcutStep^[k] (b+2^r*3^v*m*(j+2^e*i)) := by
  obtain ⟨A,U,left⟩ := strip l u m a
  obtain ⟨B,V,right⟩ := strip r v m b
  obtain ⟨j,e,h,meet⟩ := HeightOneRelativeWords.natural 0 U V m A B odd
  refine ⟨j,e,h+l,h+r,?_⟩;intro i
  simp only [Function.iterate_add_apply,left,right]
  simpa only [pow_zero,one_mul] using meet i

/-- After any specified mixed prefix the original affine rail and the
positive, unit-stride input i+1 have an actual two-clock ordinary meeting. -/
theorem carrier (d g t l u a : ℕ) :
    ∃ j e h k : ℕ, ∀ x : ℕ, let i:=t+2^d*3^g*(j+2^e*x)
      shortcutStep^[h] (a+2^l*3^u*i)=shortcutStep^[k] (i+1) := by
  obtain ⟨j,e,h,k,meet⟩ := natural (l+d) d (u+g) g 1
    (a+2^l*3^u*t) (t+1) (by decide)
  refine ⟨j,e,h,k,?_⟩;intro x;dsimp only
  convert meet x using 1 <;> congr 1 <;> try simp only [pow_add]
  all_goals ring

#print axioms natural
#print axioms carrier
end CollatzConjecture.HeightOneUnequalClocks
