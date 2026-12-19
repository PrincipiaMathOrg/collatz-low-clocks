import Collatz.Community.Ledger.HeightOneRelativeTransitions
import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.HeightOneRelativeWords

/-- Uniform synchronous equality on a further binary subprogression of the
parameter. The two affine slopes may have a rational power-of-three ratio. -/
def Pair (a b p q : ℤ) : Prop := ∃ r e h : ℕ, ∀ j : ℕ,
    run h (a+p*((r:ℤ)+2^e*j)) = run h (b+q*((r:ℤ)+2^e*j))

private theorem ordered (u v : ℕ) (m a b : ℤ) (odd : m%2=1) :
    Pair a b (3^u*m) (3^(u+v)*m) := by
  have h3 : (3^u:ℤ)%2=1 := by
    induction u with
    | zero => decide
    | succ u ih => rw [pow_succ,Int.mul_emod]; simp [ih]
  obtain ⟨r,e,h,hit⟩:=complete v (b-3^v*a) a (3^u*m) (by rw [Int.mul_emod,h3,odd]; decide)
  refine ⟨r,e,h,?_⟩
  intro j
  have hj:=hit j
  dsimp only at hj
  convert hj using 1 <;> congr 1 <;> rw [pow_add] <;> ring

private theorem swap {a b p q : ℤ} (h : Pair a b p q) : Pair b a q p := by
  obtain ⟨r,e,h,eqn⟩:=h
  exact ⟨r,e,h,fun j => (eqn j).symm⟩

private def bit (a : ℤ) : ℕ := if a%2=0 then 0 else 1

private theorem step_add (a z : ℤ) : step (a+2*z)=step a+3^(bit a)*z := by
  have em : (a+2*z)%2=a%2 := by omega
  by_cases he : a%2=0
  · simp [step,bit,em,he]; omega
  · simp [step,bit,em,he]; omega

/-- A common initial dyadic factor is consumed by following both authentic
shortcut arms. Afterwards one odd affine factor parametrizes both slopes. -/
theorem affine (n u v : ℕ) (m a b : ℤ) (odd : m%2=1) :
    Pair a b (2^n*3^u*m) (2^n*3^v*m) := by
  induction n generalizing u v a b with
  | zero =>
    simp only [pow_zero,one_mul]
    rcases le_total u v with up|down
    · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le up
      exact ordered u k m a b odd
    · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le down
      exact swap (ordered v k m b a odd)
  | succ n ih =>
    obtain ⟨r,e,h,eqn⟩:=ih (u+bit a) (v+bit b) (step a) (step b)
    refine ⟨r,e,h+1,?_⟩
    intro j
    simpa only [run] using (show
      run h (step (a+2^(n+1)*3^u*m*((r:ℤ)+2^e*j))) =
      run h (step (b+2^(n+1)*3^v*m*((r:ℤ)+2^e*j))) from by
        convert eqn j using 1 <;> congr 1
        all_goals
          rw [pow_succ]
          first
          | rw [show 2^n*2*3^u*m*((r:ℤ)+2^e*j)=2*(2^n*3^u*m*((r:ℤ)+2^e*j)) by ring,step_add,pow_add]
          | rw [show 2^n*2*3^v*m*((r:ℤ)+2^e*j)=2*(2^n*3^v*m*((r:ℤ)+2^e*j)) by ring,step_add,pow_add]
          ring)

theorem step_nat (x : ℕ) : step (x:ℤ)=(shortcutStep x:ℤ) := by
  by_cases ev : Even x
  · have h : x%2=0 := Nat.even_iff.mp ev
    unfold step shortcutStep
    rw [if_pos (by omega),if_pos ev]; omega
  · have h : x%2≠0 := fun z => ev (Nat.even_iff.mpr z)
    unfold step shortcutStep
    rw [if_neg (by omega),if_neg ev]; omega

theorem run_nat (t x : ℕ) : run t (x:ℤ)=(shortcutStep^[t] x:ℤ) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [run,step_nat,ih,Function.iterate_succ_apply]

theorem natural (n u v m a b : ℕ) (odd : m%2=1) :
    ∃ r e h : ℕ, ∀ j : ℕ,
      shortcutStep^[h] (a+2^n*3^u*m*(r+2^e*j))=
      shortcutStep^[h] (b+2^n*3^v*m*(r+2^e*j)) := by
  obtain ⟨r,e,h,hit⟩:=affine n u v m a b (by omega)
  refine ⟨r,e,h,?_⟩
  intro j
  have eqn:=hit j
  exact_mod_cast (show ((shortcutStep^[h] (a+2^n*3^u*m*(r+2^e*j)):ℕ):ℤ)=
      ((shortcutStep^[h] (b+2^n*3^v*m*(r+2^e*j)):ℕ):ℤ) from by
    rw [←run_nat,←run_nat]; push_cast; exact eqn)

#print axioms natural
end CollatzConjecture.HeightOneRelativeWords
