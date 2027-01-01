import Collatz.Community.Ledger.HeightOneRelativeWords

namespace CollatzConjecture.HeightOneRelativeWords

def step (z : ℤ) : ℤ := if z%2=0 then z/2 else (3*z+1)/2
def run : ℕ → ℤ → ℤ
  | 0,x => x
  | n+1,x => run n (step x)

theorem evenStep (x : ℤ) : step (2*x)=x := by simp [step]
theorem oddStep (x : ℤ) : step (2*x+1)=3*x+2 := by
  unfold step
  rw [if_neg (by omega)]
  omega

def Can (k : ℕ) (c : ℤ) : Prop :=
  ∀ (x s : ℤ), s%2=1 → ∃ r e h : ℕ, ∀ j : ℕ,
    let y := x+s*((r:ℤ)+2^e*j)
    run h y = run h (3^k*y+c)

private theorem liftWord (k K : ℕ) (c C β : ℤ) (bit : β=0 ∨ β=1)
    (contact : ∀ z : ℤ, step (3^k*(2*z+β)+c)=3^K*step (2*z+β)+C)
    (smaller : Can K C) : Can k c := by
  intro x s hs
  have choose : ∃ a : ℕ, (x+s*a)%2=β := by
    by_cases h : x%2=β
    · exact ⟨0,by simpa using h⟩
    · refine ⟨1,?_⟩
      simp only [Nat.cast_one,mul_one]
      rw [Int.add_emod]
      rcases bit with rfl|rfl <;> omega
  obtain ⟨a,ha⟩:=choose
  let z := (x+s*a)/2
  have hz : x+s*a=2*z+β := by dsimp [z]; omega
  let q := (2*β+1)*s
  let l := (2*β+1)*z+2*β
  have hq : q%2=1 := by dsimp [q]; rw [Int.mul_emod]; rcases bit with rfl|rfl <;> norm_num [hs]
  obtain ⟨r,e,h,fin⟩ := smaller l q hq
  refine ⟨a+2*r,e+1,h+1,?_⟩
  intro j
  dsimp only
  let v : ℤ := (r:ℤ)+2^e*(j:ℤ)
  have form : x+s*(((a+2*r:ℕ):ℤ)+2^(e+1)*(j:ℤ))=2*(z+s*v)+β := by
    push_cast; dsimp [v]; rw [pow_succ]
    linear_combination hz
  rw [form]
  change run h (step (2*(z+s*v)+β))=run h (step (3^k*(2*(z+s*v)+β)+c))
  rw [contact]
  have head : step (2*(z+s*v)+β)=l+q*v := by
    rcases bit with rfl|rfl
    · simp [l,q,evenStep]
    · rw [oddStep]; dsimp [l,q]; ring
  rw [head]
  exact fin j

theorem sound {k c} (hit : Solves k c) : Can k c := by
  induction hit with
  | done =>
    intro x s hs; exact ⟨0,0,0,fun j => by simp⟩
  | @half k c h ih =>
    apply liftWord k k (2*c) c 0 (Or.inl rfl) _ ih
    intro z
    have eqn : (3:ℤ)^k*(2*z+0)+2*c=2*(3^k*z+c) := by ring
    rw [eqn,evenStep,add_zero,evenStep]
  | @drop k c h ih =>
    apply liftWord (k+1) k (2*c+3^k) c 1 (Or.inr rfl) _ ih
    intro z
    have eqn : (3:ℤ)^(k+1)*(2*z+1)+(2*c+3^k)=2*(3^k*(3*z+2)+c) := by rw [pow_succ]; ring
    rw [eqn,evenStep,oddStep]
  | @raise c t eqn h ih =>
    apply liftWord 0 1 c t 0 (Or.inl rfl) _ ih
    intro z
    have hc : c%2=1 := by omega
    have src : (3:ℤ)^0*(2*z+0)+c=2*(z+c/2)+1 := by norm_num; omega
    rw [src,oddStep]; simp [evenStep]; omega
  | @kick k t eqn h ih =>
    apply liftWord (k+1) (k+1) 0 t 1 (Or.inr rfl) _ ih
    intro z
    let m : ℤ := 3^(k+1)
    have src : m*(2*z+1)+0=2*(m*z-t)+1 := by dsimp [m]; linear_combination eqn
    change step (m*(2*z+1)+0) = m*step (2*z+1)+t
    rw [src,oddStep,oddStep]
    change 3*(m*z-t)+2=m*(3*z+2)+t
    dsimp [m]; linear_combination -2*eqn
  | @exchange c h ih =>
    intro x s hs
    obtain ⟨r,e,h,done⟩ := ih (x-c) s hs
    refine ⟨r,e,h,?_⟩
    intro j
    dsimp only
    have z := (done j).symm
    simp only [pow_zero,one_mul] at z ⊢
    convert z using 1 <;> congr 1 <;> ring

theorem complete (k : ℕ) (c : ℤ) : Can k c := sound (total k c)

#print axioms complete
end CollatzConjecture.HeightOneRelativeWords
