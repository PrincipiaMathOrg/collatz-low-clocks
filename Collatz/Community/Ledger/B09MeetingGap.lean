import Collatz.Community.Ledger.B09LiftMoment

namespace CollatzConjecture.B09MeetingGap
open Function B09HighCount B09LiftMoment
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


/-- In a subprogression the two endpoints reach precisely the same
integer at the same time. -/
def Join (x a y b : ℕ) : Prop :=
  ∃ k i : ℕ, i < 2^k ∧ ∀ t : ℕ, shortcutStep^[k] (x+a*(i+2^k*t)) =
    shortcutStep^[k] (y+b*(i+2^k*t))

theorem flip {x a y b : ℕ} (p : Join x a y b) : Join y b x a := by
  obtain ⟨k,i,r,u⟩ := p
  exact ⟨k,i,r, fun t => (u t).symm⟩

theorem pick (x a p : ℕ) (odd : a%2=1) (small : p<2) :
    ∃ i : ℕ, i<2 ∧ (x+a*i)%2=p := by
  by_cases h : x%2=p
  · exact ⟨0,by decide,by simpa using h⟩
  exact ⟨1,by decide,by rw [mul_one];omega⟩

theorem extend {x a y b i : ℕ} (bit : i<2)
    (p : Join (shortcutStep (x+a*i)) (3^((x+a*i)%2)*a)
      (shortcutStep (y+b*i)) (3^((y+b*i)%2)*b)) : Join x a y b := by
  obtain ⟨k,j,r,u⟩ := p
  refine ⟨k+1,i+2*j,by rw [pow_succ];omega,fun t => ?_⟩
  have h (n c : ℕ) : shortcutStep (n+c*(i+2*j+2^(k+1)*t)) =
      shortcutStep (n+c*i)+3^((n+c*i)%2)*c*(j+2^k*t) := by
    rw [show n+c*(i+2*j+2^(k+1)*t)=n+c*i+2*(c*(j+2^k*t)) by ring]
    rcases (show (n+c*i)%2=0 ∨ (n+c*i)%2=1 by omega) with e|e
    · rw [shortcutStep_of_mod_two_eq_zero (by omega),shortcutStep_of_mod_two_eq_zero e,e,
        pow_zero,one_mul]
      omega
    · rw [shortcutStep_of_mod_two_eq_one (by omega),shortcutStep_of_mod_two_eq_one e,e,
        pow_one,mul_assoc 3 c]
      omega
  rw [iterate_succ_apply,iterate_succ_apply,h,h]
  exact u t

theorem bothEven {x a y b i : ℕ} (bit : i<2) (ex : (x+a*i)%2=0)
    (ey : (y+b*i)%2=0)
    (p : Join ((x+a*i)/2) a ((y+b*i)/2) b) : Join x a y b := by
  apply extend bit
  rw [shortcutStep_of_mod_two_eq_zero ex,shortcutStep_of_mod_two_eq_zero ey,
    ex,ey,pow_zero,one_mul,one_mul]
  exact p

theorem leftOdd {x a y b i : ℕ} (bit : i<2) (ex : (x+a*i)%2=1)
    (ey : (y+b*i)%2=0)
    (p : Join ((3*(x+a*i)+1)/2) (3*a) ((y+b*i)/2) b) : Join x a y b := by
  apply extend bit
  rw [shortcutStep_of_mod_two_eq_one ex,shortcutStep_of_mod_two_eq_zero ey,
    ex,ey,pow_zero,pow_one,one_mul]
  exact p

/-- After the first disagreement, keep the steeper line even until the
two slopes agree. At that point the new gap is at most (d-1)/2. -/
theorem catchUp {d : ℕ} (pos : 0<d)
    (next : ∀ u m a : ℕ, 2*m<d → a%2=1 → Join u a (u+m) a)
    {x a y : ℕ} (odd : a%2=1) (gap : y=3*x+d) : Join x a y (3*a) := by
  induction d using Nat.strong_induction_on generalizing x y with
  | ind d ih =>
    obtain ⟨i,bit,ey⟩ := pick y (3*a) 0 (by omega) (by decide)
    have h : y+3*a*i=3*(x+a*i)+d := by rw [gap];ring
    by_cases e : d%2=0
    · apply bothEven bit (by omega) ey
      refine ih (d/2) (by omega) (by omega) ?_ (by omega)
      exact fun u m b p w => next u m b (by omega) w
    · apply leftOdd bit (by omega) ey
      rw [show (y+3*a*i)/2=(3*(x+a*i)+1)/2+(d-1)/2 by omega]
      exact next _ _ _ (by omega) (by omega)

/-- A strictly decreasing gap argument. Both endpoints use one common bit. -/
theorem equalSlope (x a d : ℕ) (odd : a%2=1) : Join x a (x+d) a := by
  induction d using Nat.strong_induction_on generalizing x a with
  | ind d ih =>
    by_cases z : d=0
    · subst d; exact ⟨0,0,by decide,fun _ => rfl⟩
    obtain ⟨i,bit,ex⟩ := pick x a 0 odd (by decide)
    by_cases e : d%2=0
    · apply bothEven bit ex (by omega)
      rw [show (x+d+a*i)/2=(x+a*i)/2+d/2 by omega]
      exact ih (d/2) (by omega) _ _ odd
    · apply flip
      apply leftOdd bit (by omega) ex
      apply flip
      apply catchUp (d:=(3*d+1)/2) (by omega) _ odd (by omega)
      exact fun u m b l w => ih m (by omega) u b w

#print axioms flip
#print axioms pick
#print axioms extend
#print axioms bothEven
#print axioms leftOdd
#print axioms catchUp
#print axioms equalSlope
end CollatzConjecture.B09MeetingGap
