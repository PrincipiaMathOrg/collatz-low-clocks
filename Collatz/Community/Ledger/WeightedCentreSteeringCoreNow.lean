import Mathlib

namespace CollatzConjecture.WeightedCentreSteeringCoreNow

set_option maxHeartbeats 4000000

/-- Weighted exponent gap and exact integer residual. -/
structure State where
  g : ℤ
  d : ℤ
  deriving DecidableEq

def up (g : ℤ) : ℤ := 3^g.toNat
def down (g : ℤ) : ℤ := up (-g)

def step (s t : State) : Prop :=
  (t.g=s.g ∧ t.d=2*s.d+up s.g-down s.g) ∨
  (t.g=s.g+1 ∧ (if s.g<0 then 3 else 1)*t.d=2*s.d-down s.g) ∨
  (t.g=s.g-1 ∧ (if 0<s.g then 3 else 1)*t.d=2*s.d+up s.g) ∨
  (t.g=s.g ∧ 3*t.d=2*s.d)

def forbidden (s : State) : Prop :=
  (0<s.g ∧ s.d%3=1) ∨ (s.g<0 ∧ s.d%3=2)

def refl (s : State) : State := ⟨-s.g, -s.d⟩

theorem up_of_nonpos (g : ℤ) (h : g≤0) : up g=1 := by
  have ht : g.toNat=0 := by omega
  simp [up,ht]

theorem up_mod_three (g : ℤ) (h : 0<g) : up g%3=0 := by
  have ht : 0<g.toNat := by omega
  unfold up
  rw [show g.toNat=g.toNat-1+1 by omega,pow_succ,Int.mul_emod]
  simp

theorem odd_up (g : ℤ) : up g%2=1 := by
  unfold up
  generalize g.toNat=n
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ,Int.mul_emod,ih]; decide

theorem step_reflect (s t : State) (h : step s t) :
    step (refl s) (refl t) := by
  have h1 : up (-s.g)=down s.g := rfl
  have h2 : down (-s.g)=up s.g := by simp [down]
  rcases h with h|h|h|h
  · left
    simp only [refl,h1,h2]
    omega
  · right; right; left
    change -t.g = -s.g-1 ∧ (if 0 < -s.g then 3 else 1) * (-t.d) = 2 * (-s.d) + up (-s.g)
    rw [h1]
    by_cases hg : s.g<0
    · have hn : 0< -s.g := by omega
      simp only [if_pos hg] at h
      simp only [if_pos hn]
      omega
    · have hn : ¬ 0< -s.g := by omega
      simp only [if_neg hg] at h
      simp only [if_neg hn]
      omega
  · right; left
    change -t.g = -s.g+1 ∧ (if -s.g < 0 then 3 else 1) * (-t.d) = 2 * (-s.d) - down (-s.g)
    rw [h2]
    by_cases hg : 0<s.g
    · have hn : -s.g<0 := by omega
      simp only [if_pos hg] at h
      simp only [if_pos hn]
      omega
    · have hn : ¬ -s.g<0 := by omega
      simp only [if_neg hg] at h
      simp only [if_neg hn]
      omega
  · right; right; right
    simp only [refl]
    omega

theorem reflect_forbidden (s : State) : forbidden (refl s) ↔ forbidden s := by
  change ((0 < -s.g ∧ (-s.d)%3=1) ∨ (-s.g < 0 ∧ (-s.d)%3=2)) ↔ ((0<s.g ∧ s.d%3=1) ∨ (s.g<0 ∧ s.d%3=2))
  omega

private theorem trap_pos (s t : State) (h : step s t)
    (hg : 0<s.g) (hd : s.d%3=1) :
    0<t.g ∧ t.d%3=1 := by
  have hp := up_mod_three s.g hg
  have hm : down s.g=1 := up_of_nonpos (-s.g) (by omega)
  have hn : ¬s.g<0 := by omega
  rcases h with h|h|h|h
  · omega
  · simp only [if_neg hn,one_mul] at h
    omega
  · simp only [if_pos hg] at h
    omega
  · omega

theorem forbidden_step (s t : State) (hs : forbidden s) (h : step s t) :
    forbidden t := by
  rcases hs with hp|hn
  · exact Or.inl (trap_pos s t h hp.1 hp.2)
  · have hrg : 0<(refl s).g := by simp [refl]; omega
    have hrd : (refl s).d%3=1 := by simp [refl]; omega
    exact (reflect_forbidden t).mp (Or.inl (trap_pos _ _ (step_reflect s t h) hrg hrd))

/-- An exact terminal has a special signed predecessor. Neither mixed
transition can give zero because its numerator is odd. -/
theorem first_zero (s t : State) (h : step s t) (hne : s.d≠0)
    (hz : t.d=0) :
    s.g≠0 ∧ t.g=s.g ∧ 2*s.d=down s.g-up s.g := by
  have hp := odd_up s.g
  have hm := odd_up (-s.g)
  change down s.g%2=1 at hm
  rcases h with h|h|h|h
  · refine ⟨?_,h.1,by omega⟩
    intro h0
    have he : up s.g=1 := by simp [up,h0]
    have hf : down s.g=1 := by simp [down,up,h0]
    omega
  · by_cases hg : s.g<0
    · simp only [if_pos hg,hz,mul_zero] at h
      omega
    · simp only [if_neg hg,hz,mul_zero] at h
      omega
  · by_cases hg : 0<s.g
    · simp only [if_pos hg,hz,mul_zero] at h
      omega
    · simp only [if_neg hg,hz,mul_zero] at h
      omega
  · omega

/-- Exact-length reachability. No search over grade residues occurs. -/
inductive walk : ℕ → State → State → Prop
  | nil (s) : walk 0 s s
  | cons {n s t z} : step s t → walk n t z → walk (n+1) s z

theorem walk_trans {n m s t z} (h : walk n s t) (k : walk m t z) :
    walk (n+m) s z := by
  induction h with
  | nil => simpa only [zero_add] using k
  | @cons n s t u hstep hwalk ih =>
    rw [show n+1+m=n+m+1 by omega]
    exact walk.cons hstep (ih k)

theorem walk_reflect {n s t} (h : walk n s t) :
    walk n (refl s) (refl t) := by
  induction h with
  | nil => exact walk.nil _
  | cons hstep hwalk ih => exact walk.cons (step_reflect _ _ hstep) ih

theorem walk_forbidden {n s t} (h : walk n s t) (hs : forbidden s) :
    forbidden t := by
  induction h with
  | nil => exact hs
  | cons hstep hwalk ih => exact ih (forbidden_step _ _ hs hstep)

theorem no_terminal {n s t} (h : walk n s t) (hs : forbidden s) :
    t.d≠0 := by
  have hf := walk_forbidden h hs
  intro hz
  rcases hf with h|h <;> omega

#print axioms step_reflect
#print axioms first_zero
#print axioms forbidden_step
#print axioms walk_trans
#print axioms walk_reflect
#print axioms no_terminal
end CollatzConjecture.WeightedCentreSteeringCoreNow
