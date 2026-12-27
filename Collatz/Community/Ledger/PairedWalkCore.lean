import Mathlib

/-! Fair low-bit transitions on an ordered pair x, 3^k*x+c.
The sign of c is retained. At k=0 only a negative grade triggers a swap. -/
namespace CollatzConjecture.PairedWalk
abbrev State := ℕ × ℤ

def lo (s : State) : State :=
  if s.2%2=0 then (s.1,s.2/2) else (s.1+1,(3*s.2+1)/2)

def hi (s : State) : State :=
  if s.2%2=0 then (s.1,(3*s.2+1-3^s.1)/2)
  else if s.1=0 then (1,(1-3*s.2)/2) else (s.1-1,(s.2-3^(s.1-1))/2)

noncomputable section
def avg : ℕ → (State → ℝ) → State → ℝ
  | 0,f,s => f s
  | n+1,f,s => (avg n f (lo s) + avg n f (hi s))/2

theorem mono {f g : State → ℝ} (h : ∀ s, f s ≤ g s) (n : ℕ) (s : State) :
    avg n f s ≤ avg n g s := by
  induction n generalizing s with
  | zero => exact h _
  | succ n ih => rw [avg,avg];gcongr <;> apply ih

theorem affine (a b : ℝ) (f g : State → ℝ) (n : ℕ) (s : State) :
    avg n (fun t => a*f t+b*g t) s = a*avg n f s + b*avg n g s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [avg,ih,ih,avg,avg];ring

theorem const (b : ℝ) (n : ℕ) (s : State) :
    avg n (fun _ => b) s = b := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [avg,ih,ih];ring

theorem grades (s : State) :
    s.1 ≤ (lo s).1+1 ∧ s.1 ≤ (hi s).1+1 ∧
    (lo s).1 ≤ s.1+1 ∧ (hi s).1 ≤ s.1+1 := by
  unfold lo hi
  split_ifs <;> dsimp <;> omega

theorem local_mono (f g : State → ℝ) (n : ℕ) (s : State)
    (h : ∀ t : State, s.1 ≤ t.1+n → f t ≤ g t) :
    avg n f s ≤ avg n g s := by
  induction n generalizing s with
  | zero => exact h _ (by omega)
  | succ n ih =>
    have := grades s
    rw [avg,avg]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add (ih _ (fun t ht => h t (by omega))) (ih _ (fun t ht => h t (by omega)))

def mass (s : State) : ℝ := (s.2.natAbs : ℝ)/3^s.1
def rad (s : State) : ℝ := Real.sqrt (mass s)
theorem rad_nn (s : State) : 0 ≤ rad s := Real.sqrt_nonneg _
theorem rad_sq (s : State) : rad s ^ 2 = mass s := by
  unfold rad mass
  rw [Real.sq_sqrt (by positivity)]

theorem mass_lo (s : State) : 2*mass (lo s) ≤ mass s+1 := by
  rcases s with ⟨k,c⟩
  simp only [mass,lo]
  have large : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
  split
  · dsimp
    have h : 2*((c/2).natAbs:ℝ) ≤ (c.natAbs:ℝ) := by
      exact_mod_cast (show 2*(c/2).natAbs ≤ c.natAbs by omega)
    field_simp
    linarith
  · dsimp
    have h : 2*(((3*c+1)/2).natAbs:ℝ) ≤ 3*(c.natAbs:ℝ)+1 := by
      exact_mod_cast (show 2*((3*c+1)/2).natAbs ≤ 3*c.natAbs+1 by omega)
    rw [pow_succ]
    field_simp
    linarith

theorem mass_hi (s : State) : 2*mass (hi s) ≤ 3*mass s+1 := by
  rcases s with ⟨k,c⟩
  simp only [mass,hi]
  split
  · dsimp
    have odd := (show Odd (3:ℤ) by decide).pow (n:=k)
    obtain ⟨z,hz⟩:=odd
    have large : (1:ℤ) ≤ 3^k := one_le_pow₀ (by norm_num)
    have h : 2*(((3*c+1-3^k)/2).natAbs:ℝ) ≤ 3*(c.natAbs:ℝ)+(3:ℝ)^k := by
      exact_mod_cast (show 2*((3*c+1-3^k)/2).natAbs ≤ 3*c.natAbs+(3:ℕ)^k by
        have : ((3:ℕ)^k:ℤ)=(3:ℤ)^k := by norm_cast
        omega)
    field_simp
    linarith
  · split
    next eq =>
      subst k
      have h : 2*(((1-3*c)/2).natAbs:ℝ) ≤ 3*(c.natAbs:ℝ)+1 := by
        exact_mod_cast (show 2*((1-3*c)/2).natAbs ≤ 3*c.natAbs+1 by omega)
      dsimp
      simp only [pow_zero,pow_one,div_one]
      have hn : 0≤(c.natAbs:ℝ) := by positivity
      linarith
    next nz =>
      obtain _|k := k
      · contradiction
      simp only [Nat.add_sub_cancel]
      obtain ⟨z,hz⟩ := (show Odd (3:ℤ) by decide).pow (n:=k)
      have hp : (1:ℤ) ≤ 3^k := one_le_pow₀ (by norm_num)
      have h : 2*(((c-3^k)/2).natAbs:ℝ) ≤ c.natAbs+(3:ℝ)^k := by
        exact_mod_cast (show 2*((c-3^k)/2).natAbs ≤ c.natAbs+(3:ℕ)^k by
          have : ((3:ℕ)^k:ℤ)=(3:ℤ)^k := by norm_cast
          omega)
      rw [pow_succ]
      field_simp
      linarith

theorem radius_one (s : State) :
    (rad (lo s) + rad (hi s))/2 ≤ (29/30)*rad s+1 := by
  have p := rad_nn s
  have h₀ := mass_lo s
  have h₁ := mass_hi s
  rw [←rad_sq,←rad_sq] at h₀ h₁
  have a : rad (lo s) ≤ (7072/10000)*rad s+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (rad s)]
  have b : rad (hi s) ≤ (12248/10000)*rad s+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (rad s)]
  linarith

theorem radius_iter (n : ℕ) (s : State) :
    avg n rad s ≤ (29/30)^n*rad s + 30*(1-(29/30)^n) := by
  induction n generalizing s with
  | zero => rw [avg,pow_zero];linarith
  | succ n ih =>
    rw [avg,pow_succ]
    have h:=mul_le_mul_of_nonneg_left (radius_one s) (by positivity : (0:ℝ) ≤ (29/30)^n)
    linarith [ih (lo s),ih (hi s)]

theorem radius_many (n : ℕ) (s : State) :
    avg n rad s ≤ (29/30)^n*rad s + 30 := by
  linarith [radius_iter n s, show (0:ℝ) ≤ (29/30)^n by positivity]

#print axioms mass_lo
#print axioms mass_hi
#print axioms radius_one
#print axioms radius_many
end
end CollatzConjecture.PairedWalk
