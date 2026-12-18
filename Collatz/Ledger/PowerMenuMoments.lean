import Collatz.Community.Ledger.PairedWalkDensity

/-! First, second and geometric moments of the ordinary paired walk. -/
namespace CollatzConjecture.PowerMenu
open PairedWalk
noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 14000000

def r : ℝ := 1001/1000
def M : ℝ := (r+r⁻¹)/2
def flux (s : State) := r^s.1+(r⁻¹)^s.1
def grow (s : State) := r^s.1

theorem r_pos : 0<r := by norm_num [r]
theorem one_r : 1≤r := by norm_num [r]
theorem M_one : 1≤M := by norm_num [M,r]

theorem avg_add (f g : State → ℝ) (n : ℕ) (s : State) :
    avg n (fun t=>f t+g t) s = avg n f s + avg n g s := by
  simpa using affine 1 1 f g n s

theorem avg_scale (f : State → ℝ) (a : ℝ) (n : ℕ) (s : State) :
    avg n (fun t=>a*f t) s=a*avg n f s := by
  simpa using affine a 0 f f n s

theorem avg_square (f : State → ℝ) (n : ℕ) (s : State) :
    (avg n f s)^2 ≤ avg n (fun t=>f t^2) s := by
  induction n generalizing s with
  | zero => rw [avg,avg]
  | succ n ih =>
    rw [avg,avg]
    linarith only [ih (lo s),ih (hi s),sq_nonneg (avg n f (lo s)-avg n f (hi s))]

theorem square_one (s : State) :
    (g (lo s)^2+g (hi s)^2)/2 ≤ g s^2+1 := by
  rcases s with ⟨k,c⟩
  by_cases a : c%2=0
  · simp only [g,lo,hi,a,ite_true]
    linarith
  cases k with
  | zero => norm_num [g,lo,hi,a]
  | succ k =>
    simp only [g,lo,hi,ite_eq_right a,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
      Nat.cast_add,Nat.cast_one,Nat.cast_succ]
    linarith

theorem square_many (n : ℕ) (s : State) :
    avg n (fun t=>g t^2) s ≤ g s^2+n := by
  induction n generalizing s with
  | zero => simp [avg]
  | succ n ih =>
    rw [avg,Nat.cast_succ]
    linarith only [ih (lo s),ih (hi s),square_one s]

theorem first_many (n : ℕ) (s : State) {a : ℝ} (p : 0≤a) (v : (n:ℝ)≤a^2) :
    avg n g s ≤ g s+a := by
  have w:=g_nn s
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [avg_square g n s,square_many n s,v,mul_nonneg w p]

theorem flux_pos (s : State) : 0≤flux s := by
  have:=r_pos
  unfold flux
  positivity

theorem flux_one (s : State) : (flux (lo s)+flux (hi s))/2 ≤ M*flux s := by
  rcases s with ⟨k,c⟩
  by_cases a : c%2=0
  · have f:=le_mul_of_one_le_left (flux_pos (k,c)) M_one
    simp only [lo,hi,flux,a,ite_true] at f ⊢
    linarith
  cases k with
  | zero => norm_num [lo,hi,flux,a,M,r]
  | succ k =>
    simp only [lo,hi,flux,ite_eq_right a,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
      M,pow_succ]
    norm_num [r]
    ring_nf
    exact le_rfl

theorem flux_many (n : ℕ) (s : State) : avg n flux s ≤ M^n*flux s := by
  induction n generalizing s with
  | zero => simp [avg]
  | succ n ih =>
    rw [avg,pow_succ,mul_assoc]
    have p : 0≤M^n := pow_nonneg (by linarith [M_one]) _
    linarith only [ih (lo s),ih (hi s),mul_le_mul_of_nonneg_left (flux_one s) p]

theorem grow_many (n : ℕ) (s : State) : avg n grow s ≤ 2*M^n*r^s.1 := by
  have t : 0<r := r_pos
  have l (v : State) : grow v ≤ flux v := by
    unfold grow flux
    exact le_add_of_nonneg_right (by positivity)
  have u : flux s ≤ 2*r^s.1 := by
    have p : r⁻¹≤r := by norm_num [r]
    unfold flux
    linarith only [pow_le_pow_left₀ (by positivity) p s.1]
  exact (mono l n s).trans ((flux_many n s).trans (by
    have d : 0≤M^n := pow_nonneg (by linarith [M_one]) _
    linarith only [mul_le_mul_of_nonneg_left u d]))

#print axioms square_many
#print axioms first_many
#print axioms grow_many
end
end CollatzConjecture.PowerMenu
