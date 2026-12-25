import Mathlib

namespace CollatzConjecture.SymbolicJumpSupermartingale
noncomputable section
set_option maxHeartbeats 4000000

def a : ℝ := 91/128
def b : ℝ := 157/128
def r : ℝ := 29/32
def D : ℝ := 44
def K : ℝ := 208

/-- One supersolution of the killed weighted walk, capturing both
the returning coefficient and the additive drift budget. -/
def phi (q : ℕ) (v : ℝ) : ℝ := r^q*v+D*K*(1-r^q)

theorem phi_zero (v : ℝ) : phi 0 v=v := by simp [phi]
theorem r_nonneg : 0≤r := by norm_num [r]
theorem r_le_one : r≤1 := by norm_num [r]

theorem phi_nonneg (q : ℕ) {v : ℝ} (hv : 0≤v) : 0≤phi q v := by
  have hr : 0≤r^q := pow_nonneg r_nonneg _
  have hr' : r^q≤1 := pow_le_one₀ r_nonneg r_le_one
  unfold phi
  exact add_nonneg (mul_nonneg hr hv)
    (mul_nonneg (by norm_num [D,K]) (sub_nonneg.mpr hr'))

theorem phi_mono (q : ℕ) {x y : ℝ} (h : x≤y) : phi q x≤phi q y := by
  unfold phi
  have h0 := mul_le_mul_of_nonneg_left h (pow_nonneg r_nonneg q)
  linarith

/-- One fair opposite-parity jump contracts the supersolution in
conditional mean, using only two upper bounds on those means. -/
theorem conditional_drift (q : ℕ) (v u d : ℝ) (hv : 0≤v)
    (hu : u≤a*v+D) (hd : d≤b*v+D) :
    (phi (q+2) u+phi q d)/2≤phi (q+1) v := by
  have hu' := phi_mono (q+2) hu
  have hd' := phi_mono q hd
  calc
    _ ≤ (phi (q+2) (a*v+D)+phi q (b*v+D))/2 := by linarith
    _ = phi (q+1) v-r^q*((r-(a*r^2+b)/2)*v+
        D*(K*(1-r)^2-(1+r^2))/2) := by
      simp only [phi,pow_succ]
      ring
    _ ≤ _ := by
      apply sub_le_self
      apply mul_nonneg (pow_nonneg r_nonneg _)
      apply add_nonneg
      · exact mul_nonneg (by norm_num [r,a,b]) hv
      · norm_num [D,K,r]

/-- A finite subprobability distribution over arbitrary child states.
Unfinished truncated waits contribute zero mass. -/
def Good {S : Type*} (xs : List (ℝ × S)) : Prop :=
  ∀ x ∈ xs, 0≤x.1

def weighted {S : Type*} (xs : List (ℝ × S)) (f : S → ℝ) : ℝ :=
  (xs.map (fun x => x.1*f x.2)).sum

def mass {S : Type*} (xs : List (ℝ × S)) : ℝ := weighted xs (fun _ => 1)

private theorem weighted_mono {S : Type*} (xs : List (ℝ × S)) (h : Good xs)
    (f g : S → ℝ) (hle : ∀ v, f v≤g v) :
    weighted xs f≤weighted xs g := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : Good xs := fun y hy => h y (by simp [hy])
    simp only [weighted,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (hle x.2) hx) (ih ht)

private theorem weighted_affine {S : Type*} (xs : List (ℝ × S)) (f : S → ℝ)
    (A B : ℝ) :
    weighted xs (fun v => A*f v+B)=A*weighted xs f+B*mass xs := by
  induction xs with
  | nil => simp [weighted,mass]
  | cons x xs ih =>
    simp only [weighted,List.map_cons,List.sum_cons,mass,mul_one] at *
    rw [ih]
    ring

/-- If a truncated child distribution has mass≤1 and potential
mean≤v, its weighted supersolution is at most phi(q,v). -/
theorem weighted_phi {S : Type*} (q : ℕ) (xs : List (ℝ × S)) (f : S → ℝ)
    (v : ℝ) (hm : mass xs≤1) (hv : weighted xs f≤v) :
    weighted xs (fun w => phi q (f w))≤phi q v := by
  change weighted xs (fun w => r^q*f w+D*K*(1-r^q))≤_
  rw [weighted_affine]
  have h1 := mul_le_mul_of_nonneg_left hv (pow_nonneg r_nonneg q)
  have hpow : r^q≤1 := pow_le_one₀ r_nonneg r_le_one
  have hc : 0≤D*K*(1-r^q) :=
    mul_nonneg (show 0≤D*K by norm_num [D,K]) (sub_nonneg.mpr hpow)
  have h2 := mul_le_mul_of_nonneg_left hm hc
  unfold phi
  linarith

/-- The kernel depends on the entire state, not merely its potential.
In particular S can be the signed offset, and value can depend on q. -/
abbrev Kernel (S : Type*) := ℕ → S → Bool → List (ℝ × S)

structure Admissible {S : Type*} (J : Kernel S) (value : ℕ → S → ℝ) : Prop where
  value_nonneg : ∀ q s, 0≤value q s
  good : ∀ q s c, Good (J (q+1) s c)
  mass_le : ∀ q s c, mass (J (q+1) s c)≤1
  up : ∀ q s, weighted (J (q+1) s false) (value (q+2))≤a*value (q+1) s+D
  down : ∀ q s, weighted (J (q+1) s true) (value q)≤b*value (q+1) s+D

/-- Finite expectation of the potential at the first zero exponent
within n jumps, assigning zero to paths not yet killed at zero. -/
def hit {S : Type*} (J : Kernel S) (value : ℕ → S → ℝ) : ℕ → ℕ → S → ℝ
  | _,0,s => value 0 s
  | 0,_+1,_ => 0
  | n+1,q+1,s => (weighted (J (q+1) s false) (hit J value n (q+2))+
      weighted (J (q+1) s true) (hit J value n q))/2

/-- Uniform returning potential bound at every finite jump cutoff,
without conditioning on the complete excursion, independence of
the offset, or a finite mean return clock. -/
theorem hit_le {S : Type*} (J : Kernel S) (value : ℕ → S → ℝ)
    (hJ : Admissible J value) (n q : ℕ) (s : S) :
    hit J value n q s≤phi q (value q s) := by
  induction n generalizing q s with
  | zero =>
    cases q with
    | zero => simp [hit,phi_zero]
    | succ q => exact phi_nonneg _ (hJ.value_nonneg _ _)
  | succ n ih =>
    cases q with
    | zero => simp [hit,phi_zero]
    | succ q =>
      simp only [hit]
      have h0 := weighted_mono _ (hJ.good q s false) _ _
        (fun w => ih (q+2) w)
      have h1 := weighted_mono _ (hJ.good q s true) _ _
        (fun w => ih q w)
      have h2 := weighted_phi (q+2) _ _ _ (hJ.mass_le q s false) (hJ.up q s)
      have h3 := weighted_phi q _ _ _ (hJ.mass_le q s true) (hJ.down q s)
      have h4 := conditional_drift q (value (q+1) s)
        (a*value (q+1) s+D) (b*value (q+1) s+D)
        (hJ.value_nonneg _ _) le_rfl le_rfl
      linarith

/-- At zero, the initial upward departure has directional mean
≤a*v+1. The full return bound improves to (2/3)v+859. -/
theorem return_bound {S : Type*} (J : Kernel S) (value : ℕ → S → ℝ)
    (hJ : Admissible J value) (xs : List (ℝ × S)) (n : ℕ)
    (v : ℝ) (hv : 0≤v) (hg : Good xs) (hm : mass xs≤1)
    (hmean : weighted xs (value 1)≤a*v+1) :
    weighted xs (hit J value n 1)≤(2/3:ℝ)*v+859 := by
  calc
    _ ≤ weighted xs (fun w => phi 1 (value 1 w)) :=
      weighted_mono xs hg _ _ (fun w => hit_le J value hJ n 1 w)
    _ ≤ phi 1 (a*v+1) := weighted_phi 1 xs _ _ hm hmean
    _ ≤ _ := by
      norm_num [phi,a,r,D,K]
      linarith

theorem compact_drift (v w : ℝ) (hv : 5154<v) (hw : w≤(2/3:ℝ)*v+859) :
    w≤(5/6:ℝ)*v := by linarith

#print axioms conditional_drift
#print axioms hit_le
#print axioms return_bound
#print axioms compact_drift
end
end CollatzConjecture.SymbolicJumpSupermartingale
