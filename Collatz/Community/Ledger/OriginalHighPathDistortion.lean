import Collatz.Community.Ledger.OriginalEarlyPairClockTransfer

/-! # Multiplicative error along an observed positive trajectory

In the coordinate x+1 an odd shortcut step is exactly multiplication by
3/2. An even step adds one to the numerator of the halving. When all
observed values stay high, these single-unit errors give a linear bound
on the total relative loss of the homogeneous coefficient.
-/
namespace CollatzConjecture.OriginalHighPathDistortion

open Function OriginalEarlyPairRigidity OriginalEarlyPairClockTransfer
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 350000

structure Loss (K j : ℕ) (x : ℚ) : Prop where
  nonneg : 0 ≤ x
  upper : x ≤ 1
  error : (K:ℚ)*(1-x) ≤ j

theorem Loss.mul {K i j : ℕ} {a b : ℚ} (x : Loss K i a) (y : Loss K j b) :
    Loss K (i+j) (a*b) := by
  refine ⟨mul_nonneg x.nonneg y.nonneg,
    (mul_le_mul_of_nonneg_right x.upper y.nonneg).trans (by simpa using y.upper),?_⟩
  calc
    (K:ℚ)*(1-a*b) ≤ K*((1-a)+(1-b)) := mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr x.upper) (sub_nonneg.mpr y.upper)]) (by positivity)
    _ = K*(1-a)+K*(1-b) := mul_add ..
    _ ≤ (i:ℚ)+j := add_le_add x.error y.error
    _ = _ := by push_cast;rfl

private theorem digit {K A Z : ℕ} (zp : 0 < Z) (floor : K ≤ Z) (sm : A ≤ Z)
    (one : Z ≤ A+1) : Loss K 1 ((A:ℚ)/Z) := by
  have hZ : (0:ℚ) < Z := by exact_mod_cast zp
  have oneQ : (Z:ℚ) ≤ A+1 := by exact_mod_cast one
  have small : (Z:ℚ)-A ≤ 1 := by linarith
  refine ⟨by positivity,(div_le_one hZ).mpr (by exact_mod_cast sm),?_⟩
  rw [show (K:ℚ)*(1-A/Z)=K*((Z:ℚ)-A)/Z by field_simp]
  apply (div_le_iff₀ hZ).mpr
  have cap:=mul_le_mul_of_nonneg_left small (show (0:ℚ) ≤ K by positivity)
  have limit : (K:ℚ) ≤ Z := by exact_mod_cast floor
  push_cast
  linarith

def factor (n : ℕ) : ℕ := if Even n then 1 else 3

private theorem step (n : ℕ) : factor n*(n+1) ≤ 2*(T n+1) ∧ 2*(T n+1) ≤ factor n*(n+1)+1 := by
  by_cases e : Even n
  · simp only [factor,shortcutStep,ite_eq_left e,one_mul];rw [Nat.even_iff] at e;omega
  · simp only [factor,shortcutStep,ite_eq_right e];rw [Nat.even_iff] at e;omega

def perStep (n : ℕ) : ℚ := ((factor n*(n+1) : ℕ):ℚ)/(2*(T n+1):ℕ)

def ratio (j n : ℕ) : ℚ :=
  (shortcutSlope j n:ℚ)*(n+1)/((2:ℚ)^j*((T^[j] n:ℚ)+1))

def High (K j n : ℕ) : Prop := ∀ i ≤ j, K ≤ T^[i] n+1

private theorem advance (j n : ℕ) : ratio (j+1) n=perStep n*ratio j (T n) := by
  have slope : shortcutSlope (j+1) n=factor n*shortcutSlope j (T n) := rfl
  simp only [ratio,perStep,slope,iterate_succ_apply,pow_succ]
  push_cast
  field_simp

theorem bounded {K j n : ℕ} (high : High K j n) : Loss K j (ratio j n) := by
  induction j generalizing n with
  | zero =>
    have nz : (n:ℚ)+1≠0 := by positivity
    simp only [ratio,shortcutSlope,iterate_zero_apply,pow_zero,Nat.cast_one,one_mul,div_self nz]
    exact ⟨by decide,le_rfl,by simp⟩
  | succ j ih =>
    have next : High K j (T n) := fun i le=>by
      simpa only [iterate_succ_apply] using high (i+1) (by omega)
    have seen : K ≤ T n+1 := by simpa only [iterate_one,Function.comp_apply] using high 1 (by omega)
    have one : Loss K 1 (perStep n) := digit (by omega) (by omega) (step n).1 (step n).2
    rw [advance,Nat.add_comm j 1]
    exact one.mul (ih next)

/-- Including the lower tip's extra unit puts both original tips over
the same starting parent n and costs at most one observation. -/
def observed (n i : ℕ) (s : Bool) : ℚ :=
  (3:ℚ)^(odds n i s)*n/((2:ℚ)^i*((T^[i] (arm s n):ℚ)+1))

theorem observation {K i n : ℕ} {s : Bool} (np : 0 < n) (high : High K i (arm s n)) :
    Loss K (i+1) (observed n i s) := by
  let A:=mult s*n
  let Z:=arm s n+1
  have floor : K ≤ Z := high 0 (Nat.zero_le _)
  have near : A ≤ Z ∧ Z ≤ A+1 := by
    cases s with
    | false => dsimp only [A,Z,arm,mult];simp
    | true => change 9*n ≤ 9*n-1+1 ∧ 9*n-1+1 ≤ 9*n+1;omega
  have initial : Loss K 1 ((A:ℚ)/Z) := digit (Nat.succ_pos _) floor near.1 near.2
  have prod:= (bounded high).mul initial
  have multS : mult s=3^(exponent s) := by cases s <;> decide
  have eqn : ratio i (arm s n)*((A:ℚ)/Z)=observed n i s := by
    unfold ratio observed odds
    dsimp only [A,Z];rw [shortcutSlope_eq_three_pow,multS,pow_add]
    push_cast
    field_simp
  exact eqn ▸ prod

#print axioms observation
end CollatzConjecture.OriginalHighPathDistortion
