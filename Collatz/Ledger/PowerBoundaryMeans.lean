import Collatz.Ledger.PowerBoundaryVariation
import Collatz.Ledger.PowerBoundaryScale

/-!
# Scaled prefix means for a label with summably many changes

We work with finite sums and only take limits over the dilation index.
No choice of a representative in a measurable equivalence class is used.
-/
namespace CollatzConjecture.PowerBoundaryMeans
open Filter PowerBoundaryVariation PowerBoundaryQuartet PowerBoundaryScale
open PowerPairTransfer (Inv)
open scoped Topology
set_option maxHeartbeats 28000000
set_option maxRecDepth 50000
noncomputable section
variable {P : ℕ → Prop} {R : ℕ → ℕ} {m n j a b : ℕ}

def scaled (R : ℕ → ℕ) (m j : ℕ) : ℝ := (R (m*4^j):ℝ)/4^j
def mass (R : ℕ → ℕ) (j : ℕ) : ℝ := (R (4^j):ℝ)/4^j
abbrev Small (R : ℕ → ℕ) : Prop := Summable (mass R)

theorem nonneg (R : ℕ → ℕ) (m j : ℕ) : 0 ≤ scaled R m j := by
  unfold scaled
  positivity

theorem mass_nonneg (R : ℕ → ℕ) (j : ℕ) : 0 ≤ mass R j := by
  unfold mass
  positivity

theorem shift (R : ℕ → ℕ) (k j : ℕ) :
    scaled R (4^k) j = (4:ℝ)^k * mass R (j+k) := by
  unfold scaled mass
  rw [pow_add, pow_add, Nat.mul_comm (4^k)]
  field_simp

theorem scaled_sum (h : Monotone R) (s : Small R) (m : ℕ) :
    Summable (scaled R m) := by
  have b : m ≤ 4^m := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by decide) m)
  apply Summable.of_nonneg_of_le (nonneg R m) _ (((summable_nat_add_iff m).mpr s).mul_left ((4:ℝ)^m))
  intro j
  change scaled R m j ≤ 4^m * mass R (j+m)
  rw [←shift]
  unfold scaled
  gcongr
  exact h (Nat.mul_le_mul_right _ b)

theorem dilation (R : ℕ → ℕ) (m j : ℕ) :
    scaled R m (j+1) = scaled R (4*m) j / 4 := by
  unfold scaled
  rw [pow_succ,pow_succ,show m*(4^j*4)=4*m*4^j by ring]
  ring

theorem local_error (inv : Inv P) (h : a ≤ b) (j : ℕ) :
    |(scaled (A P) b (j+1)-scaled (A P) a (j+1)) -
       (scaled (A P) b j-scaled (A P) a j)| ≤
    scaled (D P) (4*b) j - scaled (D P) (4*a) j := by
  rw [dilation,dilation]
  have z:=quadruple inv (Nat.mul_le_mul_right (4^j) h)
  have q : (0:ℝ)<4*4^j := by positivity
  unfold scaled
  rw [Nat.mul_assoc 4 b, Nat.mul_assoc 4 a]
  convert (div_le_div_of_nonneg_right z q.le) using 1
  · rw [←abs_of_pos q,←abs_div]
    congr 1
    field_simp
  · field_simp

theorem step (inv : Inv P) (m j : ℕ) :
    dist (scaled (A P) m j) (scaled (A P) m j.succ) ≤ scaled (D P) (4*m) j := by
  have h:=local_error inv (show 0 ≤ m by omega) j
  have z (k : ℕ) : scaled (A P) 0 k=0 := by simp [scaled,A,total]
  have t : scaled (D P) (4*0) j=0 := by simp [scaled,D,total]
  rw [z,z,t,sub_zero,sub_zero,sub_zero] at h
  rw [Real.dist_eq,abs_sub_comm]
  exact h

theorem exists_limit (inv : Inv P) (s : Small (D P)) (m : ℕ) :
    ∃ y : ℝ, Tendsto (scaled (A P) m) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  exact Summable.of_nonneg_of_le (fun _ => dist_nonneg) (step inv m)
    (scaled_sum (mono _) s (4*m))

theorem increments (P : ℕ → Prop) (ab : a ≤ b) (j : ℕ) :
    0 ≤ scaled (A P) b j-scaled (A P) a j ∧
    scaled (A P) b j-scaled (A P) a j ≤ (b:ℝ)-a := by
  have h:=Nat.mul_le_mul_right (4^j) ab
  have l : (A P (a*4^j):ℝ) ≤ A P (b*4^j) := by exact_mod_cast (show A P (a*4^j) ≤ A P (b*4^j) from mono _ h)
  have e : (A P (b*4^j):ℝ) + a*(4:ℝ)^j ≤ A P (a*4^j) + b*(4:ℝ)^j := by
    exact_mod_cast bounded P h
  unfold scaled
  rw [←sub_div]
  exact ⟨div_nonneg (sub_nonneg.mpr l) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem lip (P : ℕ → Prop) (a b j : ℕ) :
    |scaled (A P) a j - scaled (A P) b j| ≤ |(a:ℝ)-b| := by
  rcases le_total a b with ab|ba
  · obtain ⟨l,r⟩:=increments P ab j
    rw [abs_sub_comm,abs_of_nonneg l,abs_sub_comm (a:ℝ)]
    exact r.trans (le_abs_self _)
  obtain ⟨l,r⟩:=increments P ba j
  rw [abs_of_nonneg l]
  exact r.trans (le_abs_self _)

theorem six_error (inv : Inv P) (m j : ℕ) :
    |scaled (A P) (6*m) j - 3*scaled (A P) (2*m) j| ≤ 12 * scaled (D P) (6*m) j := by
  have z:=three inv (m*4^j)
  have q : (0:ℝ)<4^j := by positivity
  unfold scaled
  rw [Nat.mul_assoc 6 m,Nat.mul_assoc 2 m,←mul_div_assoc,←sub_div,abs_div,abs_of_pos q,
    ←mul_div_assoc]
  exact div_le_div_of_nonneg_right z q.le

theorem linear_limit (inv : Inv P) (s : Small (D P)) :
    ∃ c : ℝ, ∀ m : ℕ, Tendsto (scaled (A P) m) atTop (𝓝 ((m:ℝ)*c)) := by
  choose u hu using exists_limit inv s
  have z : u 0=0 := by
    apply tendsto_nhds_unique (hu 0)
    simp [show scaled (A P) 0=(fun _ => (0:ℝ)) by funext j;simp [scaled,A,total]]
  have t (a b : ℕ) : |u a-u b| ≤ |(a:ℝ)-b| :=
    le_of_tendsto ((hu a).sub (hu b)).abs (Eventually.of_forall (lip P a b))
  have four (m : ℕ) : u (4*m)=4*u m := by
    have h:=((hu m).comp (tendsto_add_atTop_nat 1)).const_mul (4:ℝ)
    apply tendsto_nhds_unique (hu (4*m))
    apply h.congr'
    filter_upwards with j
    simp only [Function.comp_apply,dilation]
    ring
  have six (m : ℕ) : u (6*m)=3*u (2*m) := by
    have v:=((hu (6*m)).sub ((hu (2*m)).const_mul (3:ℝ))).abs
    have w:=((scaled_sum (mono _) s (6*m)).tendsto_atTop_zero).const_mul (12:ℝ)
    have e:=le_of_tendsto_of_tendsto v w (Eventually.of_forall (six_error inv m))
    rw [mul_zero] at e
    exact sub_eq_zero.mp (abs_nonpos_iff.mp e)
  have p : Scale u 3 := by
    refine ⟨by decide,fun m => ?_⟩
    have e:=four (3*m)
    rw [show 4*(3*m)=6*(2*m) by ring,six,show 2*(2*m)=4*m by ring,four] at e
    norm_num
    linarith
  have q : Scale u 4 := ⟨by decide,fun m => by simpa using four m⟩
  exact ⟨u 1,fun m => by rw [←linear z t p q m];exact hu m⟩

#print axioms nonneg
#print axioms mass_nonneg
#print axioms shift
#print axioms scaled_sum
#print axioms dilation
#print axioms local_error
#print axioms step
#print axioms exists_limit
#print axioms increments
#print axioms lip
#print axioms six_error
#print axioms linear_limit
end
end CollatzConjecture.PowerBoundaryMeans
