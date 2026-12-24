import Collatz.Ledger.MixedResiduesMore

/-! Symbolic affine-return bounds, with no enumerated residue or trajectory
data. Only the shortcut-map definition is used from the imported project.
The usual parity-affine representation is standard Collatz mathematics;
all original authors retain credit. GPT-6.1-Sol. -/
namespace CollatzConjecture.ProtectedRunReturnAlgebra
open Function
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem two_mul_step (n : ℕ) :
    2 * shortcutStep n = if Even n then n else 3*n+1 := by
  unfold shortcutStep
  split_ifs with h
  · rw [Nat.even_iff] at h
    omega
  · rw [Nat.even_iff] at h
    omega

/-- Every iterate has a positive affine multiplier and a uniformly bounded
offset. The proof is induction on the symbolic iteration length. -/
theorem affine_data (n j : ℕ) :
    ∃ P C : ℕ, 0 < P ∧
      2^j * shortcutStep^[j] n = P*n+C ∧ C+2^j ≤ 3^j := by
  induction j with
  | zero => exact ⟨1,0,by norm_num,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨P,C,hP,heq,hbound⟩ := ih
    have hp : (2:ℕ)^j ≤ 3^j := Nat.pow_le_pow_left (by omega) j
    by_cases h : Even (shortcutStep^[j] n)
    · refine ⟨P,C,hP,?_,?_⟩
      · rw [iterate_succ_apply',pow_succ]
        calc
          _ = 2^j * (2 * shortcutStep (shortcutStep^[j] n)) := by ring
          _ = 2^j * shortcutStep^[j] n := by rw [two_mul_step,ite_eq_left h]
          _ = _ := heq
      · rw [pow_succ,pow_succ]
        omega
    · refine ⟨3*P,3*C+2^j,by positivity,?_,?_⟩
      · rw [iterate_succ_apply',pow_succ]
        calc
          _ = 2^j * (2 * shortcutStep (shortcutStep^[j] n)) := by ring
          _ = 2^j * (3 * shortcutStep^[j] n+1) := by rw [two_mul_step,ite_eq_right h]
          _ = 3 * (2^j * shortcutStep^[j] n) + 2^j := by ring
          _ = _ := by rw [heq]; ring
      · rw [pow_succ,pow_succ]
        omega

/-- Uniform obstruction for every rational residue cylinder, with arbitrary
positive modulus A and denominator D. No finite set of cylinders is used. -/
theorem rational_cylinder_return_bound (A B D H q r j : ℕ)
    (hA : 0 < A) (hD : 0 < D) (hB : D*B+1=H*A) (hr : r < q)
    (hreturn : shortcutStep^[j] (A*q+B) = A*r+B) :
    A < D*3^j := by
  obtain ⟨P,C,hP,heq,hbound⟩ := affine_data (A*q+B) j
  rw [hreturn] at heq
  let K := 2^j
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hsmall : A*r+B < A*q+B := by nlinarith
  have hPK : P < K := by
    by_contra hn
    have hm := Nat.mul_le_mul_right (A*q+B) (show K ≤ P by omega)
    have hs := Nat.mul_lt_mul_of_pos_left hsmall hKpos
    change K*(A*r+B)=P*(A*q+B)+C at heq
    omega
  let d := K-P
  have hd : 0 < d := by dsimp [d]; omega
  have hsum : P+d=K := by dsimp [d]; omega
  have he : A*(D*K*r+H*d) = A*(D*P*q)+(D*C+d) := by
    change K*(A*r+B)=P*(A*q+B)+C at heq
    rw [←hsum] at heq ⊢
    have hb := congrArg (fun x : ℕ => x*d) hB
    have hm := congrArg (fun x : ℕ => D*x) heq
    nlinarith [hb,hm]
  have hdiv : A ∣ D*C+d := by
    have hleft : A ∣ A*(D*P*q)+(D*C+d) := by
      rw [←he]
      exact dvd_mul_right A _
    exact (Nat.dvd_add_iff_right (dvd_mul_right A (D*P*q))).mpr hleft
  have hpos : 0 < D*C+d := by omega
  have hlo : A ≤ D*C+d := Nat.le_of_dvd hpos hdiv
  have hdK : d < K := by omega
  have hKK : K ≤ D*K := by
    calc
      _ = 1*K := by ring
      _ ≤ _ := Nat.mul_le_mul_right K (by omega)
  have hupper : D*C+d < D*(C+K) := by
    calc
      _ < D*C+K := Nat.add_lt_add_left hdK _
      _ ≤ D*C+D*K := Nat.add_le_add_left hKK _
      _ = _ := by ring
  have hb : C+K ≤ 3^j := hbound
  exact hlo.trans_lt (hupper.trans_le (Nat.mul_le_mul_left D hb))

theorem return_requires_wrap (A B q r j : ℕ)
    (hA : 0 < A) (hB : 8*B+1=3*A) (hr : r < q)
    (hreturn : shortcutStep^[j] (A*q+B) = A*r+B) :
    A < 8*3^j :=
  rational_cylinder_return_bound A B 8 3 q r j hA (by omega) hB hr hreturn

/-- For modulus 3^m, a decreasing cofactor return needs at least m-1
shortcut steps. No parity-word enumeration or fixed-clock check is used. -/
theorem minimum_return_length (m B q r j : ℕ)
    (hB : 8*B+1=3*3^m) (hr : r < q)
    (hreturn : shortcutStep^[j] (3^m*q+B) = 3^m*r+B) :
    m-1 ≤ j := by
  have h := return_requires_wrap (3^m) B q r j (by positivity) hB hr hreturn
  by_contra hn
  have hj : j+2 ≤ m := by omega
  have hp : (3:ℕ)^(j+2) ≤ 3^m := Nat.pow_le_pow_right (by omega) hj
  have he : (3:ℕ)^(j+2)=9*3^j := by rw [pow_add]; norm_num; ring
  rw [he] at hp
  have hpos : 0 < (3:ℕ)^j := by positivity
  omega

/-- Geometric parametrization of the image cylinder. -/
def geometricOffset (h : ℕ) : ℕ := ∑ i ∈ Finset.range (h+1), 9^i

theorem nine_power (h : ℕ) : (9:ℕ)^(h+1) = 3*3^(2*h+1) := by
  calc
    _ = ((3:ℕ)^2)^(h+1) := by norm_num
    _ = 3^(2*(h+1)) := by rw [pow_mul]
    _ = 3^(2*h+1+1) := by congr 1
    _ = _ := by rw [pow_succ]; ring

theorem geometric_succ (h : ℕ) :
    geometricOffset (h+1)=geometricOffset h+9^(h+1) := by
  unfold geometricOffset
  rw [Finset.sum_range_succ]

theorem geometric_identity (h : ℕ) :
    8*geometricOffset h+1 = 3*3^(2*h+1) := by
  have hg (k : ℕ) : 8*(∑ i ∈ Finset.range (k+1), (9:ℕ)^i)+1 = 9^(k+1) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ,pow_succ (9:ℕ) (k+1)]
      nlinarith
  exact (hg h).trans (nine_power h)

def image (h q : ℕ) : ℕ := 3^(2*h+1)*q+geometricOffset h

def source (h q : ℕ) : ℕ := 2^(2*h)*(8*q+3)-1

theorem image_shift (h q : ℕ) : image h (9*q+3)=image (h+1) q := by
  have hp : (3:ℕ)^(2*(h+1)+1)=9*3^(2*h+1) := by
    calc
      _ = 3^((2*h+1)+2) := by congr 1
      _ = _ := by rw [pow_add]; norm_num; ring
  unfold image
  rw [geometric_succ,nine_power,hp]
  ring

theorem source_step_pair (h q : ℕ) :
    shortcutStep^[2] (source (h+1) q)=source h (9*q+3) := by
  let v := 2^(2*h)*(8*q+3)
  have hv : 0 < v := by dsimp [v]; positivity
  have hp : (2:ℕ)^(2*(h+1))=4*2^(2*h) := by
    calc
      _ = 2^(2*h+2) := by congr 1
      _ = _ := by rw [pow_add]; norm_num; ring
  have hs : source (h+1) q=4*v-1 := by
    unfold source
    rw [hp]
    dsimp [v]
    congr 1; ring
  have hodd₁ : ¬Even (4*v-1) := by rw [Nat.even_iff]; omega
  have hodd₂ : ¬Even (6*v-1) := by rw [Nat.even_iff]; omega
  have hs₁ : shortcutStep (4*v-1)=6*v-1 := by
    have ht := two_mul_step (4*v-1)
    rw [ite_eq_right hodd₁] at ht
    omega
  have hs₂ : shortcutStep (6*v-1)=9*v-1 := by
    have ht := two_mul_step (6*v-1)
    rw [ite_eq_right hodd₂] at ht
    omega
  rw [hs]
  change shortcutStep (shortcutStep (4*v-1))=source h (9*q+3)
  rw [hs₁,hs₂]
  dsimp [source,v]
  congr 1; ring

/-- The entire long-odd-prefix family is handled by symbolic induction on
the run parameter h. No trajectory at a particular h or q is enumerated. -/
theorem source_to_image (h q : ℕ) :
    shortcutStep^[2*h+3] (source h q)=image h q := by
  induction h generalizing q with
  | zero =>
    have hs : source 0 q=8*q+2 := by unfold source; norm_num
    have he₁ : Even (8*q+2) := by rw [Nat.even_iff]; omega
    have ho₂ : ¬Even (4*q+1) := by rw [Nat.even_iff]; omega
    have he₃ : Even (6*q+2) := by rw [Nat.even_iff]; omega
    have ht₁ : shortcutStep (8*q+2)=4*q+1 := by
      have ht := two_mul_step (8*q+2)
      rw [ite_eq_left he₁] at ht
      omega
    have ht₂ : shortcutStep (4*q+1)=6*q+2 := by
      have ht := two_mul_step (4*q+1)
      rw [ite_eq_right ho₂] at ht
      omega
    have ht₃ : shortcutStep (6*q+2)=3*q+1 := by
      have ht := two_mul_step (6*q+2)
      rw [ite_eq_left he₃] at ht
      omega
    have hi : image 0 q=3*q+1 := by norm_num [image,geometricOffset]
    rw [hs,hi]
    change shortcutStep (shortcutStep (shortcutStep (8*q+2)))=3*q+1
    rw [ht₁,ht₂,ht₃]
  | succ h ih =>
    rw [show 2*(h+1)+3=(2*h+3)+2 by omega,iterate_add_apply,
      source_step_pair,ih,image_shift]

theorem geometric_parity (h : ℕ) : geometricOffset h%2=(h+1)%2 := by
  induction h with
  | zero => norm_num [geometricOffset]
  | succ h ih =>
    have hp : (9:ℕ)^(h+1)%2=1 := by simp [Nat.pow_mod]
    rw [geometric_succ,Nat.add_mod,ih,hp]
    omega

theorem image_parity (h q : ℕ) : image h q%2=(q+(h+1))%2 := by
  have hp : (3:ℕ)^(2*h+1)%2=1 := by simp [Nat.pow_mod]
  calc
    _ = (q+geometricOffset h)%2 := by simp [image,Nat.add_mod,Nat.mul_mod,hp]
    _ = _ := by simp only [Nat.add_mod,geometric_parity,Nat.mod_mod]

theorem image_identity (h q : ℕ) :
    8*image h q+1 = 3^(2*h+1)*(8*q+3) := by
  have hg := geometric_identity h
  unfold image
  nlinarith

theorem image_mod_three (h q : ℕ) : image h q%3=1 := by
  have ha : (3:ℕ)^(2*h+1)%3=0 := by rw [pow_succ,Nat.mul_mod]; simp
  have hb : geometricOffset h%3=1 := by
    have hg := geometric_identity h
    omega
  unfold image
  rw [Nat.add_mod,Nat.mul_mod,ha,hb]
  norm_num

theorem reset_even_no_odd_predecessor (h q s z : ℕ)
    (hs : Even s) (hz : 2^s*z=image h q) : ¬3∣z+1 := by
  have hp : (2:ℕ)^s%3=1 := by
    obtain ⟨k,hk⟩ := hs
    have he : s=2*k := by omega
    rw [he,pow_mul]
    simp [Nat.pow_mod]
  have hm := congrArg (fun x : ℕ => x%3) hz
  rw [Nat.mul_mod,hp,image_mod_three] at hm
  have hres : z%3=1 := by simpa using hm
  intro hd
  have hzero := Nat.mod_eq_zero_of_dvd hd
  omega

theorem reset_odd_has_odd_predecessor (h q s z : ℕ)
    (hs : Odd s) (hz : 2^s*z=image h q) : 3∣z+1 := by
  have hp : (2:ℕ)^s%3=2 := by
    obtain ⟨k,hk⟩ := hs
    have he : s=2*k+1 := by omega
    rw [he,pow_add,pow_mul]
    simp [Nat.mul_mod,Nat.pow_mod]
  have hm := congrArg (fun x : ℕ => x%3) hz
  rw [Nat.mul_mod,hp,image_mod_three] at hm
  have hbound : z%3<3 := Nat.mod_lt z (by omega)
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- The availability of an odd inverse step after a binary reset depends
exactly on reset parity, uniformly over every family member. -/
theorem reset_ternary_eligibility (h q s z : ℕ)
    (hz : 2^s*z=image h q) : (3∣z+1 ↔ Odd s) := by
  constructor
  · intro hd
    have he : ¬Even s := fun hs => reset_even_no_odd_predecessor h q s z hs hz hd
    rw [Nat.even_iff] at he
    exact ⟨s/2,by omega⟩
  · intro hs
    exact reset_odd_has_odd_predecessor h q s z hs hz

theorem image_minimum_return (h q r j : ℕ) (hr : r < q)
    (hreturn : shortcutStep^[j] (image h q) = image h r) :
    2*h ≤ j := by
  have hs := minimum_return_length (2*h+1) (geometricOffset h) q r j
    (geometric_identity h) hr hreturn
  omega

/-- Exact carry identity coupling a binary reset to ternary divisibility.
This holds for every reset exponent, not a computed list of valuations. -/
theorem reset_identity (h q s z : ℕ) (hz : 2^s*z=image h q) :
    8*2^s*(z+1)+1 = 3^(2*h+1)*(8*q+3)+2^(s+3) := by
  have hi := image_identity h q
  have hp : (2:ℕ)^(s+3)=8*2^s := by rw [pow_add]; norm_num; ring
  rw [hp]
  nlinarith

#print axioms affine_data
#print axioms rational_cylinder_return_bound
#print axioms return_requires_wrap
#print axioms minimum_return_length
#print axioms image_minimum_return
#print axioms reset_identity
#print axioms source_to_image
#print axioms image_parity
#print axioms reset_ternary_eligibility
end CollatzConjecture.ProtectedRunReturnAlgebra
