import Collatz.Community.Ledger.AlternatingSiblingSharpCriterion

/-!
A composite alternating visitor for original targets N=9v in the sector
N=18 mod27.  The accepted C8 alternating prefix is followed by the new
symbolic tail O² E³ O E² from 128v+3 to T(9v).  All original inverse-word
authors retain credit; the transport is reused through the frozen
AlternatingSiblingDonors core.  Every depth and cofactor is a natural
parameter.  No residue catalogue, convergence base, F71 or table premise.
-/
namespace CollatzConjecture.CompositeAlternatingTail
open Function ProtectedRunReturnAlgebra AlternatingSiblingDonors
set_option autoImplicit false
set_option maxHeartbeats 300000

theorem tail_transport (v : ℕ) (odd : Odd v) :
    shortcutStep^[8] (128*v+3) = shortcutStep (9*v) := by
  let b := 36*v+1
  have pair : shortcutStep^[2] (128*v+3) = 8*b := by
    have h := BalancedAlternatingDonors.all_odd_prefix 2 (32*v+1) (by omega)
    have input : (2:ℕ)^2*(32*v+1)-1 = 128*v+3 := by norm_num; omega
    have output : (3:ℕ)^2*(32*v+1)-1 = 8*b := by dsimp [b]; norm_num; omega
    simpa only [input, output] using h
  have half (x : ℕ) : shortcutStep (2*x) = x := by
    have h := two_mul_step (2*x)
    have even : Even (2*x) := by rw [Nat.even_iff]; omega
    rw [ite_eq_left even] at h
    omega
  have three : shortcutStep^[3] (8*b) = b := by
    change shortcutStep (shortcutStep (shortcutStep (8*b))) = b
    rw [show 8*b=2*(4*b) by ring, half,
      show 4*b=2*(2*b) by ring, half, half]
  have five : shortcutStep^[5] (128*v+3) = b := by
    rw [show 5=3+2 by decide, iterate_add_apply, pair, three]
  have targetOdd : Odd (9*v) := (by decide : Odd (9:ℕ)).mul odd
  rw [show 8=3+5 by decide, iterate_add_apply, five]
  simpa only [b, show 36*v+1=4*(9*v)+1 by ring] using
    sibling_to_target_step (9*v) targetOdd

theorem twice_prefix_bound (a : ℕ) (ha : 4 ≤ a) :
    (2:ℕ)^(a+2) ≤ 3^a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ (2:ℕ) (a+2), pow_succ (3:ℕ) a]
    omega

private theorem four_power (s : ℕ) : (4:ℕ)^s = 2^(2*s) := by
  calc
    _ = ((2:ℕ)^2)^s := by norm_num
    _ = _ := by rw [pow_mul]

/-- Eliminate the intermediate alternating cofactor without dropping its
additive terms. -/
theorem scaled_balance (a s u v w : ℕ)
    (shape : 1+3^(s+1)*u = 128*v+3)
    (balance : 3^a*w = 1+2*4^s*u) :
    3^(a+s+1)*w = 2^(2*s+8)*v+3^(s+1)+4^(s+1) := by
  have shifted : 3^(s+1)*u = 128*v+2 := by omega
  have product : (3:ℕ)^a*3^(s+1) = 3^(a+s+1) := by
    rw [←pow_add, Nat.add_assoc]
  have coefficient : 2*4^s*128 = (2:ℕ)^(2*s+8) := by
    rw [four_power, pow_add]
    norm_num
    ring
  calc
    _ = 3^(s+1)*(3^a*w) := by rw [←product]; ring
    _ = 3^(s+1)*(1+2*4^s*u) := by rw [balance]
    _ = 2*4^s*(3^(s+1)*u)+3^(s+1) := by ring
    _ = 2*4^s*(128*v+2)+3^(s+1) := by rw [shifted]
    _ = (2*4^s*128)*v+3^(s+1)+4^(s+1) := by rw [pow_succ (4:ℕ) s]; ring
    _ = _ := by rw [coefficient]

/-- P(m+1)=Qv+C, where C includes both exact intercept terms. -/
theorem multiplied_balance (a s u v w : ℕ)
    (shape : 1+3^(s+1)*u = 128*v+3)
    (balance : 3^a*w = 1+2*4^s*u) :
    3^(a+s+1)*(2^(a+1)*w) =
      2^(a+2*s+9)*v+2^(a+1)*3^(s+1)+2^(a+2*s+3) := by
  have hb := scaled_balance a s u v w shape balance
  have coefficient : (2:ℕ)^(a+1)*2^(2*s+8) = 2^(a+2*s+9) := by
    rw [←pow_add]
    congr 1 <;> omega
  have intercept : (2:ℕ)^(a+1)*4^(s+1) = 2^(a+2*s+3) := by
    rw [four_power, ←pow_add]
    congr 1 <;> omega
  calc
    _ = 2^(a+1)*(3^(a+s+1)*w) := by ring
    _ = 2^(a+1)*(2^(2*s+8)*v+3^(s+1)+4^(s+1)) := by rw [hb]
    _ = (2^(a+1)*2^(2*s+8))*v+
        2^(a+1)*3^(s+1)+2^(a+1)*4^(s+1) := by ring
    _ = _ := by rw [coefficient, intercept]

theorem composite_smaller (a s u v w : ℕ) (ha : 4 ≤ a)
    (hv : 0 < v) (hw : 0 < w)
    (shape : 1+3^(s+1)*u = 128*v+3)
    (balance : 3^a*w = 1+2*4^s*u)
    (height : 2^(a+2*s+9) < 3^(a+s+3)) :
    0 < 2^(a+1)*w-1 ∧ 2^(a+1)*w-1 < 9*v := by
  have exactBalance := multiplied_balance a s u v w shape balance
  have product : (3:ℕ)^a*3^(s+1) = 3^(a+s+1) := by
    rw [←pow_add, Nat.add_assoc]
  have larger : (3:ℕ)^(a+s+3) = 9*3^(a+s+1) := by
    rw [show a+s+3=(a+s+1)+2 by omega, pow_add]
    norm_num
    ring
  have leading : 2^(a+2*s+9) < 9*3^(a+s+1) := by
    rw [←larger]
    exact height
  have twiceFirst : 2*(2^(a+1)*3^(s+1)) ≤ (3:ℕ)^(a+s+1) := by
    calc
      _ = 2^(a+2)*3^(s+1) := by rw [pow_succ (2:ℕ) (a+1)]; ring
      _ ≤ 3^a*3^(s+1) := Nat.mul_le_mul_right _ (twice_prefix_bound a ha)
      _ = _ := product
  have quotient : (2:ℕ)^(a+2*s+9) = 64*2^(a+2*s+3) := by
    rw [show a+2*s+9=(a+2*s+3)+6 by omega, pow_add]
    norm_num
    ring
  have positivePrice : 0 < (3:ℕ)^(a+s+1) := by positivity
  have twiceSecond : 2*2^(a+2*s+3) < (3:ℕ)^(a+s+1) := by omega
  have intercept : 2^(a+1)*3^(s+1)+2^(a+2*s+3) < (3:ℕ)^(a+s+1) := by omega
  have scaled := Nat.mul_lt_mul_of_pos_right leading hv
  have paid : 3^(a+s+1)*(2^(a+1)*w) < 3^(a+s+1)*(9*v+1) := by
    linarith only [exactBalance, intercept, scaled]
  have small : 2^(a+1)*w < 9*v+1 := Nat.lt_of_mul_lt_mul_left paid
  have powPositive : 0 < (2:ℕ)^a := by positivity
  have positive : 2 ≤ 2^(a+1)*w := by
    rw [pow_succ]
    nlinarith only [powPositive, hw]
  constructor <;> omega

/-- All parameters remain independent; the visitor is below ORIGINAL9v. -/
theorem composite_family (a s u v w : ℕ) (ha : 4 ≤ a)
    (hv : 0 < v) (odd : Odd v) (hw : 0 < w)
    (shape : 1+3^(s+1)*u = 128*v+3)
    (balance : 3^a*w = 1+2*4^s*u)
    (height : 2^(a+2*s+9) < 3^(a+s+3)) :
    0 < 2^(a+1)*w-1 ∧ 2^(a+1)*w-1 < 9*v ∧
      shortcutStep^[a+2*s+10] (2^(a+1)*w-1) = shortcutStep (9*v) := by
  obtain ⟨positive, smaller⟩ := composite_smaller a s u v w ha hv hw shape balance height
  refine ⟨positive, smaller, ?_⟩
  have visit := visitor_transport a s u w hw balance
  rw [shape] at visit
  rw [show a+2*s+10=8+(a+2*s+2) by omega, iterate_add_apply, visit]
  exact tail_transport v odd

theorem composite_meetsSmaller (a s u v w : ℕ) (ha : 4 ≤ a)
    (hv : 0 < v) (odd : Odd v) (hw : 0 < w)
    (shape : 1+3^(s+1)*u = 128*v+3)
    (balance : 3^a*w = 1+2*4^s*u)
    (height : 2^(a+2*s+9) < 3^(a+s+3)) : MeetsSmaller (9*v) := by
  obtain ⟨positive, smaller, meet⟩ := composite_family a s u v w ha hv odd hw shape balance height
  obtain ⟨i, target⟩ := exists_collatzIterate_eq_shortcutIterate 1 (9*v)
  obtain ⟨j, visitor⟩ := exists_collatzIterate_eq_shortcutIterate (a+2*s+10) (2^(a+1)*w-1)
  exact ⟨2^(a+1)*w-1, i, j, positive, smaller,
    target.trans (meet.symm.trans visitor.symm)⟩

/-- An unbounded diagonal of actual funded composite words. -/
theorem strip_height (s : ℕ) : (2:ℕ)^(3*s+17) < 3^(2*s+11) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [show 3*(s+1)+17=(3*s+17)+3 by omega,
      show 2*(s+1)+11=(2*s+11)+2 by omega,
      pow_add (2:ℕ) (3*s+17) 3, pow_add (3:ℕ) (2*s+11) 2]
    norm_num only [show (2:ℕ)^3=8 by norm_num, show (3:ℕ)^2=9 by norm_num]
    have positive : 0 < (3:ℕ)^(2*s+11) := by positivity
    nlinarith

theorem strip_family (s u v w : ℕ) (hv : 0 < v) (odd : Odd v) (hw : 0 < w)
    (shape : 1+3^(s+1)*u = 128*v+3)
    (balance : 3^(s+8)*w = 1+2*4^s*u) :
    0 < 2^(s+9)*w-1 ∧ 2^(s+9)*w-1 < 9*v ∧
      shortcutStep^[3*s+18] (2^(s+9)*w-1) = shortcutStep (9*v) := by
  have height : (2:ℕ)^((s+8)+2*s+9) < 3^((s+8)+s+3) := by
    convert strip_height s using 1 <;> congr 1 <;> omega
  have h := composite_family (s+8) s u v w (by omega) hv odd hw shape balance height
  simpa only [show (s+8)+1=s+9 by omega, show (s+8)+2*s+10=3*s+18 by omega] using h

theorem strip_meetsSmaller (s u v w : ℕ) (hv : 0 < v) (odd : Odd v) (hw : 0 < w)
    (shape : 1+3^(s+1)*u = 128*v+3)
    (balance : 3^(s+8)*w = 1+2*4^s*u) : MeetsSmaller (9*v) := by
  apply composite_meetsSmaller (s+8) s u v w (by omega) hv odd hw shape balance
  convert strip_height s using 1 <;> congr 1 <;> omega

/-- The shape places the entire family in the previously failed sector. -/
theorem target_sector (s u v : ℕ) (shape : 1+3^(s+1)*u = 128*v+3) :
    v%3=2 ∧ (9*v)%27=18 := by
  have shifted : 3^(s+1)*u=128*v+2 := by omega
  have triple : 3*(3^s*u)=128*v+2 := by
    rw [pow_succ] at shifted
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using shifted
  constructor <;> omega

theorem zero_depth_family (v w : ℕ) (hv : 0 < v) (odd : Odd v) (hw : 0 < w)
    (balance : 3^9*w = 256*v+7) :
    0 < 512*w-1 ∧ 512*w-1 < 9*v ∧
      shortcutStep^[18] (512*w-1) = shortcutStep (9*v) := by
  let u := (128*v+2)/3
  have shape : 1+3^(0+1)*u=128*v+3 := by
    dsimp [u]
    norm_num at balance ⊢
    omega
  have hb : 3^8*w=1+2*4^0*u := by
    dsimp [u]
    norm_num at balance ⊢
    omega
  have h := composite_family 8 0 u v w (by decide) hv odd hw shape hb (by norm_num)
  simpa only [show (2:ℕ)^(8+1)=512 by decide,
    show 8+2*0+10=18 by decide] using h

theorem zero_depth_meetsSmaller (v w : ℕ) (hv : 0 < v) (odd : Odd v) (hw : 0 < w)
    (balance : 3^9*w = 256*v+7) : MeetsSmaller (9*v) := by
  obtain ⟨positive, smaller, meet⟩ := zero_depth_family v w hv odd hw balance
  obtain ⟨i, target⟩ := exists_collatzIterate_eq_shortcutIterate 1 (9*v)
  obtain ⟨j, visitor⟩ := exists_collatzIterate_eq_shortcutIterate 18 (512*w-1)
  exact ⟨512*w-1, i, j, positive, smaller, target.trans (meet.symm.trans visitor.symm)⟩

theorem family_97569 (t : ℕ) :
    0 < 72191+262144*t ∧ 72191+262144*t < 97569+354294*t ∧
      shortcutStep^[18] (72191+262144*t) = shortcutStep (97569+354294*t) := by
  have odd : Odd (10841+39366*t) := ⟨5420+19683*t, by omega⟩
  have h := zero_depth_family (10841+39366*t) (141+512*t)
    (by omega) odd (by omega) (by norm_num; ring)
  have visitor : 512*(141+512*t)-1=72191+262144*t := by omega
  have source : 9*(10841+39366*t)=97569+354294*t := by ring
  simpa only [visitor, source] using h

theorem family_97569_meetsSmaller (t : ℕ) : MeetsSmaller (97569+354294*t) := by
  have odd : Odd (10841+39366*t) := ⟨5420+19683*t, by omega⟩
  have h := zero_depth_meetsSmaller (10841+39366*t) (141+512*t)
    (by omega) odd (by omega) (by norm_num; ring)
  have source : 9*(10841+39366*t)=97569+354294*t := by ring
  simpa only [source] using h

/-- The even protected-cofactor client; no upper bound on its cofactor. -/
theorem protected_even_140984 (j : ℕ) :
    MeetsSmaller (562949953421312*(140984+354294*j)+211106232532991) := by
  have source : 97569+354294*(224014934882845+562949953421312*j) =
      562949953421312*(140984+354294*j)+211106232532991 := by ring
  rw [←source]
  exact family_97569_meetsSmaller _

/-- The sharper depth-one case uses a=8 rather than the diagonal's a=9. -/
theorem one_depth_family (v w : ℕ) (hv : 0 < v) (odd : Odd v) (hw : 0 < w)
    (balance : 3^10*w = 1024*v+25) :
    0 < 512*w-1 ∧ 512*w-1 < 9*v ∧
      shortcutStep^[20] (512*w-1) = shortcutStep (9*v) := by
  let u := (128*v+2)/9
  have shape : 1+3^(1+1)*u=128*v+3 := by
    dsimp [u]
    norm_num at balance ⊢
    omega
  have hb : 3^8*w=1+2*4^1*u := by
    have shifted : 9*u=128*v+2 := by
      have hshape := shape
      norm_num only [show (3:ℕ)^(1+1)=9 by decide] at hshape
      omega
    have scalar : 59049*w=1024*v+25 := by
      simpa only [show (3:ℕ)^10=59049 by decide] using balance
    change 6561*w=1+8*u
    linarith only [scalar, shifted]
  have h := composite_family 8 1 u v w (by decide) hv odd hw shape hb (by norm_num)
  simpa only [show (2:ℕ)^(8+1)=512 by decide,
    show 8+2*1+10=20 by decide] using h

theorem one_depth_meetsSmaller (v w : ℕ) (hv : 0 < v) (odd : Odd v) (hw : 0 < w)
    (balance : 3^10*w = 1024*v+25) : MeetsSmaller (9*v) := by
  obtain ⟨positive, smaller, meet⟩ := one_depth_family v w hv odd hw balance
  obtain ⟨i, target⟩ := exists_collatzIterate_eq_shortcutIterate 1 (9*v)
  obtain ⟨j, visitor⟩ := exists_collatzIterate_eq_shortcutIterate 20 (512*w-1)
  exact ⟨512*w-1, i, j, positive, smaller, target.trans (meet.symm.trans visitor.symm)⟩

theorem family_1055097 (t : ℕ) :
    0 < 1040895+1048576*t ∧ 1040895+1048576*t < 1055097+1062882*t ∧
      shortcutStep^[20] (1040895+1048576*t) = shortcutStep (1055097+1062882*t) := by
  have odd : Odd (117233+118098*t) := ⟨58616+59049*t, by omega⟩
  have h := one_depth_family (117233+118098*t) (2033+2048*t)
    (by omega) odd (by omega) (by norm_num; ring)
  have visitor : 512*(2033+2048*t)-1=1040895+1048576*t := by omega
  have source : 9*(117233+118098*t)=1055097+1062882*t := by ring
  simpa only [visitor, source] using h

theorem family_1055097_meetsSmaller (t : ℕ) : MeetsSmaller (1055097+1062882*t) := by
  have odd : Odd (117233+118098*t) := ⟨58616+59049*t, by omega⟩
  have h := one_depth_meetsSmaller (117233+118098*t) (2033+2048*t)
    (by omega) odd (by omega) (by norm_num; ring)
  have source : 9*(117233+118098*t)=1055097+1062882*t := by ring
  simpa only [source] using h

theorem protected_even_45782 (j : ℕ) :
    MeetsSmaller (562949953421312*(45782+1062882*j)+211106232532991) := by
  have source : 1055097+1062882*(24248398104179+562949953421312*j) =
      562949953421312*(45782+1062882*j)+211106232532991 := by ring
  rw [←source]
  exact family_1055097_meetsSmaller _

#print axioms tail_transport
#print axioms twice_prefix_bound
#print axioms scaled_balance
#print axioms multiplied_balance
#print axioms composite_smaller
#print axioms composite_family
#print axioms composite_meetsSmaller
#print axioms strip_height
#print axioms strip_family
#print axioms strip_meetsSmaller
#print axioms target_sector
#print axioms zero_depth_family
#print axioms zero_depth_meetsSmaller
#print axioms family_97569
#print axioms family_97569_meetsSmaller
#print axioms protected_even_140984
#print axioms one_depth_family
#print axioms one_depth_meetsSmaller
#print axioms family_1055097
#print axioms family_1055097_meetsSmaller
#print axioms protected_even_45782
end CollatzConjecture.CompositeAlternatingTail
