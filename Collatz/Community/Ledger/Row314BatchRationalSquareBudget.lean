import Collatz.Community.Ledger.Row314BatchRationalDiscount

namespace CollatzConjecture.Row314BatchRationalSquareBudget

open Row314BatchShieldCrossed (cost)
open Row314BatchRationalDiscount (cap)
open private lift_residue from Collatz.Community.Ledger.Row314BatchRationalPhase

set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048

/-- All positive slopes congruent to 2^M modulo the odd denominator give
    integral nonnegative coordinates at one common displacement. -/
theorem coordinates {d : ℤ} (positive : 0<d) (odd : d%2=1) (k : ℤ) (M : ℕ) :
    ∃ w : ℤ, ∃ u : ℕ → ℕ, ∀ l : ℕ, 0<l → d ∣ (2:ℤ)^M-(l:ℤ) →
      d*(u l:ℤ)=k+(l:ℤ)*w := by
  obtain ⟨b,v,hb⟩ := lift_residue d k odd M
  let n : ℤ := max 1 (max (1-v) (1-k-v))
  have n0 : 0≤n := (by decide : (0:ℤ)≤1).trans (le_max_left ..)
  have nv : 1-v≤n := (le_max_left ..).trans (le_max_right ..)
  have nk : 1-k-v≤n := (le_max_right ..).trans (le_max_right ..)
  have dn : n≤d*n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by omega : 1≤d) n0
  let w := v+d*n
  have wp : 0<w := by dsimp only [w]; omega
  have kp : 0≤k+w := by dsimp only [w]; omega
  refine ⟨w,fun l => ((k+(l:ℤ)*w)/d).toNat,?_⟩
  intro l hl congruence
  obtain ⟨e,he⟩ := congruence
  have integer : d ∣ k+(l:ℤ)*w := by
    refine ⟨(b:ℤ)-e*v+(l:ℤ)*n,?_⟩
    dsimp only [w]
    linear_combination -hb - v*he
  have lower : w≤(l:ℤ)*w := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℤ)≤l by omega) wp.le
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) positive.le)]
  exact Int.mul_ediv_cancel' integer

/-- Every coordinate built at displacement w gives a full physical ray as
    the common displacement increases by multiples of the denominator. -/
theorem point {d k w : ℤ} {l a s v : ℕ} (atZero : d*(v:ℤ)=k+(l:ℤ)*w) (z : ℕ) :
    d*((a+s*(v+l*z):ℕ):ℤ) =
      d*(a:ℤ)+(s:ℤ)*k+(l:ℤ)*((s:ℤ)*(w+d*(z:ℤ))) := by
  push_cast
  linear_combination (s:ℤ)*atZero

theorem cheaper {a s u v head l t : ℕ} (exactPhase : ∀ x, (a+s*x)%576=82) (step : 0<s)
    (slope : cap*l<head) (headroom : cap*(a+s*v)<t) (extra : ℕ → Prop) :
    cost extra (a+s*(v+l*t))<cost extra (a+s*(u+head*t)) := by
  have diff : cap*(s*l)<s*head := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left slope step
  have budget := Nat.mul_le_mul_right t (show cap*(s*l)+1 ≤ s*head from diff)
  rw [Nat.add_mul,Nat.one_mul] at budget
  apply ((Row314BatchRationalDiscount.upper_price extra (exactPhase _)).trans_lt _).trans_le
    (Row314BatchMixedPrice.physical extra (exactPhase _))
  calc
    cap*(a+s*(v+l*t)) = cap*(a+s*v)+(cap*(s*l))*t := by ring
    _ < t+(cap*(s*l))*t := Nat.add_lt_add_right headroom _
    _ ≤ a+s*(u+head*t) := by rw [Nat.mul_add,←Nat.mul_assoc s head t]; omega

/-- Each individual contraction and their product can be represented at
    the same odd denominator. -/
theorem divisors {d : ℤ} {H p o r s : ℕ}
    (left : d∣(2:ℤ)^p-3^o) (right : d∣(2:ℤ)^r-3^s) :
    (d ∣ (2:ℤ)^(H+p+r)-(2^(H+r)*3^o:ℕ)) ∧
    (d ∣ (2:ℤ)^(H+p+r)-(2^(H+p)*3^s:ℕ)) ∧
    (d ∣ (2:ℤ)^(H+p+r)-(2^H*3^(o+s):ℕ)) := by
  obtain ⟨i,hi⟩ := left
  obtain ⟨j,hj⟩ := right
  push_cast
  simp only [pow_add]
  exact ⟨⟨2^H*2^r*i,by linear_combination 2^H*2^r*hi⟩,
    ⟨2^H*2^p*j,by linear_combination 2^H*2^p*hj⟩,
    ⟨2^H*(2^r*i+3^o*j),by linear_combination 2^H*2^r*hi+2^H*3^o*hj⟩⟩

theorem margins {H p o r s : ℕ} (left : cap*3^o<2^p) (right : cap*3^s<2^r) :
    cap*(2^(H+r)*3^o)<2^(H+p+r) ∧ cap*(2^(H+p)*3^s)<2^(H+p+r) ∧
      cap*(2^H*3^(o+s))<2^(H+p+r) := by
  have slim : 3^s<2^r := (Nat.le_mul_of_pos_left _ (by decide : 0<cap)).trans_lt right
  have prod := Nat.mul_lt_mul_of_pos_right left (show 0<3^s by positivity)
  have outer := Nat.mul_lt_mul_of_pos_left slim (Nat.two_pow_pos p)
  constructor
  · simpa only [pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_lt_mul_of_pos_left left (Nat.two_pow_pos (H+r))
  constructor
  · simpa only [pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_lt_mul_of_pos_left right (Nat.two_pow_pos (H+p))
  · simpa only [pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_lt_mul_of_pos_left (prod.trans outer) (Nat.two_pow_pos H)

#print axioms coordinates
#print axioms cheaper
#print axioms divisors
#print axioms margins
end CollatzConjecture.Row314BatchRationalSquareBudget
