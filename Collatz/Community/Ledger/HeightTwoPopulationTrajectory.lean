import Collatz.Community.Ledger.CommonRankIndependentWall
import Collatz.Community.Ledger.ExactGateReflection
namespace CollatzConjecture.HeightTwoPopulationTrajectory
open Function
open private minimum run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall
set_option maxHeartbeats 2400000
def a (k : ℕ) := 9+11*k
def B (k u : ℕ) := 2^(a k)*u-78
def limit (k : ℕ) := 2^(4*k-4)

private theorem factor (k u j : ℕ) (hj : j ≤ a k) :
    2^(a k)*u=2^j*(2^(a k-j)*u) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hj]

private theorem block (u : ℕ) (pu : 0 < u) :
    shortcutStep^[11] (2048*u-37)=2187*u-37 := by
  rw [show 2048*u-37=2011+2^11*(u-1) by omega,shortcutIterate_add_pow,
    show shortcutStep^[11] 2011=2150 by decide +kernel,show shortcutSlope 11 2011=2187 by decide +kernel]
  omega

private theorem blocks (k u : ℕ) (pu : 0 < u) :
    shortcutStep^[11*k] (2^(11*k)*u-37)=2187^k*u-37 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have p : 0<2^(11*k)*u := by positivity
    have shape : (2:ℕ)^(11*(k+1))*u=2048*(2^(11*k)*u) := by
      rw [show 11*(k+1)=11+11*k by omega,pow_add];ring
    rw [shape,show 11*(k+1)=11*k+11 by omega,iterate_add_apply,block _ p]
    rw [show 2187*(2^(11*k)*u)=2^(11*k)*(2187*u) by ring,ih _ (by omega),pow_succ]
    rw [Nat.mul_assoc]

theorem endpoints (k u : ℕ) (hk : 1 ≤ k) (pu : 0 < u) :
    shortcutStep^[a k] (B k u)+1=3^(11*k+1)*u ∧
    shortcutStep^[a k] (9*B k u-1)+37=3^(7*k+5)*u := by
  constructor
  · let v:=2^(a k-11)*u
    have pos : 0 < v := by dsimp [v];positivity
    have f:=factor k u 11 (by unfold a;omega)
    change 2^(a k)*u=2048*v at f
    have form : B k u=1970+2^11*(v-1) := by unfold B;omega
    have head : shortcutStep^[11] (B k u)=27*v-1 := by
      rw [form,shortcutIterate_add_pow,show shortcutStep^[11] 1970=26 by decide,
        show shortcutSlope 11 1970=27 by decide];omega
    have scale : 27*v=2^(a k-11)*(27*u) := by dsimp [v];ring
    have exp : 11*k+1=(a k-11)+3 := by unfold a;omega
    conv_lhs => rw [show a k=(a k-11)+11 by unfold a;omega,iterate_add_apply,head,scale,run _ _ (by omega)]
    rw [exp,pow_add]
    have positive : 0<(3:ℕ)^(a k-11)*(27*u) := by positivity
    rw [show (3:ℕ)^(a k-11)*3^3*u=3^(a k-11)*(27*u) by ring];omega
  let v:=2^(a k-9)*u
  have pos : 0 < v := by dsimp [v];positivity
  have f:=factor k u 9 (by unfold a;omega)
  change 2^(a k)*u=512*v at f
  have form : 9*B k u-1=3905+2^9*(9*(v-1)) := by unfold B;omega
  have head : shortcutStep^[9] (9*B k u-1)=243*v-37 := by
    rw [form,shortcutIterate_add_pow,show shortcutStep^[9] 3905=206 by decide,
      show shortcutSlope 9 3905=27 by decide];omega
  have scale : 243*v=2^(11*k)*(243*u) := by dsimp [v];rw [show a k-9=11*k by unfold a;omega];ring
  change shortcutStep^[9+11*k] _+37=_
  rw [Nat.add_comm 9 (11*k),iterate_add_apply,head,scale,blocks _ _ (by omega),pow_add (3:ℕ) (7*k) 5,pow_mul]
  have p : 0<(2187:ℕ)^k := by positivity
  change 2187^k*(243*u)-37+37=(2187^k*243)*u
  rw [Nat.mul_assoc];have large:=Nat.mul_le_mul_left (2187^k) (show 37≤243*u by omega)
  have more:=Nat.mul_le_mul_right 37 (show 1≤2187^k by omega)
  omega

private theorem growth (k : ℕ) (hk : 2 ≤ k) : (2:ℕ)^(15*k+5)<3^(11*k+1) := by
  induction k,hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [show 15*(k+1)+5=(15*k+5)+15 by omega,show 11*(k+1)+1=(11*k+1)+11 by omega,
      pow_add (2:ℕ) (15*k+5) 15,pow_add (3:ℕ) (11*k+1) 11]
    exact Nat.mul_lt_mul_of_lt_of_lt ih (by decide)

theorem late (k u h : ℕ) (hk : 2 ≤ k) (pu : 0 < u) (budget : h≤4*k-4) :
    B k u ≤ shortcutStep^[a k+h] (B k u) ∧
    shortcutStep^[a k+h] (9*B k u-1)+1 < shortcutStep^[a k+h] (B k u) := by
  let L:=shortcutStep^[a k] (B k u)
  let U:=shortcutStep^[a k] (9*B k u-1)
  obtain ⟨lo,hi⟩:=endpoints k u (by omega) pu
  change L+1=3^(11*k+1)*u at lo
  change U+37=3^(7*k+5)*u at hi
  have factorL : L+1=3^(4*k-4)*(U+37) := by
    rw [lo,hi,←Nat.mul_assoc,←pow_add,show 4*k-4+(7*k+5)=11*k+1 by omega]
  have scale:=Nat.mul_le_mul_right (U+37) (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) budget)
  have gap : 3^h*(U+37)=3^h*(U+1)+36*3^h := by ring
  have ph : 0<(3:ℕ)^h := by positivity
  have order : 2^h*(shortcutStep^[h] U+1)<2^h*shortcutStep^[h] L :=
    (upper_bound U h).trans_lt ((show 3^h*(U+1) < L by omega).trans_le (minimum L h))
  have grow : 2^h*B k u ≤ L := by
    have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show h+a k≤15*k+5 by unfold a;omega)
    have b:=Nat.mul_le_mul_left (2^h) (Nat.sub_le (2^(a k)*u) 78)
    rw [←Nat.mul_assoc,←pow_add] at b
    have less:=b.trans_lt (Nat.mul_lt_mul_of_pos_right (p.trans_lt (growth k hk)) pu)
    change 2^h*B k u<3^(11*k+1)*u at less
    omega
  rw [Nat.add_comm (a k) h,iterate_add_apply,iterate_add_apply]
  exact ⟨Nat.le_of_mul_le_mul_left (grow.trans (minimum L h)) (Nat.two_pow_pos _),Nat.lt_of_mul_lt_mul_left order⟩

theorem within (k u : ℕ) (hk : 71 ≤ k) (pu : 0 < u) (hu : u ≤ limit k) :
    2^780 < B k u ∧ B k u<2^(15*k+5) ∧ max 768 (B k u).log2 ≤ a k+(4*k-4) := by
  have ex:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 790 ≤ a k by unfold a;omega)
  have first:=Nat.mul_le_mul_left (2^(a k)) (show 1 ≤ u by omega)
  have big : 2^780 < B k u := by unfold B;omega
  have cap:=Nat.mul_le_mul_left (2^(a k)) hu
  unfold limit at cap;rw [←pow_add,show a k+(4*k-4)=15*k+5 by unfold a;omega] at cap
  have upper : B k u<2^(15*k+5) := by unfold B;omega
  have log:=(Nat.log2_lt (by omega : B k u≠0)).mpr upper
  exact ⟨big,upper,by unfold a;omega⟩

theorem wall (k u j : ℕ) (hk : 71 ≤ k) (pu : 0 < u) (hu : u ≤ limit k) (time : j ≤ max 768 (B k u).log2) :
    2 < shortcutStep^[j] (B k u) ∧ B k u≤78*shortcutStep^[j] (B k u) ∧
    shortcutStep^[j] (B k u)≠shortcutStep^[j] (9*B k u-1) := by
  obtain ⟨big,_,bound⟩:=within k u hk pu hu
  by_cases early : j ≤ a k
  · have p:=Nat.mul_le_mul_left (2^(a k)) (show 1 ≤ u by omega)
    have ep:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 8 ≤ a k by unfold a;omega)
    have f : B k u+78=2^(a k)*u := by unfold B;omega
    have floor:=ExactGateReflection.bound (n:=B k u) (d:=78) (j:=j) (by decide)
      (show 2^j ∣ B k u+78 by rw [f];exact (pow_dvd_pow 2 early).trans (dvd_mul_right ..))
    have sep:=(late k u 0 (by omega) pu (by omega)).2
    simp only [Nat.add_zero] at sep
    refine ⟨by omega,floor,?_⟩
    intro joined
    have endEq : shortcutStep^[a k] (B k u)=shortcutStep^[a k] (9*B k u-1) := by
      rw [show a k=(a k-j)+j by omega,iterate_add_apply _ _ _ (B k u),iterate_add_apply _ _ _ (9*B k u-1),joined]
    omega
  let h:=j-a k
  have deep : h≤4*k-4 := by dsimp [h];omega
  have eq : a k+h=j := by dsimp [h];omega
  obtain ⟨floor,sep⟩:=late k u h (by omega) pu deep
  rw [eq] at floor sep
  exact ⟨by omega,by omega,by omega⟩

#print axioms endpoints
#print axioms late
#print axioms within
#print axioms wall
end CollatzConjecture.HeightTwoPopulationTrajectory
