import Collatz.Community.Ledger.SparseReturnUpperEndpoint
import Collatz.Community.Ledger.OriginalParentReturnWords

/-! # A lower bound on the upper clock of a literal return after the signed exit

At the dyadic depth of a parent with B+6=2^d w, the upper arm has completed
a prefix of the signed 11-cycle at −55. Its integer slope gives a computable
number of further ordinary steps during which even repeated halvings keep
the upper above every endpoint of a cheaper child. The full physical clock
is covered uniformly when the cofactor stays bounded and d grows.
-/

namespace CollatzConjecture.OriginalReturnUpperExit

open Function
open OriginalParentReturnWords (orient)
open private mag gain gain_odd gain_add high_block center_bound stays highs shift from
  Collatz.Community.Ledger.OriginalReturnClockBarrier
open private upper_quarter from Collatz.Community.Ledger.SparseReturnUpperEndpoint
local notation "T" => shortcutStep

/-- The slope of the first d signed steps on the upper arm. -/
def slope (d : ℕ) := 2187^(d/11)*
  ([1,3,3,9,27,81,81,81,81,243,729] : List ℕ)[d%11]!

/-- Extra whole halvings covered by the slope at depth d. -/
def reserve (d : ℕ) := (slope d).log2-d

private theorem slope_eq (d : ℕ) : slope d=gain d 55 := by
  let k:=d/11
  let r:=d%11
  have split : d=11*k+r := by dsimp [k,r];omega
  have bound : r<11 := Nat.mod_lt _ (by decide)
  have tail : ([1,3,3,9,27,81,81,81,81,243,729] : List ℕ)[r]! = gain r 55 := by
    interval_cases r <;> decide
  change 2187^k*_ = gain d 55
  conv_rhs => rw [split,gain_add,(high_block k).1,(high_block k).2]
  rw [←tail]

private theorem slope_odd (d : ℕ) : Odd (slope d) := by
  rw [slope_eq];exact gain_odd d 55

private theorem repeated_halving_bound (k x : ℕ) : x≤2^k*T^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have step : x≤2*T x := by
      rw [shortcutStep];split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega
    rw [pow_succ',iterate_succ_apply,Nat.mul_assoc]
    exact step.trans (Nat.mul_le_mul_left 2 (ih (T x)))

/-- The center correction is at most 136. Its sign is recorded exactly. -/
theorem exit_value {B d w : ℕ} (bp : 0<B) (row : B+6=2^d*w) :
    ∃ a≤136, T^[d] (9*B-1)+a=9*slope d*w := by
  have upper : 9*B-1+55=2^d*(9*w) := by rw [show 9*B-1+55=9*(B+6) by omega,row];ring
  refine ⟨mag^[d] 55,center_bound (stays highs (by decide) (a:=55) (by decide) d),?_⟩
  rw [shift upper d le_rfl,Nat.sub_self,pow_zero,Nat.one_mul,slope_eq];ring

/-- After the signed exit, every clock through the slope reserve lies above
the largest upper endpoint 9(B−1)−1 of a strictly smaller positive child. -/
theorem post_exit {B d w k : ℕ} (big : 2≤B) (row : B+6=2^d*w) (late : 0<k)
    (room : k≤reserve d) : 9*B-10<T^[d+k] (9*B-1) := by
  have wp : 0<w := by by_contra! fail;rw [show w=0 by omega,Nat.mul_zero] at row;omega
  obtain ⟨a,cap,val⟩ := exit_value (by omega) row
  have odd := Nat.odd_iff.mp (slope_odd d)
  have amount : 2^(d+k) ≤ slope d := (Nat.le_log2 (by omega : slope d≠0)).mp
    (by unfold reserve at room;omega)
  have even := Nat.even_iff.mp ((by decide : Even (2:ℕ)).pow_of_ne_zero (by omega : d+k≠0))
  have strict : 2^(d+k)+1 ≤ slope d := by omega
  have scaled := Nat.mul_le_mul_right (9*w) strict
  have positive : 2≤2^k := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤k from late)
  have margin := Nat.mul_le_mul_right 64 positive
  have source : 2^(d+k)*(9*w)=2^k*((9*B-10)+64) := by
    rw [show 9*B-10+64=9*(B+6) by omega,row,pow_add];ring
  rw [Nat.add_mul,Nat.one_mul,source,Nat.mul_add] at scaled
  rw [show 9*slope d*w=slope d*(9*w) by ring] at val
  have high : 2^k*(9*B-10)<T^[d] (9*B-1) := by omega
  rw [show d+k=k+d by omega,iterate_add_apply]
  by_contra! fell
  exact high.not_ge ((repeated_halving_bound k _).trans (Nat.mul_le_mul_left _ fell))

/-- The obstruction applies to either endpoint of every smaller admitted
parent, with no condition on its relation to the lower orbit. -/
theorem no_endpoint {B d w c j : ℕ} (big : 491≤B) (row : B+6=2^d*w)
    (cp : 0<c) (smaller : c<B) (admitted : c%9=1) (clock : j≤d+reserve d) :
    T^[j] (9*B-1)≠c ∧ T^[j] (9*B-1)≠9*c-1 := by
  by_cases early : j≤d
  · exact SparseReturnUpperEndpoint.no_forward_endpoint big row cp smaller admitted j early
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show d≤j by omega)
    have bound := post_exit (by omega : 2≤B) row (show 0<k by omega) (by omega)
    omega

/-- Any literal return in either orientation must exceed the stated upper
clock. The lower clock i is unrestricted. -/
theorem literal_clock {B d w c i j : ℕ} (big : 491≤B) (row : B+6=2^d*w)
    (cp : 0<c) (smaller : c<B) (admitted : c%9=1) (rev : Bool)
    (returned : (T^[i] B,T^[j] (9*B-1))=orient rev c (9*c-1)) : d+reserve d<j := by
  by_contra! within
  have miss := no_endpoint big row cp smaller admitted within
  cases rev <;> simp only [orient,Prod.mk.injEq] at returned
  · exact miss.2 returned.2
  · exact miss.1 returned.2

private theorem block_estimate (d : ℕ) : 2^(d+d/121)≤4*slope d := by
  let k:=d/121
  let r:=d%121
  have split : d=121*k+r := by dsimp [k,r];omega
  have cycle := high_block (11*k)
  rw [show 11*(11*k)=121*k by omega] at cycle
  have large : 2^(122*k) ≤ 2187^(11*k) := by
    rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide +kernel) k
  have tail := upper_quarter r
  calc
    2^(d+d/121) = 2^(122*k)*2^r := by rw [←pow_add];congr 1;change d+k=122*k+r;omega
    _ ≤ 2187^(11*k)*(4*gain r 55) := Nat.mul_le_mul large tail
    _ = 4*slope d := by rw [slope_eq,split,gain_add,cycle.1,cycle.2];ring

/-- Every 121 signed steps fund another halving, up to two bits for the
incomplete block. -/
theorem reserve_lower (d : ℕ) : d/121-2≤reserve d := by
  by_cases room : 2≤d/121
  · have h := block_estimate d
    rw [show 2^(d+d/121)=4*2^(d+(d/121-2)) by
      rw [show d+d/121=2+(d+(d/121-2)) by omega,pow_add];rfl] at h
    have pos := Nat.odd_iff.mp (slope_odd d)
    have win := (Nat.le_log2 (by omega : slope d≠0)).mpr
      (Nat.le_of_mul_le_mul_left h (by decide))
    unfold reserve;omega
  · omega

/-- Beyond 48 complete blocks, the excess slope pays even the least
favorable incomplete block without the two-bit subtraction. -/
theorem reserve_whole {d : ℕ} (deep : 5808≤d) : d/121≤reserve d := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le deep
  have lap : mag^[5808] 55=55 := (high_block 528).1
  have first : 4*2^5856≤gain 5808 55 :=
    (by decide +kernel : 4*(2:ℕ)^5856≤2187^528).trans_eq (high_block 528).2.symm
  have tail := block_estimate u
  have join := gain_add 5808 u 55
  rw [lap] at join
  have perm (x y z : ℕ) : x*(y*z)=(y*x)*z := by ring
  have split : (5808+u)+(5808+u)/121=5856+(u+u/121) := by omega
  have enough : 2^((5808+u)+(5808+u)/121) ≤ slope (5808+u) := calc
    _ = 2^5856*2^(u+u/121) := (congrArg (fun n : ℕ => 2^n) split).trans (pow_add 2 5856 _)
    _ ≤ 2^5856*(4*slope u) := Nat.mul_le_mul_left _ tail
    _ = (4*2^5856)*slope u := perm _ _ _
    _ ≤ gain 5808 55*slope u := Nat.mul_le_mul_right _ first
    _ = _ := (congrArg (gain 5808 55 * ·) (slope_eq u)).trans (join.symm.trans (slope_eq _).symm)
  have pos := Nat.odd_iff.mp (slope_odd (5808+u))
  have win := (Nat.le_log2 (by omega : slope (5808+u)≠0)).mpr enough
  unfold reserve;omega

/-- At d≥3, an upper window of d+h clocks covers the physical horizon
exactly when the cofactor is at most 2^h. -/
theorem physical_iff {B d w h : ℕ} (bp : 0<B) (depth : 3≤d) (row : B+6=2^d*w) :
    B.log2+1≤d+h ↔ w≤2^h := by
  have bit : 8≤2^d := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) depth
  constructor
  · intro clock
    have small := (Nat.log2_lt bp.ne').mp (show B.log2<d+h by omega)
    by_contra! large
    have too := Nat.mul_le_mul_left (2^d) (show 2^h+1≤w from large)
    rw [Nat.mul_add,Nat.mul_one,←pow_add,←row] at too
    omega
  · intro cap
    have le := Nat.mul_le_mul_left (2^d) cap
    rw [←row,←pow_add] at le
    have := (Nat.log2_lt bp.ne').mpr (show B<2^(d+h) by omega)
    omega

/-- A whole physical window is covered whenever the cofactor fits in the
extra halving reserve. -/
theorem physical_horizon {B d w h : ℕ} (bp : 0<B) (row : B+6=2^d*w)
    (cap : w≤2^h) (room : h≤reserve d) : B.log2+1≤d+reserve d := by
  have cap' := Nat.mul_le_mul_left (2^d) cap
  rw [←row,←pow_add] at cap'
  have bound := (Nat.log2_lt bp.ne').mpr (show B<2^(d+h) by omega)
  omega

/-- A literal return must occur after the full physical upper window
whenever its cofactor fits the computed reserve. -/
theorem literal_after_physical {B d w c i j : ℕ} (big : 491≤B) (row : B+6=2^d*w)
    (cofactor : w≤2^(reserve d)) (cp : 0<c) (smaller : c<B) (admitted : c%9=1) (rev : Bool)
    (returned : (T^[i] B,T^[j] (9*B-1))=orient rev c (9*c-1)) : B.log2+1<j :=
  (physical_horizon (by omega) row cofactor le_rfl).trans_lt
    (literal_clock big row cp smaller admitted rev returned)

/-- Uniform in all w≤W, with an explicit sufficient threshold on d. -/
theorem bounded_cofactors {W B d w c j : ℕ} (row : B+6=2^d*w)
    (cofactor : w≤W) (deep : 121*(W.size+2)≤d) (cp : 0<c) (smaller : c<B)
    (admitted : c%9=1) (clock : j≤B.log2+1) :
    T^[j] (9*B-1)≠c ∧ T^[j] (9*B-1)≠9*c-1 := by
  have wp : 0<w := by by_contra! fail;rw [show w=0 by omega,Nat.mul_zero] at row;omega
  have big : 491≤B := by
    have bits := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 9≤d by omega)
    change 512≤2^d at bits
    have lower := Nat.le_mul_of_pos_right (2^d) wp
    omega
  have cap : w≤2^W.size := cofactor.trans (Nat.size_le.mp (le_refl W.size)).le
  have room := reserve_lower d
  exact no_endpoint big row cp smaller admitted
    (clock.trans (physical_horizon (by omega) row cap (by omega)))

end CollatzConjecture.OriginalReturnUpperExit
