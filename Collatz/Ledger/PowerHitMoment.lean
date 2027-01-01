import Collatz.Ledger.PowerHarmonic

/-!
# An elementary moment for failure to reach a small relative height

Assign 229 to each even step and 237 to each odd step. Above 2048 a
pointwise inequality relates height to the 32nd power of the weight.
The exact block sum of k-step weights is 466^k.
-/
namespace CollatzConjecture.PowerHitMoment
open Finset Function
open PowerBoundaryQuartet (mark)
set_option maxRecDepth 68000
set_option maxHeartbeats 52000000
set_option exponentiation.threshold 10000

def cost (x : ℕ) : ℕ := if Even x then 229 else 237
def weight : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,x => cost x * weight k (shortcutStep x)

def D : ℕ := 2*229^32
def A : ℕ := 2^160
def U : ℕ := 2*466^160
def V : ℕ := D^5

def Quick (C n : ℕ) :=
  ∃ i y, shortcutStep^[i] n=y ∧ 0 < y ∧ C*y ≤ n ∧ (C*y)^5 ≤ n^4 ∧ 2^i ≤ A*n

theorem pair (k x v : ℕ) (odd : v%2=1) :
    weight (k+1) x + weight (k+1) (x+2^k*v) = 466*weight k x := by
  induction k generalizing x v with
  | zero =>
    simp only [weight,pow_zero,one_mul,mul_one,cost,Nat.even_iff]
    split_ifs <;> omega
  | succ k ih =>
    have e : 2^(k+1)*v=2*(2^k*v) := by rw [pow_succ',Nat.mul_assoc]
    have h : cost (x+2^(k+1)*v)=cost x := by
      rw [e]
      simp only [cost,Nat.even_iff]
      split_ifs <;> omega
    change cost x * weight (k+1) (shortcutStep x) +
      cost (x+2^(k+1)*v)*weight (k+1) (shortcutStep (x+2^(k+1)*v)) =
      466*(cost x*weight k (shortcutStep x))
    rw [h,←Nat.mul_add,Nat.mul_left_comm 466]
    by_cases a : Even x
    · have q : shortcutStep (x+2^(k+1)*v)=shortcutStep x+2^k*v := by
        rw [e]
        simp only [shortcutStep,Nat.even_iff]
        rw [Nat.even_iff] at a
        split_ifs <;> omega
      rw [q,ih _ _ odd]
    have q : shortcutStep (x+2^(k+1)*v)=shortcutStep x+2^k*(3*v) := by
      rw [e,show 2^k*(3*v)=3*(2^k*v) by ring]
      simp only [shortcutStep,Nat.even_iff]
      rw [Nat.even_iff] at a
      split_ifs <;> omega
    rw [q,ih _ _ (by omega)]

theorem total (k : ℕ) : ∑ i ∈ range (2^k), weight k i = 466^k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [show 2^(k+1)=2^k+2^k by rw [pow_succ];omega, sum_range_add,←sum_add_distrib]
    simp_rw [show ∀ i, weight (k+1) i+weight (k+1) (2^k+i)=466*weight k i by
      intro i
      simpa [Nat.add_comm] using pair k i 1 (by decide)]
    rw [←mul_sum,ih,pow_succ']

theorem bound (y : ℕ) (hy : 2048≤y) :
    D*shortcutStep y ≤ cost y ^ 32 * y := by
  have z : (3*229^32)*2048+229^32≤(237:ℕ)^32*2048 := by decide +kernel
  have p : 3*(229:ℕ)^32 ≤ 237^32 := by decide +kernel
  unfold shortcutStep cost D
  split
  · have h : 2*(y/2)≤y := by omega
    calc
      _ = 229^32*(2*(y/2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  have h : 2*((3*y+1)/2) ≤ 3*y+1 := by omega
  calc
    _ = 229^32*(2*((3*y+1)/2)) := by ring
    _ ≤ 229^32*(3*y+1) := Nat.mul_le_mul_left _ h
    _ = (3*229^32*2048+229^32)+3*229^32*(y-2048) := by
      have d : 2048+(y-2048)=y := by omega
      calc
        _ = 229^32*(3*(2048+(y-2048))+1) := by rw [d]
        _ = _ := by ring
    _ ≤ 237^32*2048+237^32*(y-2048) :=
      Nat.add_le_add z (Nat.mul_le_mul_right _ p)
    _ = _ := by rw [←Nat.mul_add,show 2048+(y-2048)=y by omega]

theorem path (k x : ℕ) (high : ∀ i, i<k → 2048 ≤ shortcutStep^[i] x) :
    D^k*shortcutStep^[k] x ≤ weight k x ^ 32*x := by
  induction k generalizing x with
  | zero => simp [weight]
  | succ k ih =>
    have a : 2048≤x := high 0 (by omega)
    have b:=ih (shortcutStep x) (fun i h => by
      rw [←iterate_succ_apply]
      exact high _ (by omega))
    rw [iterate_succ_apply,weight,pow_succ']
    calc
      _ = D*(D^k*shortcutStep^[k] (shortcutStep x)) := by ring
      _ ≤ D*(weight k (shortcutStep x)^32 * shortcutStep x) := Nat.mul_le_mul_left _ b
      _ = weight k (shortcutStep x)^32 * (D*shortcutStep x) := by ring
      _ ≤ weight k (shortcutStep x)^32 * (cost x^32*x) := Nat.mul_le_mul_left _ (bound x a)
      _ = _ := by ring

theorem prices : 2^32*V ≤ U ∧ U < A*V := by decide +kernel

theorem pos {n : ℕ} (h : 0<n) (j : ℕ) : 0 < shortcutStep^[j] n := by
  obtain ⟨i,e⟩:=exists_collatzIterate_eq_shortcutIterate j n
  exact e ▸ iterate_collatzStep_pos h i

variable {C n j : ℕ}

theorem catch_clock (p : 0<n) (roof : n≤A^j) (clk : A^j ≤ A*n)
    (i : ℕ) (ri : i≤160*j) (h : C*2^(32*j)*shortcutStep^[i] n ≤ n) :
    Quick C n := by
  let y:=shortcutStep^[i] n
  have e : A^j=2^(160*j) := by unfold A;rw [pow_mul]
  have b : 2^(32*j)*(C*y) ≤ n := by
    rw [show 2^(32*j)*(C*y)=C*2^(32*j)*y by ring]
    exact h
  have w : C*y≤n := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans b
  refine ⟨i,y,rfl,pos p _,w,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ p
    calc
      _ ≤ (C*y)^5 * A^j := Nat.mul_le_mul_left _ roof
      _ = (2^(32*j)*(C*y))^5 := by
        rw [e,mul_pow (2^(32*j)) (C*y),←pow_mul,show 32*j*5=160*j by omega,Nat.mul_comm]
      _ ≤ n^5 := Nat.pow_le_pow_left b _
      _ = n^4*n := pow_succ n 4
  rw [e] at clk
  exact (Nat.pow_le_pow_right (by decide) ri).trans clk

theorem large (lo : A^j ≤ A*n) (hi : n≤A^j) (cut : 2048*C*2^(32*j) ≤ n)
    (p : 0<n) (bad : ¬Quick C n) :
    V^j < C*2^j*weight (160*j) n := by
  have late (i : ℕ) (h : i≤160*j) : n < C*2^(32*j)*shortcutStep^[i] n :=
    lt_of_not_ge (fun g => bad (catch_clock p hi lo i h g))
  have high (i : ℕ) (h : i<160*j) : 2048 ≤ shortcutStep^[i] n := by
    by_contra! e
    have z : C*2^(32*j)*shortcutStep^[i] n ≤ n := by
      calc
        _ ≤ C*2^(32*j)*2048 := Nat.mul_le_mul_left _ e.le
        _ = 2048*C*2^(32*j) := by ring
        _ ≤ _ := cut
    exact (not_le.mpr (late i h.le)) z
  have g:=path (160*j) n high
  have d : 0<D := by decide
  have w : (V^j)^32=D^(160*j) := by
    unfold V
    rw [←pow_mul,←pow_mul,show 5*(j*32)=160*j by omega]
  have z : (V^j)^32*n < (C*2^j*weight (160*j) n)^32*n := by
    calc
      _ < (V^j)^32*(C*2^(32*j)*shortcutStep^[160*j] n) :=
        Nat.mul_lt_mul_of_pos_left (late _ le_rfl) (by rw [w];exact pow_pos d _)
      _ = C*2^(32*j)*(D^(160*j)*shortcutStep^[160*j] n) := by rw [w];ring
      _ ≤ C*2^(32*j)*(weight (160*j) n ^32*n) := Nat.mul_le_mul_left _ g
      _ ≤ C^32*2^(32*j)*(weight (160*j) n ^32*n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
      _ = _ := by
        rw [mul_pow (C*2^j),mul_pow C,←pow_mul 2,show j*32=32*j by omega]
        ring
  by_contra! bad
  exact (not_le.mpr z) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bad 32))

theorem limited (s : Finset ℕ) (k : ℕ) :
    ∑ i ∈ s, (if i<k then 1 else 0 : ℕ) ≤ k := by
  have e : s.filter (fun i => i<k) ⊆ range k :=
    fun i h => mem_range.mpr (mem_filter.mp h).2
  rw [sum_boole,Nat.cast_id]
  exact (card_le_card e).trans_eq (card_range k)

theorem count (C j : ℕ) :
    V^(j+1) * ∑ i ∈ Ico (A^j) (A^(j+1)), mark (¬Quick C i) ≤
      (2049*C)*U^(j+1) := by
  let s:=Ico (A^j) (A^(j+1))
  let k:=j+1
  let M:=2048*C*2^(32*k)
  have a : (∑ i ∈ s, weight (160*k) i) ≤ (466^160)^k := by
    have sub : s ⊆ range (2^(160*k)) := by
      intro i h
      apply mem_range.mpr
      rw [pow_mul]
      exact (mem_Ico.mp h).2
    apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
    rw [total,pow_mul]
  have g : V^k * ∑ i ∈ s, mark (¬Quick C i) ≤
      V^k*(∑ i ∈ s, (if i<M then 1 else 0 : ℕ)) +
      (C*2^k)*(∑ i ∈ s, weight (160*k) i) := by
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨l,r⟩:=mem_Ico.mp hi
    have y : 0 < i := (pow_pos (by decide : 0<A) j).trans_le l
    have z : A^k ≤ A*i := by unfold k;rw [pow_succ'];exact Nat.mul_le_mul_left _ l
    by_cases d : i<M
    · rw [ite_eq_left d,mul_one]
      have e : mark (¬Quick C i)≤1 := by unfold mark;split <;> decide
      exact (Nat.mul_le_mul_left _ e).trans (by rw [mul_one];omega)
    rw [ite_eq_right d,mul_zero,zero_add]
    by_cases b : Quick C i
    · simp [mark,b]
    simpa [mark,b] using (large z r.le (le_of_not_gt d) y b).le
  have b : V^k*M ≤ 2048*C*U^k := by
    calc
      _ = 2048*C*(2^32*V)^k := by unfold M;rw [mul_pow,pow_mul];ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prices.1 _)
  apply g.trans
  calc
    _ ≤ 2048*C*U^k + C*2^k*(466^160)^k :=
      Nat.add_le_add ((Nat.mul_le_mul_left _ (limited s M)).trans b) (Nat.mul_le_mul_left _ a)
    _ = (2049*C)*U^k := by unfold U;rw [mul_pow];ring

#print axioms pair
#print axioms total
#print axioms bound
#print axioms path
#print axioms prices
#print axioms catch_clock
#print axioms large
#print axioms count
end CollatzConjecture.PowerHitMoment
