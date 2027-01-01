import Collatz.Basic

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0
-/

/-!
# Sorted rank shift from finite windows

For Matthew Hart's n-fe5a307571 (1), n-9529288967 (P3), review
m-8a80c252f9a7 and n-0dcee81ffe. The two witnesses can always be
taken less than one lap away on either side. Use the displacement
sum on a full window and the minimum sum of distinct integer ranks.
No order condition is imposed on the permutation of the odd inputs.

Inputs to bract_sorted are the sorted lifts y on integer ranks,
y(i+K)=2 y(i), y(i)=2^u(i) x(i) on one lap, and a permutation
of that lap satisfying 2^e(i) x(sigma i)=3 x(i)+d. From those
data we build the true permutation on all ranks and compute its
mean displacement S=sum e. The sorted shift y(r+S)-3 y(r) lies
between two of the corrections 2^u(i) d for every base rank.

* bract_fixed: for 0 <= u <= b, the correction is in [d, 2^b d].
* bract_high: if only u <= b, the correction is in (0, 2^b d].
* bract_window: the finite witness theorem for general periodic
  rank displacements, also with negative shifts or multiple laps.

This comparison allows arbitrary real lifts, including dyadic
fractions. It neither requires nor concludes that the sorted
correction itself is a power of two. It assumes rank data, never
a bound for a logarithm. It makes no claim to exclude a cycle.
-/

namespace CollatzConjecture.Ceiling.RankWindowShift
open Finset
open scoped Classical

variable {K : ℕ}

lemma bract_floor (s : Finset ℕ) (h : s.card = K) :
    ∑ i ∈ range K, i ≤ ∑ j ∈ s, j := by
  let c := s ∩ range K
  have a : c ⊆ s := inter_subset_left
  have b : c ⊆ range K := inter_subset_right
  have hc : ((range K) \ c).card = (s \ c).card := by
    rw [card_sdiff_of_subset b,card_sdiff_of_subset a,card_range,h]
  rw [← sum_sdiff (f:=fun i => i) b,← sum_sdiff (f:=fun i => i) a]
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _ ∈ range K \ c, K := sum_le_sum fun i hi =>
      (mem_range.mp (mem_sdiff.mp hi).1).le
    _ = ∑ _ ∈ s \ c, K := by rw [sum_const,sum_const,hc]
    _ ≤ _ := sum_le_sum fun i hi => by
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      exact le_of_not_gt fun w => v (mem_inter.mpr ⟨u,mem_range.mpr w⟩)

lemma bract_small (kpos : 0 < K) (f : ℕ → ℤ) (hf : Function.Injective f)
    (ht : ∑ i ∈ range K, f i = ∑ i ∈ range K, (i : ℤ)) :
    ∃ i < K, f i ≤ 0 := by
  by_contra! h
  let g (i : ℕ) := (f i-1).toNat
  have eq (i : ℕ) (hi : i ∈ range K) : (g i : ℤ) = f i-1 := by
    have := h i (mem_range.mp hi)
    exact Int.toNat_of_nonneg (by omega)
  have ginj : Set.InjOn g ↑(range K) := by
    intro i hi j hj hij
    have gi := eq i hi
    have gj := eq j hj
    exact hf (by omega)
  have u := bract_floor (K:=K) ((range K).image g) (by rw [card_image_of_injOn ginj,card_range])
  rw [sum_image ginj] at u
  have v := Int.ofNat_le.mpr u
  rw [Nat.cast_sum,Nat.cast_sum, sum_congr rfl eq,sum_sub_distrib,ht,sum_const,card_range,
    nsmul_eq_mul,mul_one] at v
  omega

lemma bract_period (g : ℤ → ℤ) (hp : ∀ r : ℤ, g (r+K) = g r) (r : ℤ) :
    ∑ i ∈ range K, g (r+i) = ∑ i ∈ range K, g (i : ℤ) := by
  let w (a : ℤ) := ∑ i ∈ range K, g (a+i)
  have step (a : ℤ) : w (a+1) = w a := by
    have eq := (sum_range_succ' (fun i : ℕ => g (a+i)) K).symm.trans
      (sum_range_succ (fun i : ℕ => g (a+i)) K)
    have h (i : ℕ) : a + (↑(i+1) : ℤ) = a + 1 + ↑i := by omega
    simp only [hp,h,Nat.cast_zero,add_zero] at eq
    exact add_right_cancel eq
  have u : w r = w 0 := by
    induction r using Int.induction_on with
    | zero => rfl
    | succ i ih => exact (step _).trans ih
    | pred i ih => exact (step _).symm.trans (by simpa using ih)
  simpa only [w,zero_add] using u

lemma bract_backward (g : ℤ → ℤ) (hp : ∀ r : ℤ, g (r+K) = g r) (r : ℤ) :
    ∑ i ∈ range K, g (r-i) = ∑ i ∈ range K, g (i : ℤ) := by
  rw [← sum_range_reflect (fun i => g (r-i)) K,
    ← bract_period g hp (r-K+1)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  congr 1
  omega

lemma bract_cost (σ : Equiv.Perm (Fin K)) (e u : Fin K → ℤ) (p : ℤ → ℤ)
    (ht : ∀ i : Fin K, p i = ↑(σ i).val + K*(e i+u i-u (σ i))) :
    ∑ i ∈ range K, (p i-i) = (K : ℤ) * ∑ i, e i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => p i-i) K]
  simp only [ht,sum_sub_distrib,sum_add_distrib,← mul_sum,
    Equiv.sum_comp σ u,Equiv.sum_comp σ (fun i => (i.val : ℤ))]
  ring

/-- Witnesses for sorted transport, localized within one lap on each side.
Only the rank permutation needs integer values. It need not preserve order. -/
theorem bract_window (kpos : 0 < K) {p : ℤ → ℤ}
    (hi : Function.Injective p) (hp : ∀ i : ℤ, p (i+K) = p i+K)
    {s : ℤ} (hm : ∑ i ∈ range K, (p i-i) = (K : ℤ)*s) (r : ℤ) :
    (∃ i : ℤ, r ≤ i ∧ i < r+K ∧ p i ≤ r+s) ∧
    (∃ i : ℤ, r-K < i ∧ i ≤ r ∧ r+s ≤ p i) := by
  let d (i : ℤ) := p i - i
  have h (i : ℤ) : d (i+K) = d i := by simp [d,hp]
  constructor
  · have a := (bract_period d h r).trans hm
    let f (i : ℕ) := p (r+i) - (r+s)
    have b : Function.Injective f := by
      intro i j e
      have v := hi (sub_left_inj.mp e)
      omega
    have c : ∑ i ∈ range K, f i = ∑ i ∈ range K, (i : ℤ) := by
      have e (i : ℕ) : f i = d (r+i) - s + i := by dsimp [f,d]; ring
      simp only [e,sum_add_distrib,sum_sub_distrib,a,sum_const,card_range,nsmul_eq_mul,
        sub_self,zero_add]
    obtain ⟨i,u,v⟩ := bract_small kpos f b c
    dsimp [f] at v
    exact ⟨r+i,by omega,by omega,by omega⟩
  have a := (bract_backward d h r).trans hm
  let f (i : ℕ) := r+s - p (r-i)
  have b : Function.Injective f := by
    intro i j e
    have v := hi (sub_right_inj.mp e)
    omega
  have c : ∑ i ∈ range K, f i = ∑ i ∈ range K, (i : ℤ) := by
    have e (i : ℕ) : f i = s - d (r-i) + i := by dsimp [f,d]; ring
    simp only [e,sum_add_distrib,sum_sub_distrib,a,sum_const,card_range,nsmul_eq_mul,
      sub_self,zero_add]
  obtain ⟨i,u,v⟩ := bract_small kpos f b c
  dsimp [f] at v
  exact ⟨r-i,by omega,by omega,by omega⟩

def bract_idx (hk : 0 < K) (z : ℤ) : Fin K :=
  ⟨(z % K).toNat,by
    have := Int.emod_lt_of_pos z (show (0:ℤ) < K by omega)
    omega⟩

lemma bract_rep (hk : 0 < K) (z : ℤ) :
    ∃ (i : Fin K) (t : ℤ), z = (i.val : ℤ) + K*t := by
  refine ⟨bract_idx hk z,z/K,?_⟩
  rw [bract_idx,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact (Int.emod_add_mul_ediv ..).symm

lemma bract_idx_eq (hk : 0 < K) (i : Fin K) (t : ℤ) :
    bract_idx hk (i.val+K*t) = i := by
  ext
  simp only [bract_idx,Int.add_mul_emod_self_left]
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

def bract_lift (hk : 0 < K) (σ : Equiv.Perm (Fin K)) (v : Fin K → ℤ) (z : ℤ) : ℤ :=
  (σ (bract_idx hk z)).val + K*(v (bract_idx hk z)+z/K)

lemma bract_lift_at (hk : 0 < K) (σ : Equiv.Perm (Fin K)) (v : Fin K → ℤ)
    (i : Fin K) (t : ℤ) :
    bract_lift hk σ v (i.val+K*t) = (σ i).val+K*(v i+t) := by
  rw [bract_lift,bract_idx_eq,Int.add_mul_ediv_left _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

lemma bract_inj (hk : 0 < K) (σ : Equiv.Perm (Fin K)) (v : Fin K → ℤ) :
    Function.Injective (bract_lift hk σ v) := by
  intro x y he
  obtain ⟨i,t,rfl⟩ := bract_rep hk x
  obtain ⟨j,s,rfl⟩ := bract_rep hk y
  rw [bract_lift_at,bract_lift_at] at he
  have b := congrArg (bract_idx hk) he
  rw [bract_idx_eq,bract_idx_eq] at b
  obtain rfl := σ.injective b
  rw [add_left_cancel_iff,mul_right_inj' (show (K:ℤ) ≠ 0 by omega),add_left_cancel_iff] at he
  rw [he]

lemma bract_shift (hk : 0 < K) (σ : Equiv.Perm (Fin K)) (v : Fin K → ℤ) (z : ℤ) :
    bract_lift hk σ v (z+K) = bract_lift hk σ v z + K := by
  obtain ⟨i,t,rfl⟩ := bract_rep hk z
  have eq : (i.val : ℤ)+K*t+K=i.val+K*(t+1) := by ring
  rw [eq,bract_lift_at,bract_lift_at]
  ring

theorem bract_witness (hk : 0 < K) (σ : Equiv.Perm (Fin K)) (e u : Fin K → ℤ)
    (r : ℤ) :
    let p := bract_lift hk σ fun i => e i+u i-u (σ i)
    let s := ∑ i, e i
    (∃ i : ℤ, r ≤ i ∧ i < r+K ∧ p i ≤ r+s) ∧
    (∃ i : ℤ, r-K < i ∧ i ≤ r ∧ r+s ≤ p i) := by
  apply bract_window hk (bract_inj hk σ _) (bract_shift hk σ _)
  apply bract_cost σ e u
  intro i
  simpa only [mul_zero,add_zero] using
    bract_lift_at hk σ (fun j => e j+u j-u (σ j)) i 0

lemma bract_scale {y : ℤ → ℝ} (hd : ∀ i, y (i+K) = 2*y i) (z t : ℤ) :
    y (z+K*t) = 2^t*y z := by
  induction t using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show z+K*((i:ℤ)+1) = z+K*(i:ℤ)+K by ring,hd,ih,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
    ring
  | pred i ih =>
    have b := hd (z+K*(-(i:ℤ)-1))
    rw [show z+K*(-(i:ℤ)-1)+K=z+K*(-(i:ℤ)) by ring,ih] at b
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
    linarith

/-- Transport by the true step, extended to every lap. -/
theorem bract_actual (hk : 0 < K) {σ : Equiv.Perm (Fin K)} {e u : Fin K → ℤ}
    {x : Fin K → ℝ} {y : ℤ → ℝ} {d : ℝ}
    (hd : ∀ i, y (i+K) = 2*y i)
    (hy : ∀ i : Fin K, y i = 2^(u i)*x i)
    (hstep : ∀ i, 2^(e i)*x (σ i) = 3*x i+d)
    (i : Fin K) (t : ℤ) :
    let p := bract_lift hk σ fun j => e j+u j-u (σ j)
    y (p (i.val+K*t)) = 3*y (i.val+K*t) + 2^t*(2^(u i)*d) := by
  dsimp only
  rw [bract_lift_at,bract_scale hd,bract_scale hd,hy,hy]
  have z : (2:ℝ) ≠ 0 := by norm_num
  have pow : (2:ℝ)^(e i+u i-u (σ i)+t)*2^(u (σ i)) = 2^t*2^(u i)*2^(e i) := by
    rw [← zpow_add₀ z,← zpow_add₀ z,← zpow_add₀ z]
    congr 1
    ring
  rw [← mul_assoc,pow,mul_assoc _ (2^(e i)),hstep]
  ring

lemma bract_positive {i : Fin K} {r t : ℤ} (hr : 0 ≤ r)
    (lo : r ≤ (i.val : ℤ) + K*t) : 0 ≤ t := by
  by_contra! h
  have d := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega)
    (show (0:ℤ) ≤ K by omega)
  omega

lemma bract_negative {i : Fin K} {r t : ℤ} (hr : r < K)
    (up : (i.val : ℤ) + K*t ≤ r) : t ≤ 0 := by
  by_contra! h
  have d := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega)
    (show (0:ℤ) ≤ K by omega)
  omega

/-- Sorted shift with witnesses among the original corrections.
Order of the actual images is unrestricted. -/
theorem bract_sorted (hk : 0 < K) {σ : Equiv.Perm (Fin K)} {e u : Fin K → ℤ}
    {x : Fin K → ℝ} {y : ℤ → ℝ} {d : ℝ} (pos : 0 < d)
    (hy : ∀ i : Fin K, y i = 2^(u i)*x i)
    (hstep : ∀ i, 2^(e i)*x (σ i) = 3*x i+d)
    (hd : ∀ i, y (i+K) = 2*y i) (mon : Monotone y)
    {r : ℤ} (hr : 0 ≤ r) (hr' : r < K) :
    ∃ i j : Fin K, 2^(u i)*d ≤ y (r+∑ l, e l) - 3*y r ∧
      y (r+∑ l, e l) - 3*y r ≤ 2^(u j)*d := by
  obtain ⟨⟨a,ha,_,la⟩,⟨b,_,hb,ub⟩⟩ := bract_witness hk σ e u r
  obtain ⟨i,t,rfl⟩ := bract_rep hk a
  obtain ⟨j,s,rfl⟩ := bract_rep hk b
  have ht := bract_positive hr ha
  have hs := bract_negative hr' hb
  have g := mon la
  have v := mon ub
  rw [bract_actual hk hd hy hstep i t] at g
  rw [bract_actual hk hd hy hstep j s] at v
  refine ⟨i,j,?_,?_⟩
  · have l := mul_le_mul_of_nonneg_right
      (one_le_zpow₀ (show (1:ℝ) ≤ 2 by norm_num) ht)
      (show 0 ≤ (2:ℝ)^(u i)*d by positivity)
    linarith only [g,l,mon ha]
  have z := mul_le_of_le_one_left (show 0 ≤ (2:ℝ)^(u j)*d by positivity)
    (zpow_le_one_of_nonpos₀ (show (1:ℝ) ≤ 2 by norm_num) hs)
  linarith only [v,z,mon hb]

/-- Fixed-band version. For d=1 and b=L-1 this is (1) of n-fe5a307571. -/
theorem bract_fixed (hk : 0 < K) {σ : Equiv.Perm (Fin K)} {e u : Fin K → ℤ}
    {x : Fin K → ℝ} {y : ℤ → ℝ} {d : ℝ} (pos : 0 < d)
    (hy : ∀ i : Fin K, y i = 2^(u i)*x i)
    (hstep : ∀ i, 2^(e i)*x (σ i) = 3*x i+d)
    (hd : ∀ i, y (i+K) = 2*y i) (mon : Monotone y)
    {r : ℤ} (hr : 0 ≤ r) (hr' : r < K)
    {b : ℤ} (hu : ∀ i, 0 ≤ u i ∧ u i ≤ b) :
    d ≤ y (r+∑ i, e i) - 3*y r ∧ y (r+∑ i, e i) - 3*y r ≤ 2^b*d := by
  obtain ⟨i,j,h,g⟩ := bract_sorted hk pos hy hstep hd mon hr hr'
  refine ⟨le_trans ?_ h,g.trans ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_zpow₀ (show (1:ℝ) ≤ 2 by norm_num) (hu i).1) pos.le
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (hu j).2) pos.le

/-- Exceptional inputs may have arbitrarily negative exponents.
For b=L this is (P3) of n-9529288967 before rounding. -/
theorem bract_high (hk : 0 < K) {σ : Equiv.Perm (Fin K)} {e u : Fin K → ℤ}
    {x : Fin K → ℝ} {y : ℤ → ℝ} {d : ℝ} (pos : 0 < d)
    (hy : ∀ i : Fin K, y i = 2^(u i)*x i)
    (hstep : ∀ i, 2^(e i)*x (σ i) = 3*x i+d)
    (hd : ∀ i, y (i+K) = 2*y i) (mon : Monotone y)
    {r : ℤ} (hr : 0 ≤ r) (hr' : r < K)
    {b : ℤ} (hu : ∀ i, u i ≤ b) :
    0 < y (r+∑ i, e i) - 3*y r ∧ y (r+∑ i, e i) - 3*y r ≤ 2^b*d := by
  obtain ⟨i,j,h,g⟩ := bract_sorted hk pos hy hstep hd mon hr hr'
  refine ⟨lt_of_lt_of_le (by positivity) h,g.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (hu j)) pos.le

end CollatzConjecture.Ceiling.RankWindowShift
