import Collatz.Ledger.MixedAffineValuations

/-!
# A linear bound in the width of the exponent interval

Neither the initial ternary exponents nor the offsets enter the cost.
-/
namespace CollatzConjecture.MixedAffine.Pair
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def band (s : Pair) (w n x : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, if (s.level t x).natAbs<w then (1:ℝ) else 0

theorem charge (z : ℤ) (w : ℕ) :
    (if z.natAbs<w then (1:ℝ) else 0) ≤
      ∑ i ∈ Finset.range w, ((if z=(i:ℤ) then (1:ℝ) else 0) +
        (if z= -(i:ℤ) then (1:ℝ) else 0)) := by
  let f := fun i : ℕ => (if z=(i:ℤ) then (1:ℝ) else 0) +
        (if z= -(i:ℤ) then (1:ℝ) else 0)
  have h : ∀ i ∈ Finset.range w, 0 ≤ f i := by
    intro i _
    unfold f
    split_ifs <;> norm_num
  split
  · rename_i e
    apply le_trans _ (Finset.single_le_sum h (Finset.mem_range.mpr e))
    unfold f
    split_ifs <;> norm_num <;> omega
  exact Finset.sum_nonneg h

theorem by_level (s : Pair) (w n x : ℕ) :
    s.band w n x ≤ ∑ i ∈ Finset.range w, (s.score i n x+s.score (-(i:ℤ)) n x) := by
  unfold band score
  apply (Finset.sum_le_sum (fun t _=>charge (s.level t x) w)).trans
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib,le_refl]

theorem exact_neg {p : ℕ} {z : ℤ} (e : Exact p z) : Exact p (-z) := by
  simpa only [Exact,dvd_neg] using e

variable (s : Pair) {a b w k r : ℕ}

theorem half_bound (d : ℕ → ℤ) (o : a%2=1) (v : b%2=1)
    (e : ∀ i < w, ¬ b ≡ a*3^i [MOD 2^k])
    (h : ∀ i, s.reduced (d i)=MixedAffine.diff a b i ∨ s.reduced (d i)= -MixedAffine.diff a b i) (n : ℕ) :
    (∑ i ∈ Finset.range w, ∑ x ∈ Finset.range (2^n), s.score (d i) n x)
      ≤ (2:ℝ)^n*((6*w+k:ℝ)*(1+Real.sqrt n)) := by
  have c (i : ℕ) (hi : i ∈ Finset.range w) :=
    e i (Finset.mem_range.mp hi)
  have u (i : ℕ) (hi : i ∈ Finset.range w) :
      Exact (layers a b k i) (s.reduced (d i)) := by
    rcases h i with f|f <;> rw [f]
    · exact exact_layers (c i hi)
    exact exact_neg (exact_layers (c i hi))
  apply (Finset.sum_le_sum (fun i hi => s.period_bound (d i)
    (layers_pos o v (c i hi)) (u i hi) n)).trans
  rw [←Finset.mul_sum,←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have e₁ : (∑ i ∈ Finset.range w, (layers a b k i:ℝ)) ≤ 4*w+k := by
    exact_mod_cast layer_total o b w k
  linarith

theorem band_bound
    (u : ∀ i < w, ¬ s.right.base ≡ s.left.base*3^i [MOD 2^k])
    (v : ∀ i < w, ¬ s.left.base ≡ s.right.base*3^i [MOD 2^k]) (n : ℕ) :
    (∑ x ∈ Finset.range (2^n), s.band w n x) ≤
      (2:ℝ)^n*(2*(6*w+k:ℝ)*(1+Real.sqrt n)) := by
  have l := s.half_bound (fun i=>i) s.left.odd s.right.odd u (by
    intro i
    left
    simp [reduced,MixedAffine.diff]) n
  have r := s.half_bound (fun i=> -(i:ℤ)) s.right.odd s.left.odd v (by
    intro i
    right
    simp [reduced,MixedAffine.diff]) n
  apply (Finset.sum_le_sum (fun x _ => s.by_level w n x)).trans
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  linarith only [l,r]

theorem bit_size (ha : a<2^r) (hb : b<2^r)
    (h : ∀ i < w, a*3^i ≠ b) (i : ℕ) (hi : i < w) :
    ¬ b ≡ a*3^i [MOD 2^(r+2*w)] := by
  have x : a*3^i < 2^(r+2*w) := by
    rw [pow_add,pow_mul]
    apply (Nat.mul_lt_mul_of_pos_right ha (by positivity : 0<3^i)).trans_le
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) i).trans
      (Nat.pow_le_pow_right (by decide) hi.le))
  have y : b < 2^(r+2*w) :=
    hb.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y]
  exact (h i hi).symm

theorem interval_bound (ha : s.left.base<2^r) (hb : s.right.base<2^r)
    (u : ∀ i < w, s.left.base*3^i ≠ s.right.base)
    (v : ∀ i < w, s.right.base*3^i ≠ s.left.base) (n : ℕ) :
    (∑ x ∈ Finset.range (2^n), s.band w n x) ≤
      (2:ℝ)^n*((16*w+2*r:ℝ)*(1+Real.sqrt n)) := by
  apply (s.band_bound (bit_size ha hb u) (bit_size hb ha v) n).trans_eq
  push_cast
  ring

#print axioms half_bound
#print axioms band_bound
#print axioms interval_bound
end
end CollatzConjecture.MixedAffine.Pair
