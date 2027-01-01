import Collatz.Community.Ledger.UniformGainForcing

/-!
A uniform bound on C9's visit series by tilting the odd-count polynomial.
The single largest coefficient controls every longer polynomial by Pascal's
identity. All clocks are arbitrary. No list of parity words is needed.
-/
namespace CollatzConjecture.TiltedVisitSeries
open Finset Real VisitShellCompression AllLengthMerger DyadicGainBudget
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

/-- The polynomial version of the project's complete dyadic moment. -/
theorem level (n k : ℕ) :
    ((range (2^n)).filter (fun i => shortcutOddCount n i = k)).card = n.choose k := by
  have h := sum_shortcutOddCount_pow_dyadic (Polynomial.X : Polynomial ℕ) n 1
  simp only [mul_one,one_smul] at h
  have e := congrArg (fun f : Polynomial ℕ => f.coeff k) h
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,
    Polynomial.coeff_one_add_X_pow] at e
  simp only [eq_comm (a:=k),sum_boole,Nat.cast_id] at e
  exact e

def atom (a : ℝ) (n k : ℕ) := (n.choose k : ℝ) * a^k

theorem adjacent {a : ℝ} {n k : ℕ} (h : k ≤ n) :
    atom a n (k+1) * ((k:ℝ)+1) = atom a n k * (((n:ℝ)-k)*a) := by
  have hc : (n.choose (k+1):ℝ)*((k:ℝ)+1) = (n.choose k:ℝ)*((n:ℝ)-k) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  unfold atom
  rw [pow_succ]
  linear_combination a^k * a * hc

/-- It suffices to check the mode at a single length. -/
theorem mode {a : ℝ} {n m : ℕ} (ha : 0 ≤ a) (hm : m ≤ n)
    (hl : (m:ℝ) ≤ ((n:ℝ)-m+1)*a)
    (hr : ((n:ℝ)-m)*a ≤ (m:ℝ)+1) (k : ℕ) :
    atom a n k ≤ atom a n m := by
  have hp (i : ℕ) : 0 ≤ atom a n i := by unfold atom; positivity
  by_cases hk : n < k
  · simpa only [atom,Nat.choose_eq_zero_of_lt hk,Nat.cast_zero,zero_mul] using hp m
  rcases le_total k m with h|h
  · clear hk
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      have h' : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
      apply le_trans _ ih
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (i:ℝ)+1)
      rw [adjacent (hi.le.trans hm)]
      exact mul_le_mul_of_nonneg_left
        (h'.trans (hl.trans (mul_le_mul_of_nonneg_right (by linarith) ha))) (hp _)
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have h' : (m:ℝ) ≤ i := by exact_mod_cast hi
      apply le_trans _ (ih (by omega))
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (i:ℝ)+1)
      rw [adjacent (by omega)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)-i ≤ n-m) ha).trans
          (hr.trans (by linarith))) (hp _)

theorem spread {a C : ℝ} {n m : ℕ} (ha : 0 ≤ a) (hm : m ≤ n)
    (hl : (m:ℝ) ≤ ((n:ℝ)-m+1)*a)
    (hr : ((n:ℝ)-m)*a ≤ (m:ℝ)+1)
    (h : atom a n m ≤ C*(1+a)^n) {N : ℕ} (hN : n ≤ N) (k : ℕ) :
    atom a N k ≤ C*(1+a)^N := by
  induction N, hN using Nat.le_induction generalizing k with
  | base => exact (mode ha hm hl hr k).trans h
  | succ i _ ih =>
    rw [pow_succ,← mul_assoc]
    cases k with
    | zero =>
      have hh := ih 0
      simp only [atom,Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one] at hh ⊢
      exact hh.trans (le_mul_of_one_le_right (by linarith) (by linarith))
    | succ k =>
      have he : atom a (i+1) (k+1) = atom a i (k+1) + atom a i k * a := by
        simp only [atom,Nat.choose_succ_succ',Nat.cast_add,pow_succ]
        ring
      rw [he,mul_add,mul_one]
      exact add_le_add (ih _) (mul_le_mul_of_nonneg_right (ih _) ha)

theorem root_bounds : 1732050/1000000 ≤ √3 ∧ √3 ≤ 1732051/1000000 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

theorem top_atom {N : ℕ} (h : 70 ≤ N) (k : ℕ) :
    atom (√3) N k ≤ (49/500)*(1+√3)^N := by
  obtain ⟨hl,hr⟩ := root_bounds
  apply spread (n:=70) (m:=45) (by positivity) (by norm_num) _ _ _ h k
  · norm_num; linarith
  · norm_num; linarith
  · unfold atom
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 45)
      (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (add_le_add_right hl 1) 70) (by norm_num : (0:ℝ)≤49/500))
    rw [Nat.choose_eq_factorial_div_factorial (by norm_num : 45 ≤ 70)]
    norm_num [Nat.factorial]

theorem mid_atom {N : ℕ} (h : 63 ≤ N) (k : ℕ) :
    atom (√3) N k ≤ (21/200)*(1+√3)^N := by
  obtain ⟨hl,hr⟩ := root_bounds
  apply spread (n:=63) (m:=40) (by positivity) (by norm_num) _ _ _ h k
  · norm_num; linarith
  · norm_num; linarith
  · unfold atom
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 40)
      (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (add_le_add_right hl 1) 63) (by norm_num : (0:ℝ)≤21/200))
    rw [Nat.choose_eq_factorial_div_factorial (by norm_num : 40 ≤ 63)]
    norm_num [Nat.factorial]

/-- Split by the number of odd letters above the first possible level. -/
theorem high_split (b K : ℕ) (hk : K = Nat.log 3 (2^b)+1) :
    ((high (b+1)).card : ℝ) ≤ ∑ t ∈ range (b+2), ((b+1).choose (K+t) : ℝ) := by
  let f := fun i => shortcutOddCount (b+1) i - K
  have low (i : ℕ) (hi : i ∈ high (b+1)) : K ≤ shortcutOddCount (b+1) i := by
    rw [hk]
    apply (Nat.log_lt_iff_lt_pow (by norm_num) (by positivity)).mpr
    have h := (mem_filter.mp hi).2
    rw [pow_succ,shortcutSlope_eq_three_pow] at h
    omega
  have ran : ∀ i ∈ high (b+1), f i ∈ range (b+2) := by
    intro i _
    have h := shortcutOddCount_le (b+1) i
    unfold f
    rw [mem_range]
    omega
  have he := sum_fiberwise_of_maps_to ran (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  apply sum_le_sum
  intro t _
  rw [← level]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hh,ht⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨(mem_filter.mp hh).1,?_⟩
  have h := low i hh
  unfold f at ht
  omega

theorem tail_sum (N : ℕ) :
    (∑ i ∈ range N, (√3/3)^i) ≤ (3+√3)/2 := by
  have h := mul_geom_sum (√3/3) N
  have hn : 0 ≤ (√3/3)^N := by positivity
  have he : (1-√3/3)*((3+√3)/2)=1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  apply le_of_mul_le_mul_left _ (show 0 < 1-√3/3 by linarith [root_bounds.2])
  rw [he]
  linarith only [h,hn]

/-- Uniform in the horizon. The geometric tail accounts for all levels
at or above the movable threshold, with no auxiliary parity data. -/
theorem high_bound_of_atom (b : ℕ) {C : ℝ} (hc : 0≤C)
    (h : ∀ k : ℕ, atom (√3) (b+1) k ≤ C*(1+√3)^(b+1)) :
    ((high (b+1)).card:ℝ) ≤ (C*(1+√3)*((3+√3)/2)) * (2*r)^b := by
  let K := Nat.log 3 (2^b) + 1
  have ht : (2:ℕ)^b < 3^K :=
    (Nat.log_lt_iff_lt_pow (by norm_num) (by positivity)).mp (Nat.lt_succ_self _)
  have hs : √2^b ≤ √3^K := by
    have he : (√2^b)^2 < (√3^K)^2 := by
      rw [←pow_mul,mul_comm b,pow_mul,←pow_mul (√3),mul_comm K,pow_mul (√3),
        Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
      exact_mod_cast ht
    nlinarith [show 0≤√3^K by positivity]
  have he (i : ℕ) :
      √2^b * ((b+1).choose (K+i):ℝ) ≤ (C*(1+√3)^(b+1)) * (√3/3)^i := by
    have hprod : √3*(√3/3)=1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    calc
      _ ≤ √3^K * ((b+1).choose (K+i):ℝ) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = atom (√3) (b+1) (K+i)*(√3/3)^i := by
        unfold atom
        rw [pow_add (√3) K i, mul_assoc _ (_ * _) _, mul_assoc (√3^K),←mul_pow,hprod,one_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h _) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < √2^b by positivity)
  calc
    _ ≤ √2^b * ∑ i ∈ range (b+2), ((b+1).choose (K+i):ℝ) :=
      mul_le_mul_of_nonneg_left (high_split b K rfl) (by positivity)
    _ ≤ C*(1+√3)^(b+1) * ∑ i ∈ range (b+2), (√3/3)^i := by
      rw [mul_sum,mul_sum]
      exact sum_le_sum (fun i _ => he i)
    _ ≤ C*(1+√3)^(b+1) * ((3+√3)/2) :=
      mul_le_mul_of_nonneg_left (tail_sum _) (by positivity)
    _ = C*(1+√3)*((3+√3)/2) * (1+√3)^b := by rw [pow_succ]; ring
    _ ≤ C*(1+√3)*((3+√3)/2) * (√2*(2*r))^b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) rate b) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- A single symbolic estimate gives the complete reciprocal budget.
The additive end correction is from the clock shift in C9's visit bound. -/
theorem series {B : ℕ} {C A : ℝ} (hc : 0≤C)
    (h : ∀ b, B ≤ b → ∀ k, atom (√3) (b+1) k ≤ C*(1+√3)^(b+1))
    (hcst : 2*C*(1+√3)*((3+√3)/2) ≤ 3*A*(1-r)) (R : ℕ) :
    (∑ t ∈ range R, cost (B+t)) ≤ A*r^B + (2*(B:ℝ)+4)/(3*2^B) := by
  obtain ⟨hr,hr'⟩ := r_range
  have ha : 0 ≤ A := by
    by_contra! ht
    have : 3*A*(1-r)<0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    exact (not_lt_of_ge (by positivity)) (hcst.trans_lt this)
  induction R generalizing B with
  | zero => rw [sum_range_zero]; positivity
  | succ R ih =>
    rw [sum_range_succ',add_zero,
      show (∑ t ∈ range R, cost (B+(t+1))) = ∑ t ∈ range R, cost (B+1+t) from by
        apply sum_congr rfl
        intro t _
        rw [show B+(t+1)=B+1+t by omega]]
    have hhi := high_bound_of_atom B hc (h B le_rfl)
    have hb : cost B ≤ A*(1-r)*r^B + ((B:ℝ)+1)/(3*2^B) := by
      unfold cost
      push_cast
      rw [add_div]
      apply add_le_add_left
      apply (div_le_iff₀ (by positivity)).mpr
      have hscale := mul_le_mul_of_nonneg_right hcst
        (show 0 ≤ (2*r)^B from pow_nonneg (by linarith) _)
      rw [mul_pow] at hhi hscale
      linarith only [hhi,hscale]
    apply le_trans (add_le_add (ih (B:=B+1) (fun b h' => h b (by omega))) hb)
    have he : (2*((B:ℝ)+1)+4)/(3*2^(B+1))+((B:ℝ)+1)/(3*2^B) =
        (2*(B:ℝ)+4)/(3*2^B) := by rw [pow_succ]; field_simp; ring
    rw [Nat.cast_succ,pow_succ r]
    linarith only [he]

theorem top_series {B : ℕ} (hb : 69≤B) (R : ℕ) :
    (∑ t ∈ range R, cost (B+t)) ≤ 25/2*r^B + (2*(B:ℝ)+4)/(3*2^B) := by
  apply series (C:=49/500) (by norm_num) (fun b h => top_atom (by omega)) _ R
  unfold r
  nlinarith [root_bounds.2,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem mid_series {B : ℕ} (hb : 62≤B) (R : ℕ) :
    (∑ t ∈ range R, cost (B+t)) ≤ 27/2*r^B + (2*(B:ℝ)+4)/(3*2^B) := by
  apply series (C:=21/200) (by norm_num) (fun b h => mid_atom (by omega)) _ R
  unfold r
  nlinarith [root_bounds.2,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

#print axioms level
#print axioms spread
#print axioms high_bound_of_atom
#print axioms top_series
#print axioms mid_series
end
end CollatzConjecture.TiltedVisitSeries
