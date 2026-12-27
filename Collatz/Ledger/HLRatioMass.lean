import Collatz.Ledger.HLRatioChain

/-!
# Bounds for the normalized minimum against the least phase price

The lower bound follows from the least-price visitor. The upper
bound uses the entire actual orbit of the ratio minimizer, whose
normalized position tends to one by escape at late odd offsets.
-/

namespace CollatzConjecture.HLRatio

open Finset Function Erdos1135.Tao HLPhaseBudget Filter

variable {a x y i j k t n₀ : ℕ} {b c : ℤ} {n d X : Seq} {C : ℝ}

noncomputable def mass (n X : Seq) (i : ℕ) : ℝ :=
  K (n i) * (1-pos (X i))

theorem lower_spend (p : Point a b x) (u : HasUnboundedOrbit a) (k : ℕ) :
    1-(2/3:ℝ)^k ≤ spend x k := by
  induction k generalizing b x with
  | zero => simpa using p.spent u 0
  | succ k ih =>
    have l : (2:ℝ) ≤ 2^syracuseExponent x := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 1 ≤ syracuseExponent x from syracuseExponent_pos_of_odd p.odd)
    rw [pow_succ]
    linarith only [p.spend_step u k,ih p.next,mul_le_mul_of_nonneg_right l
      (p.next.spent u k)]

theorem full (p : Point a b x) (u : HasUnboundedOrbit a) :
    1 ≤ K x*(1-pos x) := by
  by_contra! bad
  have t : Tendsto (fun k : ℕ => (2/3:ℝ)^k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := (t.eventually (Iio_mem_nhds (sub_pos.mpr bad))).exists
  have v : (2/3:ℝ)^k < 1-K x*(1-pos x) := hk
  have w : spend x k ≤ K x*(1-pos x) :=
    mul_le_mul_of_nonneg_left (shortcutLimitScore_syracuse_reciprocal_sum_le_one_sub
      p.odd (p.phase.hasUnboundedOrbit u) k) (p.score u).le
  linarith only [v,w,lower_spend p u k]

theorem Chain.full (h : Chain a b X) (r : Row a b n d) (i : ℕ) :
    1 ≤ mass n X i :=
  (HLRatio.full (r.point i) h.escape).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left
      ((h.best i).least _ (r.point i)) _) ((r.point i).score h.escape).le)

theorem covered (r : Row a b n d) (p : Point a (b+i) x)
    (cap : ∀ k, cost n i k ≤ C) : K (n i)*(1-pos x) ≤ C := by
  have z := (r.point i).score r.escape
  by_contra! bad
  have small : C / K (n i) + pos x < 1 := by
    rw [←lt_sub_iff_add_lt,div_lt_iff₀ z,mul_comm]
    exact bad
  obtain ⟨c,w⟩ := late r.escape small
  let k := (c-(b+↑i)).toNat
  have t := w (by unfold k; omega : c ≤ b+↑(i+k)) (p.iter k)
  have l : pos (syracuse^[k] x)-pos x =
      ∑ j ∈ range k, 1/(3*K (syracuse^[j] x)) :=
    shortcutLimitScore_syracuse_normalized_telescope p.odd
      (p.phase.hasUnboundedOrbit r.escape) k
  have g := (r.budget p k).trans (cap k)
  rw [←l,mul_comm] at g
  linarith only [(le_div_iff₀ z).mpr g,t]

theorem Chain.covered (h : Chain a b X) (r : Row a b n d)
    (cap : ∀ k, cost n i k ≤ C) : mass n X i ≤ C :=
  HLRatio.covered r (h.best i).point cap

theorem Chain.price (h : Chain a b X) (r : Row a b n d) (i : ℕ) :
    ∃ s : ℕ, K (X i)=2^s*K (n i) := by
  have p := (h.best i).point
  rcases lattice (r.point i) p h.escape with u|⟨s,v⟩
  · exact u
  have w : K (X i) ≤ K (n i) := by
    rw [v]
    exact le_mul_of_one_le_left (p.score h.escape).le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  exact ⟨0,by simpa using le_antisymm w (r.least i _ p)⟩

#print axioms lower_spend
#print axioms full
#print axioms Chain.full
#print axioms covered
#print axioms Chain.covered
#print axioms Chain.price

theorem Chain.growth (h : Chain a b X) (i : ℕ) :
    3*K (X i) ≤ 16*K (X (i+1)) := by
  have g := (h.best i).point
  rcases h.rule i with v|⟨q,c,_,_,_,_,_,_,e⟩
  · rw [←v]
    have t := (h.best i).cap h.escape
    have w : 2^syracuseExponent (X i)*K (syracuse (X i))=3*K (X i) := by
      unfold K
      rw [shortcutLimitScore_syracuse_eq g.odd (g.phase.hasUnboundedOrbit h.escape)]
      field_simp
    rw [←w]
    apply mul_le_mul_of_nonneg_right _ (g.next.score h.escape).le
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) t.2).trans (by norm_num)
  have z := g.score h.escape
  rw [e]
  nlinarith only [z,mul_le_mul_of_nonneg_right
    (one_le_pow₀ (n:=q) (by norm_num : (1:ℝ) ≤ 2)) z.le]

theorem Chain.motion (h : Chain a b X) (i t : ℕ) :
    13*K (X i)*(pos (X (i+t))-pos (X i)) ≤ (16/3:ℝ)^t-1 := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    have z := (h.best i).point.score h.escape
    have v : 3*K (X i)*(pos (X (i+1))-pos (X i)) ≤ 1 := by
      have e := (window (h.best i) (h.succ i) h.escape).2
      have f := sub_le_sub_right e (pos (X i))
      rw [step (h.best i).point h.escape] at f
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 3*K (X i))).mp f
    have u : 0 ≤ pos (X (i+1+t))-pos (X (i+1)) :=
      sub_nonneg.mpr (h.rise.monotone (Nat.le_add_right (i+1) t))
    rw [show i+t.succ=i+1+t by omega,pow_succ]
    linarith only [v,ih (i+1),mul_le_mul_of_nonneg_right (h.growth i) u]

theorem Chain.retain (h : Chain a b X) (r : Row a b n d)
    (high : 2^(3*t)*K (n i) ≤ K (X i)) (v : j ≤ t) :
    12 < 13*K (n i)*(1-pos (X (i+j))) := by
  have u : 0 ≤ pos (X (i+j))-pos (X i) :=
    sub_nonneg.mpr (h.rise.monotone (Nat.le_add_right i j))
  have g : (16/3:ℝ)^j ≤ 2^(3*t) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16/3) (by norm_num :
      (16/3:ℝ) ≤ 2^3) j).trans (pow_le_pow_right₀ (by norm_num) v)
  have l : 13*K (n i)*(pos (X (i+j))-pos (X i)) < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^(3*t))
    linarith only [h.motion i j,g,mul_le_mul_of_nonneg_right high u]
  have q := h.full r i
  unfold mass at q
  linarith only [q,l]

#print axioms Chain.growth
#print axioms Chain.motion
#print axioms Chain.retain

/-- A varying price bound at each date is enough to force a lower cost. -/
theorem Chain.window_cost (h : Chain a b X) (r : Row a b n d)
    (high : 2^(3*t)*K (n i) ≤ K (X i)) (B : ℕ → ℝ)
    (cap : ∀ j ≤ t, mass n X (i+j) ≤ B j) :
    (∑ j ∈ range (t+1), 1/B j) < (13/4)*cost n i (t+1) := by
  rw [cost,←mul_assoc,mul_sum]
  have aux : ∀ j ∈ range (t+1), 1/B j <
      13/4*K (n i)*(1/(3*K (n (i+j)))) := by
    intro j hj
    have u := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have w := cap j u
    have l : 1 ≤ B j := (h.full r _).trans w
    have b₁ : 0 < B j := by linarith only [l]
    have z := (r.point (i+j)).score r.escape
    have s := (r.point i).score r.escape
    have p := mul_lt_mul_of_pos_right (h.retain r high u) z
    unfold mass at w
    rw [←mul_div_assoc,mul_one,div_lt_div_iff₀ b₁ (by positivity)]
    linarith only [p,mul_le_mul_of_nonneg_left w s.le]
  exact sum_lt_sum (fun j hj => (aux j hj).le)
    ⟨0,mem_range.mpr (by omega),aux _ (mem_range.mpr (by omega))⟩

theorem Chain.short (h : Chain a b X) (r : Row a b n d)
    (high : 2^(3*t)*K (n i) ≤ K (X i))
    (cap : ∀ j ≤ t, ∀ k, cost n (i+j) k ≤ C) :
    (t:ℝ)+1 < (13/4)*C^2 := by
  have u := h.window_cost r high (fun _ => C) fun j l => h.covered r (cap j l)
  have p : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    ((h.full r (i+0)).trans (h.covered r (cap 0 (by omega))))
  rw [sum_const,card_range,nsmul_eq_mul,←mul_div_assoc,mul_one,div_lt_iff₀ p] at u
  push_cast at u
  have l := cap 0 (by omega) (t+1)
  rw [Nat.add_zero] at l
  linarith only [u,mul_le_mul_of_nonneg_right l p.le]

#print axioms Chain.window_cost
#print axioms Chain.short

end CollatzConjecture.HLRatio
