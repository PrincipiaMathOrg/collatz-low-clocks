import Collatz.Ledger.MinimumScorePhaseMerger

/-!
# Comparing all phases of a single escaping component

Each integer offset in the odd clock has a minimum score on the
positive 3-units. Consecutive minima need not be consecutive marks.
Use the normalized reciprocal sum up to a common hit to bound their
possible integer discrepancy.
-/

namespace CollatzConjecture.HLPhaseBudget

open Finset Function Erdos1135.Tao

abbrev Seq := ℕ → ℕ
noncomputable abbrev K := shortcutLimitScore

structure Point (a : ℕ) (p : ℤ) (x : ℕ) : Prop where
  odd : Odd x
  unit : ¬ 3 ∣ x
  phase : ShortcutOddOffset a x p

structure Row (a : ℕ) (b : ℤ) (n d : Seq) : Prop where
  escape : HasUnboundedOrbit a
  point : ∀ i : ℕ, Point a (b+i) (n i)
  least : ∀ i : ℕ, ∀ x, Point a (b+i) x → K (n i) ≤ K x
  pos : ∀ i, 1 ≤ d i
  cap : ∀ i, d i ≤ leastOddUnitParentExponent (n (i+1))
  step : ∀ i, K (n (i+1)) = 3/(2:ℝ)^(d i) * K (n i)

/-- An arbitrary unit visitor aligned with phase i and price 2^s. -/
def At (a : ℕ) (b : ℤ) (n : Seq) (i x s : ℕ) : Prop :=
  Point a (b+i) x ∧ K x = (2:ℝ)^s * K (n i)

variable {a i j x y s k e t : ℕ} {b c : ℤ} {n d : Seq}

theorem exists_row (o : Odd a) (h : ¬ 3 ∣ a) (u : HasUnboundedOrbit a) (b : ℤ) :
    ∃ n d, Row a b n d := by
  obtain ⟨v,g,w,q,_⟩ := exists_shortcut_minimumScore_oddOffset_family_of_unbounded o h u
  refine ⟨fun i => v (b+i),fun i => g (b+i),u,fun i =>
    ⟨(w _).1,(w _).2.1,(w _).2.2.1⟩,?_,fun i => (q _).2.2.1,?_,?_⟩
  · intro i x r
    exact (w _).2.2.2 _ r.odd.pos r.unit r.phase
  · intro i
    simpa only [Nat.cast_add,Nat.cast_one,←add_assoc] using (q (b+i)).2.1
  intro i
  simpa only [Nat.cast_add,Nat.cast_one,←add_assoc] using (q (b+i)).2.2.2.2

theorem Point.next (h : Point a c x) : Point a (c+1) (syracuse x) := by
  have v := (shortcutOddOffset_iff_of_iterate (syracuseExponent x)).2 h.phase
  obtain ⟨p,q⟩ := shortcut_syracuse_return h.odd
  rw [p,q,Nat.cast_one] at v
  exact ⟨syracuse_odd _,syracuse_phase_unit _,v⟩

theorem Point.score (h : Point a c x) (u : HasUnboundedOrbit a) : 0 < K x :=
  lt_of_lt_of_le (by exact_mod_cast h.odd.pos)
    (shortcutLimitScore_ge_start h.odd.pos (h.phase.hasUnboundedOrbit u))

theorem Point.iter (h : Point a (b+i) x) (k : ℕ) :
    Point a (b+↑(i+k)) (syracuse^[k] x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply']
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_succ,←add_assoc] using ih.next

theorem Row.arrival (r : Row a b n d) (i : ℕ) : At a b n i (n i) 0 :=
  ⟨r.point i,by simp⟩

theorem Row.four (r : Row a b n d) (i : ℕ) : d i ≤ 4 :=
  (r.cap _).trans (leastOddUnitParentExponent_bounds (r.point (i+1)).unit).2

theorem At.pay (h : At a b n i x s) (r : Row a b n d) :
    (2:ℝ)^syracuseExponent x * K (syracuse x) =
      2^(s+d i) * K (n (i+1)) := by
  rw [r.step,show K (syracuse x) = 3/(2:ℝ)^syracuseExponent x * K x from
    shortcutLimitScore_syracuse_eq h.1.odd (h.1.phase.hasUnboundedOrbit r.escape),
    h.2,pow_add]
  field_simp

theorem At.allow (h : At a b n i x s) (r : Row a b n d) :
    syracuseExponent x ≤ s+d i := by
  have q : Point a (b+↑(i+1)) (syracuse x) := h.1.iter 1
  have a₁ := mul_le_mul_of_nonneg_left (r.least (i+1) _ q)
    (by positivity : (0:ℝ) ≤ 2^syracuseExponent x)
  rw [h.pay r] at a₁
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).le_iff_le.mp
    (le_of_mul_le_mul_right a₁ ((r.point _).score r.escape))

theorem At.move (h : At a b n i x s) (r : Row a b n d)
    (o : Odd y) (v : 2^e*y=3*x+1) (cost : e+t=s+d i) :
    At a b n (i+1) y t := by
  obtain ⟨he,hy⟩ := two_pow_mul_odd_cancel (syracuse_odd x) o
    ((two_pow_syracuseExponent_mul_syracuse x).trans v.symm)
  have w := h.pay r
  rw [he,hy,←cost,pow_add, mul_assoc] at w
  have p : Point a (b+↑(i+1)) (syracuse x) := h.1.iter 1
  rw [hy] at p
  exact ⟨p,mul_left_cancel₀ (by positivity : (2:ℝ)^e ≠ 0) w⟩

theorem At.unit_step (h : At a b n i x 0) (r : Row a b n d) (m : d i=1) :
    At a b n (i+1) (syracuse x) 0 ∧ 2*syracuse x=3*x+1 ∧ syracuse x%3=2 := by
  have e : syracuseExponent x=1 := by
    have := h.allow r
    have := syracuseExponent_pos_of_odd h.1.odd
    omega
  have u := two_pow_syracuseExponent_mul_syracuse x
  rw [e,pow_one] at u
  exact ⟨h.move r (e:=1) (syracuse_odd x) (by simpa using u) (by omega),u,by omega⟩

#print axioms exists_row
#print axioms Point.next
#print axioms Point.iter
#print axioms Row.four
#print axioms At.allow
#print axioms At.move
#print axioms At.unit_step

noncomputable def spend (x k : ℕ) :=
  K x * ∑ j ∈ range k, 1 / (3*K (syracuse^[j] x))

theorem Point.spend_step (p : Point a c x) (u : HasUnboundedOrbit a) (k : ℕ) :
    3 * spend x (k+1) = 1 + 2^syracuseExponent x * spend (syracuse x) k := by
  have pos := p.score u
  have h : K (syracuse x) = (3/(2:ℝ)^syracuseExponent x)*K x :=
    shortcutLimitScore_syracuse_eq p.odd (p.phase.hasUnboundedOrbit u)
  unfold spend
  rw [sum_range_succ',iterate_zero_apply]
  simp only [iterate_succ_apply]
  rw [h]
  field_simp
  ring

theorem Point.spent (p : Point a c x) (u : HasUnboundedOrbit a) (k : ℕ) :
    0 ≤ spend x k := by
  apply mul_nonneg (p.score u).le
  apply sum_nonneg
  intro j _
  have : Point a (c+↑(0+j)) (syracuse^[j] x) :=
    Point.iter (b:=c) (i:=0) (by simpa using p) j
  have := this.score u
  positivity

theorem Point.four (p : Point a c x) (u : HasUnboundedOrbit a) (k : ℕ) :
    3/4 ≤ spend x (k+4) := by
  have lo {c : ℤ} {x : ℕ} (a₁ : Point a c x) (k : ℕ) :
      1 + 2 * spend (syracuse x) k ≤ 3 * spend x (k+1) := by
    rw [a₁.spend_step u]
    have hi : (2:ℝ) ≤ 2^syracuseExponent x := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 1 ≤ syracuseExponent x from syracuseExponent_pos_of_odd a₁.odd)
    exact add_le_add (by rfl) (mul_le_mul_of_nonneg_right hi (a₁.next.spent u k))
  linarith only [lo p (k+3),lo p.next (k+2),lo p.next.next (k+1),
    lo p.next.next.next k,p.next.next.next.next.spent u k]

noncomputable def cost (n : Seq) (i k : ℕ) :=
  K (n i) * ∑ j ∈ range k, 1 / (3*K (n (i+j)))

theorem Row.cost_step (r : Row a b n d) (i k : ℕ) :
    3 * cost n i (k+1) = 1 + 2^(d i) * cost n (i+1) k := by
  have pos := (r.point i).score r.escape
  unfold cost
  rw [sum_range_succ',Nat.add_zero]
  have q : (∑ j ∈ range k, 1/(3*K (n (i+(j+1))))) =
      ∑ j ∈ range k, 1/(3*K (n (i+1+j))) := by
    apply sum_congr rfl
    intro j _
    rw [show i+(j+1)=i+1+j by omega]
  rw [q]
  rw [r.step i]
  field_simp
  ring

theorem Row.budget (r : Row a b n d) (p : Point a (b+i) x) (k : ℕ) :
    K (n i) * (∑ j ∈ range k, 1 / (3*K (syracuse^[j] x))) ≤ cost n i k := by
  apply mul_le_mul_of_nonneg_left _ ((r.point i).score r.escape).le
  refine sum_le_sum fun j _ => ?_
  have t := r.least _ _ (p.iter j)
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) ((r.point _).score r.escape))
    (mul_le_mul_of_nonneg_left t (by norm_num))

/-- A local upper bound on the normalized reciprocal sums controls the
    integer defect regardless of how far away the two minima merge. -/
theorem Row.defect (r : Row a b n d) (p : At a b n i x 0)
    {B : ℝ} (upper : ∀ k, cost n (i+1) k ≤ B) :
    (2:ℝ)^d i * (3/4-B) ≤ 3*(x:ℝ)+1-2^d i*(n (i+1):ℝ) ∧
    3*(x:ℝ)+1-2^d i*(n (i+1):ℝ) ≤ 2^d i*B := by
  have xp : Point a (b+↑(i+1)) (syracuse x) := p.1.iter 1
  have yp := r.point (i+1)
  obtain ⟨k,hit⟩ := exists_syracuse_common_hit_of_same_oddOffset xp.odd yp.odd xp.phase yp.phase
  have late : syracuse^[k+4] (syracuse x) = syracuse^[k+4] (n (i+1)) := by
    rw [Nat.add_comm k,iterate_add_apply,iterate_add_apply,hit]
  have eq : K (n (i+1)) = 3/(2:ℝ)^d i*K x := by
    rw [p.2,pow_zero,one_mul,r.step]
  have q := shortcutLimitScore_syracuse_affine_defect_eq_of_common_hit p.1.odd yp.odd
    (p.1.phase.hasUnboundedOrbit r.escape) (yp.phase.hasUnboundedOrbit r.escape) eq late
  have fac : 3*K x = (2:ℝ)^d i*K (n (i+1)) := by rw [eq]; field_simp
  change 3*(x:ℝ)+1-2^d i*(n (i+1):ℝ) = 3*K x*_ at q
  rw [fac,sum_sub_distrib,mul_assoc,mul_sub] at q
  have ub := (r.budget xp (k+4)).trans (upper _)
  have lo := yp.four r.escape k
  have up : spend (n (i+1)) (k+4) ≤ B := (r.budget yp (k+4)).trans (upper _)
  have non : 0 ≤ K (n (i+1)) * ∑ j ∈ range (k+4), 1/(3*K (syracuse^[j] (syracuse x))) := by
    apply mul_nonneg (yp.score r.escape).le
    refine sum_nonneg fun j _ => ?_
    have := (xp.iter j).score r.escape
    positivity
  unfold spend at up lo
  rw [q]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [lo,ub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [up,non]

#print axioms Point.spend_step
#print axioms Point.four
#print axioms Row.cost_step
#print axioms Row.budget
#print axioms Row.defect

end CollatzConjecture.HLPhaseBudget
