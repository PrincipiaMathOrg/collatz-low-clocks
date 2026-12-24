import Collatz.Ledger.HLPhaseCap
import Collatz.Ledger.ShortcutCriticalEntryTail
import Collatz.Ledger.MinimumScoreSyracuseTelescope

/-!
# Uniform convergence of the height-to-score ratio on late odd phases

The entire forward orbit of each late visitor stays high. Apply
the uniform dyadic correction bound before passing to the score.
-/

namespace CollatzConjecture.HLRatio

open Function Erdos1135.Tao HLPhaseBudget Filter

variable {a x y i j k n : ℕ} {b c : ℤ}

noncomputable def pos (x : ℕ) : ℝ := x / K x

structure Best (a : ℕ) (b : ℤ) (x : ℕ) : Prop where
  point : Point a b x
  least : ∀ y, Point a b y → pos x ≤ pos y

theorem step (p : Point a b x) (u : HasUnboundedOrbit a) :
    pos (syracuse x)-pos x = 1/(3*K x) :=
  shortcutLimitScore_syracuse_normalized_step p.odd (p.phase.hasUnboundedOrbit u)

theorem gain (p : Point a b x) (u : HasUnboundedOrbit a) :
    pos x < pos (syracuse x) := by
  have := p.score u
  exact sub_pos.mp ((step p u).symm ▸ (by positivity : 0 < 1/(3*K x)))

theorem lt_one (p : Point a b x) (u : HasUnboundedOrbit a) : pos x < 1 :=
  (gain p u).trans_le ((div_le_one (p.next.score u)).mpr
    (shortcutLimitScore_ge_start p.next.odd.pos (p.next.phase.hasUnboundedOrbit u)))

theorem floor (u : HasUnboundedOrbit a) (k : ℕ) :
    ∃ d : ℤ, ∀ {b x}, d ≤ b → ShortcutOddOffset a x b → k ≤ x := by
  induction k with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨d,p⟩ := ih
    by_cases h : ∃ c, ShortcutOddOffset a k c
    · obtain ⟨c,w⟩ := h
      refine ⟨max d (c+1),?_⟩
      intro b x l v
      have := p (b:=b) (by omega) v
      by_contra t
      have e : x=k := by omega
      subst x
      have := shortcutOddOffset_unique u w v
      omega
    refine ⟨d,?_⟩
    intro b x l v
    have := p l v
    by_contra t
    have e : x=k := by omega
    exact h ⟨b,e ▸ v⟩

noncomputable def loss (k : ℕ) :=
  300 * (99 / 50 : ℝ)^10 * (99 / 100 : ℝ)^k

theorem lower (u : HasUnboundedOrbit a) (p : Point a b x)
    (hi : ∀ j : ℕ, 2^k ≤ shortcutStep^[j] x) :
    Real.exp (-loss k) ≤ pos x := by
  have s : K x ≤ x*Real.exp (loss k) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m,rfl⟩
    have q := shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower p.odd.pos
      (p.phase.hasUnboundedOrbit u) (a:=k) (k:=m) (fun j _ => hi j)
    change shortcutEndpointScore m x ≤ (x:ℝ)*Real.exp (loss k)
    rw [shortcutEndpointScore,shortcutHeight_eq_coefficient_mul_exp p.odd.pos]
    rw [show (2:ℝ)^m * ((x:ℝ)*(3^shortcutOddCount m x/2^m)*Real.exp
        (∑ i ∈ Finset.range m, shortcutLogCorrection (shortcutStep^[i] x))) /
        3^shortcutOddCount m x =
        x*Real.exp (∑ i ∈ Finset.range m, shortcutLogCorrection (shortcutStep^[i] x)) by
          field_simp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr q) (by positivity)
  rw [pos,Real.exp_neg,le_div_iff₀ (p.score u),inv_mul_le_iff₀ (Real.exp_pos _)]
  rwa [mul_comm]

theorem late (u : HasUnboundedOrbit a) {R : ℝ} (r : R < 1) :
    ∃ d : ℤ, ∀ {b x}, d ≤ b → Point a b x → R < pos x := by
  have m : Tendsto loss atTop (nhds 0) := by
    simpa only [mul_zero] using!
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 99/100)
        (by norm_num)).const_mul (300 * (99 / 50 : ℝ)^10)
  have v : Tendsto (fun k => Real.exp (-loss k)) atTop (nhds 1) := by
    simpa only [neg_zero,Real.exp_zero] using m.neg.rexp
  obtain ⟨k,l⟩ := (v.eventually (Ioi_mem_nhds r)).exists
  obtain ⟨d,q⟩ := floor u (2^k)
  refine ⟨d,?_⟩
  intro b x t p
  exact lt_of_lt_of_le l (lower u p (k:=k) fun j =>
    q (b:=b+shortcutOddCount j x) (by omega) ((shortcutOddOffset_iff_of_iterate j).mpr p.phase))

#print axioms step
#print axioms gain
#print axioms lt_one
#print axioms floor
#print axioms lower
#print axioms late

end CollatzConjecture.HLRatio
