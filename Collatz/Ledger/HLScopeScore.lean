import Collatz.Ledger.MinimumScoreDownstream
import Collatz.Ledger.ShortcutEndpointStabilization

/-!
# A global least escape score for comparisons with arbitrary clocks

The minimizer competes against all positive escaping inputs, including
multiples of three. A strict improvement in the incoming coefficient at
any common endpoint is enough. The cofinal comparison theorem below
also applies when there is no merger and the affine slopes tend to zero.
-/

namespace CollatzConjecture.HLScopeScore

open Function Finset Filter

/-- No unit restriction on the comparison starts. -/
structure Least (m : ℕ) : Prop where
  pos : 0 < m
  escapes : HasUnboundedOrbit m
  minimal : ∀ y, 0 < y → HasUnboundedOrbit y →
    shortcutLimitScore m ≤ shortcutLimitScore y

variable {m y : ℕ}

theorem exists_weighted (w : ℕ → ℝ) (hw : ∀ n, 1 ≤ w n)
    {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ m : ℕ, 0 < m ∧ HasUnboundedOrbit m ∧ ∀ y, 0 < y → HasUnboundedOrbit y →
      w m * shortcutLimitScore m ≤ w y * shortcutLimitScore y := by
  classical
  let score (k : ℕ) := w k * shortcutLimitScore k
  have ge (k : ℕ) (hk : 0 < k) (he : HasUnboundedOrbit k) : (k : ℝ) ≤ score k := by
    have b := shortcutLimitScore_ge_start hk he
    exact b.trans (le_mul_of_one_le_left ((Nat.cast_nonneg k).trans b) (hw k))
  obtain ⟨B,hB⟩ := exists_nat_gt (score n)
  let S := (range (B+1)).filter fun k => 0 < k ∧ HasUnboundedOrbit k
  have hnb : n ≤ B := by exact_mod_cast ((ge n hn hu).trans hB.le)
  have ns : n ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),hn,hu⟩
  obtain ⟨m,ms,least⟩ := exists_min_image S score ⟨n,ns⟩
  obtain ⟨_,hm,he⟩ := mem_filter.mp ms
  refine ⟨m,hm,he,?_⟩
  intro y hy hye
  by_cases le : y ≤ B
  · exact least y (mem_filter.mpr ⟨mem_range.mpr (by omega),hy,hye⟩)
  have gt : (B:ℝ) ≤ y := by exact_mod_cast (lt_of_not_ge le).le
  exact (least n ns).trans (hB.le.trans (gt.trans (ge y hy hye)))

theorem exists_least {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ m, Least m := by
  obtain ⟨m,hm,he,h⟩ := exists_weighted (fun _ => 1) (fun _ => le_rfl) hn hu
  exact ⟨m,hm,he,by simpa using h⟩

theorem Least.score_pos (hm : Least m) : 0 < shortcutLimitScore m :=
  lt_of_lt_of_le (by exact_mod_cast hm.pos : (0:ℝ) < m)
    (shortcutLimitScore_ge_start hm.pos hm.escapes)

theorem Least.incoming {i j : ℕ} (hm : Least m) (hy : 0 < y)
    (hit : shortcutStep^[j] y = shortcutStep^[i] m) :
    2^i * 3^shortcutOddCount j y ≤ 2^j * 3^shortcutOddCount i m := by
  have he : HasUnboundedOrbit y := by
    apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit y).mpr
    intro hb
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit m).mp hm.escapes
      ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hit).mp hb)
  exact (shortcutLimitScore_le_iff_gain_le_of_common_hit hm.pos hm.escapes hy hit).mp
    (hm.minimal _ hy he)

theorem Least.critical (hm : Least m) (i : ℕ) :
    2^i ≤ 3^shortcutOddCount i m := by
  obtain ⟨t,ht⟩ := exists_collatzIterate_eq_shortcutIterate i m
  have hy : 0 < shortcutStep^[i] m := ht ▸ iterate_collatzStep_pos hm.pos t
  simpa [shortcutOddCount] using hm.incoming (i:=i) (j:=0) hy rfl

theorem Least.odd (hm : Least m) : Odd m := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have h := hm.critical 1
  simp [shortcutOddCount,he] at h

/-- Boundedness at arbitrarily late output clocks suffices.
The clocks need not be the returns of a single finite graph. -/
theorem limit_le {K : ℝ} (hy : 0 < y)
    (h : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ j ≥ n, shortcutEndpointScore j y ≤ K + ε) :
    HasUnboundedOrbit y ∧ shortcutLimitScore y ≤ K := by
  have bound (i : ℕ) : shortcutEndpointScore i y ≤ K := by
    by_contra! gt
    obtain ⟨j,hj,hc⟩ := h ((shortcutEndpointScore i y - K)/2) (by linarith) i
    linarith only [gt,(shortcutEndpointScore_mono y hj),hc]
  refine ⟨(hasUnboundedOrbit_iff_not_hasBoundedOrbit y).mpr ?_,?_⟩
  · intro hb
    obtain ⟨i,hi⟩ :=
      ((tendsto_shortcutEndpointScore_atTop_of_bounded hy hb).eventually_gt_atTop K).exists
    exact (not_lt_of_ge (bound i)) hi
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    exact bound i

/-- Actual gain pulled back to the initial point. -/
noncomputable def pull (i x : ℕ) : ℝ :=
  2^i / 3^shortcutOddCount i x

theorem pull_pos (i x : ℕ) : 0 < pull i x := by
  unfold pull
  positivity

theorem score_eq_pull (i x : ℕ) :
    shortcutEndpointScore i x = pull i x * (shortcutStep^[i] x : ℝ) := by
  unfold shortcutEndpointScore pull
  ring

theorem endpoint_le (hp : 0 < m) (he : HasUnboundedOrbit m) (i : ℕ) :
    shortcutEndpointScore i m ≤ shortcutLimitScore m :=
  le_csSup (bddAbove_shortcutEndpointScore_of_unbounded hp he) (Set.mem_range_self i)

theorem small_pull (hp : 0 < m) (he : HasUnboundedOrbit m) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i : ℕ in atTop, pull i m < ε := by
  have esc : ∀ B, ∃ k, B < shortcutStep^[k] m := by
    by_contra! bad
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit m).mp he)
      ((hasBoundedOrbit_iff_shortcutBound m).mpr bad)
  obtain ⟨B,hB⟩ := exists_nat_gt (shortcutLimitScore m / ε)
  obtain ⟨n,_,hn⟩ := exists_last_visit_of_unbounded (le_max_left m B) esc
  filter_upwards [eventually_gt_atTop n] with i hi
  have ht : (B:ℝ) < shortcutStep^[i] m := by
    exact_mod_cast lt_of_le_of_lt (le_max_right m B) (hn i hi)
  have u := (div_lt_iff₀ hε).mp (hB.trans ht)
  have v := endpoint_le hp he i
  rw [score_eq_pull] at v
  by_contra! bad
  have hmul := mul_le_mul_of_nonneg_right bad (Nat.cast_nonneg (α:=ℝ) (shortcutStep^[i] m))
  nlinarith only [u,v,hmul]

/-- At matching actual clocks the endpoint comparison can have any
positive scale. The ratio of the two gains converts it to A. The
additive error is measured in old coordinates, with a fixed upper
bound and no lower bound. -/
def Cofinal (m y : ℕ) (A C : ℝ) : Prop :=
  ∀ n : ℕ, ∃ i j : ℕ, n ≤ i ∧ n ≤ j ∧ ∃ a : ℝ, 0 < a ∧
    pull j y * a = A * pull i m ∧
    (shortcutStep^[j] y : ℝ) ≤ a * ((shortcutStep^[i] m : ℝ) + C)

theorem Cofinal.transfer {A C : ℝ} (h : Cofinal m y A C) (hp : 0 < m)
    (he : HasUnboundedOrbit m) (hy : 0 < y) (ha : 0 ≤ A) (hc : 0 ≤ C) :
    HasUnboundedOrbit y ∧ shortcutLimitScore y ≤ A * shortcutLimitScore m := by
  apply limit_le hy
  intro ε hε n
  have den : 0 < A*C+1 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (small_pull hp he (div_pos hε den))
  obtain ⟨i,j,hi,hj,a,_,b,e⟩ := h (max n N)
  have ps := hN i ((le_max_right _ _).trans hi)
  have pos := pull_pos i m
  have small : A*C * pull i m ≤ ε := by
    have := (lt_div_iff₀ den).mp ps
    nlinarith
  refine ⟨j,(le_max_left _ _).trans hj,?_⟩
  calc
    shortcutEndpointScore j y = pull j y * (shortcutStep^[j] y : ℝ) := score_eq_pull _ _
    _ ≤ pull j y * (a * ((shortcutStep^[i] m : ℝ) + C)) :=
      mul_le_mul_of_nonneg_left e (pull_pos _ _).le
    _ = A * shortcutEndpointScore i m + A*C * pull i m := by
      rw [← mul_assoc,b,score_eq_pull]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (endpoint_le hp he i) ha) small

theorem Least.no_cofinal {A C : ℝ} (hm : Least m) (hy : 0 < y)
    (ha : 0 ≤ A) (hs : A < 1) (hc : 0 ≤ C) : ¬ Cofinal m y A C := by
  intro h
  obtain ⟨hu,hle⟩ := h.transfer hm.pos hm.escapes hy ha hc
  exact (not_lt_of_ge (hm.minimal _ hy hu))
    (hle.trans_lt (mul_lt_of_lt_one_left hm.score_pos hs))

#print axioms exists_weighted
#print axioms exists_least
#print axioms Least.incoming
#print axioms Least.critical
#print axioms Least.odd
#print axioms Cofinal.transfer
#print axioms Least.no_cofinal

end CollatzConjecture.HLScopeScore
