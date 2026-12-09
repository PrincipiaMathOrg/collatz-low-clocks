import Collatz.Community.Routes.OddNegativePotential

/-!
# Automatic negative-part control for signed dual supersolutions

Every signed weighted supersolution of the actual shortcut inverse-parent
inequality, with rewards bounded by n^(-3/2), nonnegative rewards at
residue two, and nonnegative potential at EVEN labels, has summable
negative part. Its full high tail is uniformly bounded by
  1024 (8/5) (R+1)^(-5/32).
The cutoff is uniform over the whole functional class. The exact adapter
from bounded stationary p and an actual dual potential is proved, including
zero-profile labels. Actual odd-parent chains and canonical all-one paths
are derived, rather than assumed. A nontrivial signed example is checked.

The final control_verified theorem proves EXACTLY the registered Control
statement. It depends only on definitions from the route draft and standard
axioms, never on its open registration theorem. Generic inverse unrolling
and the least nonnegative Bellman potential remain with their owners.
This is not itself the unresolved low-charge persistence/flux estimate or
a proof of either global Collatz obligation.
-/

namespace CollatzConjecture.OddNegativeRoots

open Function FirstHitOddWords OddNegativeBase

/-- Every actual exponent-one word between odd endpoints is a canonical
first hit: the shortcut orbit strictly increases throughout that word. -/
theorem firstHitWord_of_ones_affine {j r y : ℕ}
    (hw : AffineWord (List.replicate j 1) r y) (hy : Odd y) :
    FirstHitWord y r (List.replicate j 1) := by
  have hpos : ∀ a ∈ List.replicate j 1, 0 < a := by
    intro a ha
    have he := List.eq_of_mem_replicate ha
    omega
  have hr : Odd r := positive_affineWord_source_odd hw hpos hy
  have hhit : shortcutStep^[j] r = y := by
    simpa using InitialSiblingMerger.shortcut_of_affineWord hw hpos
  have hall : AllOddShortcutPrefix j r :=
    allOddShortcutPrefix_of_dvd_add_one (FewNonOneRuns.ones_divides hw)
  have hmono : StrictMonoOn (fun t => shortcutStep^[t] r) (Set.Iic j) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro t ht
    have hodd := hall t ht
    have hmod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hodd)
    change shortcutStep^[t] r < shortcutStep^[t + 1] r
    rw [iterate_succ_apply', shortcutStep, ite_eq_right hodd]
    omega
  refine ⟨hr, hy, hpos, hw, ?_⟩
  intro t ht
  have htj : t < j := by simpa using ht
  have hlt := hmono htj.le (le_refl j) htj
  dsimp only at hlt
  rw [hhit] at hlt
  exact hlt.ne

theorem negativePart_le_of_potential_le {Ψ : ℕ → ℝ} {x y : ℕ}
    (h : Ψ x ≤ Ψ y) : negativePart Ψ y ≤ negativePart Ψ x :=
  max_le_max (neg_le_neg h) le_rfl

/-- At a terminal odd reverse-unit root, the potential is bounded directly
by its own signed reward and the nonnegative even contribution. -/
theorem terminal_negative_bound {W Ψ : ℕ → ℝ} (hS : Supersolution W Ψ)
    {y : ℕ} (hy : 0 < y) (hroot : y % 3 ≠ 2) :
    negativePart Ψ y ≤ (y : ℝ) ^ (-3 / 2 : ℝ) := by
  have hineq := hS.inequality y hy
  rw [ite_eq_right hroot] at hineq
  have heven := hS.even_nonneg y
  have hreward := hS.reward_bound y hy
  have hlower := neg_abs_le (W y)
  unfold negativePart
  apply max_le
  · linarith
  · exact Real.rpow_nonneg (Nat.cast_nonneg y) _

/-- The signed reward in residue two cannot increase the negative part
when passing from its actual odd parent to the target. -/
theorem negativePart_parent_bound {W Ψ : ℕ → ℝ} (hS : Supersolution W Ψ)
    {y : ℕ} (hy : 0 < y) (hres : y % 3 = 2) :
    negativePart Ψ y ≤ negativePart Ψ ((2 * y - 1) / 3) := by
  have hineq := hS.inequality y hy
  rw [ite_eq_left hres] at hineq
  have heven := hS.even_nonneg y
  have hreward := hS.reward_two_nonneg y hy hres
  apply negativePart_le_of_potential_le
  linarith

/-- Every odd target's negative part is controlled by a genuine root that
reaches it through a canonical exponent-one word. -/
theorem root_witness {W Ψ : ℕ → ℝ} (hS : Supersolution W Ψ)
    {y : ℕ} (hy : 0 < y) (hodd : Odd y) :
    ∃ r j, FirstHitWord y r (List.replicate j 1) ∧
      negativePart Ψ y ≤ (r : ℝ) ^ (-3 / 2 : ℝ) := by
  revert hy hodd
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro hy hodd
    by_cases hres : y % 3 = 2
    · let x := (2 * y - 1) / 3
      have hymod := Nat.odd_iff.mp hodd
      have hyfive : 5 ≤ y := by omega
      have hxstep : 2 * y = 3 * x + 1 := by dsimp [x]; omega
      have hxpos : 0 < x := by omega
      have hxlt : x < y := by omega
      have hxodd : Odd x := by rw [Nat.odd_iff]; omega
      obtain ⟨r, j, hw, hbound⟩ := ih x hxlt hxpos hxodd
      have hlast : AffineWord [1] x y :=
        .cons (by simpa only [pow_one] using hxstep) (.nil _)
      have hword : AffineWord (List.replicate (j + 1) 1) r y := by
        have hh := ForwardWordPhases.affineWord_append hw.2.2.2.1 hlast
        simpa only [List.replicate_add, List.replicate_one] using hh
      refine ⟨r, j + 1, firstHitWord_of_ones_affine hword hodd, ?_⟩
      exact (negativePart_parent_bound hS hy hres).trans hbound
    · refine ⟨y, 0, ?_, terminal_negative_bound hS hy hres⟩
      exact firstHitWord_of_ones_affine (.nil y) hodd

#print axioms firstHitWord_of_ones_affine
#print axioms terminal_negative_bound
#print axioms root_witness

end CollatzConjecture.OddNegativeRoots

namespace CollatzConjecture.OddNegativeTail

open Finset OddNegativeBase
open scoped BigOperators

theorem negativePart_nonneg (Ψ : ℕ → ℝ) (n : ℕ) :
    0 ≤ negativePart Ψ n := le_max_right _ _

theorem negativePart_zero_even {W Ψ : ℕ → ℝ}
    (hS : Supersolution W Ψ) {y : ℕ} (hy : Even y) :
    negativePart Ψ y = 0 := by
  obtain ⟨n, rfl⟩ := hy
  apply max_eq_right
  exact neg_nonpos.mpr (by simpa only [two_mul] using hS.even_nonneg n)

private theorem finite_negative_tail_of_unit_witness {W Ψ : ℕ → ℝ}
    (hS : Supersolution W Ψ) {R : ℕ} (hR : 1 ≤ R)
    (Y : Finset ℕ) (hY : ∀ y ∈ Y, R ≤ y)
    (hroot : ∀ y ∈ Y, Odd y → ∃ r j : ℕ,
      FirstHitOddWords.FirstHitWord y r (List.replicate j 1) ∧
        negativePart Ψ y ≤ (r : ℝ) ^ (-3 / 2 : ℝ)) :
    ∑ y ∈ Y, negativePart Ψ y ≤
      1024 * (8 / 5 : ℝ) * ((R : ℝ) + 1) ^ (-5 / 32 : ℝ) := by
  classical
  let O := Y.filter Odd
  have exists_root (y : ℕ) : ∃ r j : ℕ,
      y ∈ O → FirstHitOddWords.FirstHitWord y r (List.replicate j 1) ∧
        negativePart Ψ y ≤ (r : ℝ) ^ (-3 / 2 : ℝ) := by
    by_cases hy : y ∈ O
    · obtain ⟨r, j, hr⟩ := hroot y (mem_filter.mp hy).1 (mem_filter.mp hy).2
      exact ⟨r, j, fun _ => hr⟩
    · exact ⟨0, 0, fun hy' => False.elim (hy hy')⟩
  choose root depth hroot using exists_root
  let F : Finset (ℕ × ℕ) := O.image (fun y => (root y, y))
  have hF : FewNonOnePhysical.Supported R 0 F := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    obtain ⟨hw, _⟩ := hroot y hy
    constructor
    · refine ⟨0, root y, List.replicate (depth y) 1, ?_, hw, ?_⟩
      · simp
      · simp [FewNonOneBase.nonOnes]
    · exact hY y (mem_filter.mp hy).1
  have hsum : ∑ y ∈ Y, negativePart Ψ y = ∑ y ∈ O, negativePart Ψ y := by
    symm
    apply sum_subset (filter_subset _ _)
    intro y hy hyo
    have he : Even y := Nat.not_odd_iff_even.mp (fun ho =>
      hyo (mem_filter.mpr ⟨hy, ho⟩))
    exact negativePart_zero_even hS he
  have hflux : ShallowPhysicalFlux.flux F =
      ∑ y ∈ O, (root y : ℝ) ^ (-3 / 2 : ℝ) := by
    unfold ShallowPhysicalFlux.flux
    rw [sum_image]
    intro y _ z _ he
    exact congrArg Prod.snd he
  calc
    ∑ y ∈ Y, negativePart Ψ y = ∑ y ∈ O, negativePart Ψ y := hsum
    _ ≤ ∑ y ∈ O, (root y : ℝ) ^ (-3 / 2 : ℝ) :=
      sum_le_sum (fun y hy => (hroot y hy).2)
    _ = ShallowPhysicalFlux.flux F := hflux.symm
    _ ≤ 1024 * FewNonOneBase.complexity 0 *
        ((R : ℝ) + 1) ^ (-1 / (4 * FewNonOneBase.complexity 0)) :=
      FewNonOnePhysical.flux_le hR hF
    _ = _ := by norm_num [FewNonOneBase.complexity, FewNonOneBase.beta]

/-- Uniform finite high-target tail bound for the signed negative part.
The actual supersolution inequalities supply the unit-word witnesses; no
summability, target multiplicity, or source-size premise is imposed. -/
theorem finite_negative_tail_le {W Ψ : ℕ → ℝ}
    (hS : Supersolution W Ψ) {R : ℕ} (hR : 1 ≤ R)
    (Y : Finset ℕ) (hY : ∀ y ∈ Y, R ≤ y) :
    ∑ y ∈ Y, negativePart Ψ y ≤
      1024 * (8 / 5 : ℝ) * ((R : ℝ) + 1) ^ (-5 / 32 : ℝ) := by
  apply finite_negative_tail_of_unit_witness hS hR Y hY
  intro y hy hodd
  apply OddNegativeRoots.root_witness hS _ hodd
  have hRy := hY y hy
  omega

#print axioms negativePart_nonneg
#print axioms negativePart_zero_even
#print axioms finite_negative_tail_le

end CollatzConjecture.OddNegativeTail

namespace CollatzConjecture.OddNegativeSummability

open scoped BigOperators
open Filter OddNegativeBase OddNegativeTail

theorem negativePart_zero_at_zero {W Ψ : ℕ → ℝ} (hS : Supersolution W Ψ) :
    negativePart Ψ 0 = 0 := by
  have hh : 0 ≤ Ψ 0 := by simpa only [mul_zero] using hS.even_nonneg 0
  unfold negativePart
  exact max_eq_right (by linarith)

/-- The actual supersolution assumptions force absolute summability of
the negative part; summability is not an additional input. -/
theorem negativePart_summable {W Ψ : ℕ → ℝ} (hS : Supersolution W Ψ) :
    Summable (negativePart Ψ) := by
  apply summable_of_sum_le (c := 1024 * (8 / 5 : ℝ) * (2 : ℝ) ^ (-5 / 32 : ℝ))
    (fun n => by unfold negativePart; exact le_max_right _ _)
  intro Y
  have hzero := negativePart_zero_at_zero hS
  by_cases h0 : 0 ∈ Y
  · have heq := Finset.sum_erase_add Y (negativePart Ψ) h0
    simp only [hzero, add_zero] at heq
    rw [← heq]
    simpa only [Nat.cast_one, one_add_one_eq_two] using
      finite_negative_tail_le hS (by norm_num : 1 ≤ (1 : ℕ)) (Y.erase 0)
        (fun n hn => by have hh := (Finset.mem_erase.mp hn).1; omega)
  · simpa only [Nat.cast_one, one_add_one_eq_two] using
      finite_negative_tail_le hS (by norm_num : 1 ≤ (1 : ℕ)) Y
        (fun n hn => by
          have hh : n ≠ 0 := by
            intro he
            subst n
            exact h0 hn
          omega)

/-- Every infinite high tail inherits the same uniform constant as the
finite physical bound. -/
theorem infinite_negative_tail_le {W Ψ : ℕ → ℝ} (hS : Supersolution W Ψ)
    {R : ℕ} (hR : 1 ≤ R) :
    (∑' y : ℕ, if R ≤ y then negativePart Ψ y else 0) ≤
      1024 * (8 / 5 : ℝ) * ((R : ℝ) + 1) ^ (-5 / 32 : ℝ) := by
  classical
  apply Real.tsum_le_of_sum_le
    (fun y => by
      change (0 : ℝ) ≤ (if R ≤ y then negativePart Ψ y else 0)
      split_ifs
      · exact negativePart_nonneg Ψ y
      · exact le_rfl)
  intro Y
  rw [← Finset.sum_filter]
  exact finite_negative_tail_le hS hR (Y.filter (fun y => R ≤ y))
    (fun y hy => (Finset.mem_filter.mp hy).2)

theorem tail_envelope_tendsto :
    Tendsto (fun R : ℕ =>
      1024 * (8 / 5 : ℝ) * ((R : ℝ) + 1) ^ (-5 / 32 : ℝ)) atTop (nhds 0) := by
  have hreal : Tendsto (fun x : ℝ => x ^ (-5 / 32 : ℝ)) atTop (nhds 0) := by
    simpa only [neg_div] using
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 32)
  have hcast : Tendsto (fun R : ℕ => ((R + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hp := hreal.comp hcast
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, mul_zero] using
    (tendsto_const_nhds.mul hp : Tendsto
      (fun R : ℕ => (1024 * (8 / 5 : ℝ)) * (((R + 1 : ℕ) : ℝ) ^ (-5 / 32 : ℝ)))
      atTop (nhds ((1024 * (8 / 5 : ℝ)) * 0)))

/-- For every actual supersolution, the infinite high negative-part tail
tends to zero along all natural cutoffs. -/
theorem negative_tail_tendsto {W Ψ : ℕ → ℝ} (hS : Supersolution W Ψ) :
    Tendsto (fun R : ℕ => ∑' y : ℕ, if R ≤ y then negativePart Ψ y else 0)
      atTop (nhds 0) := by
  apply squeeze_zero'
    (Filter.Eventually.of_forall (fun R => tsum_nonneg (fun y => by
      split_ifs
      · unfold negativePart; exact le_max_right _ _
      · exact le_rfl))) ?_ tail_envelope_tendsto
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
  exact infinite_negative_tail_le hS hR

/-- One epsilon cutoff works for every reward and every supersolution in
the stated class, rather than depending on their individual negative parts. -/
theorem uniform_epsilon_cutoff {eps : ℝ} (heps : 0 < eps) :
    ∃ R0 : ℕ, 1 ≤ R0 ∧ ∀ R : ℕ, R0 ≤ R → ∀ W Ψ : ℕ → ℝ,
      Supersolution W Ψ →
        (∑' y : ℕ, if R ≤ y then negativePart Ψ y else 0) < eps := by
  have hevent : ∀ᶠ R : ℕ in atTop,
      1024 * (8 / 5 : ℝ) * ((R : ℝ) + 1) ^ (-5 / 32 : ℝ) < eps :=
    tail_envelope_tendsto.eventually (Iio_mem_nhds heps)
  obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨max 1 R0, le_max_left _ _, ?_⟩
  intro R hR W Ψ hS
  have hRone : 1 ≤ R := (le_max_left 1 R0).trans hR
  have hRR0 : R0 ≤ R := (le_max_right 1 R0).trans hR
  exact (infinite_negative_tail_le hS hRone).trans_lt (hR0 R hRR0)

#print axioms negativePart_summable
#print axioms infinite_negative_tail_le
#print axioms negative_tail_tendsto
#print axioms uniform_epsilon_cutoff

end CollatzConjecture.OddNegativeSummability

/-!
The published stationary shortcut dual inequality is a signed weighted
supersolution on the actual parent graph.  Only the potential on even
labels is required to be nonnegative.
-/

namespace CollatzConjecture.OddNegativeStationaryAdapter

/-- Stationarity identifies the even parent's profile with its child's. -/
theorem stationary_even_parent {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (y : ℕ) :
    p (2 * y) = p y := by
  have he : Even (2 * y) := even_two_mul y
  have hsurv : shortcutSurvival 1 (2 * y) = 1 := by
    simp [shortcutSurvival, shortcutPrefixCorrection, shortcutLogCorrection, he]
  have hstep : shortcutStep (2 * y) = y :=
    shortcutStep_eq_iff_dual_parents.mpr (Or.inl rfl)
  simpa only [hsurv, hstep, one_mul] using hp (2 * y)

/-- The actual odd parent has exactly the survival-weighted child profile. -/
theorem stationary_odd_parent {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    {y : ℕ} (hy : y % 3 = 2) :
    p ((2 * y - 1) / 3) = shortcutSurvival 1 ((2 * y - 1) / 3) * p y := by
  have hstep : shortcutStep ((2 * y - 1) / 3) = y :=
    shortcutStep_eq_iff_dual_parents.mpr (Or.inr ⟨hy, rfl⟩)
  simpa only [hstep] using hp ((2 * y - 1) / 3)

/-- Inactive labels have inactive actual parents, including the odd parent
whenever it exists. -/
theorem stationary_zero_parents {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    {y : ℕ} (hy : p y = 0) :
    p (2 * y) = 0 ∧ (y % 3 = 2 → p ((2 * y - 1) / 3) = 0) := by
  refine ⟨(stationary_even_parent hp y).trans hy, ?_⟩
  intro hm
  rw [stationary_odd_parent hp hm, hy, mul_zero]

/-- Multiplying the published adjoint by the child profile gives the
unweighted sum of the actual weighted parent potentials. -/
theorem stationary_weighted_adjoint {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (φ : ℕ → ℝ) (y : ℕ) :
    p y * shortcutDualAdjoint φ y = p (2 * y) * φ (2 * y) +
      (if y % 3 = 2 then p ((2 * y - 1) / 3) * φ ((2 * y - 1) / 3) else 0) := by
  by_cases hm : y % 3 = 2
  · simp only [shortcutDualAdjoint, hm, ite_true, stationary_even_parent hp y,
      stationary_odd_parent hp hm]
    ring
  · simp [shortcutDualAdjoint, hm, stationary_even_parent hp y]

/-- The published reward has magnitude at most the three-halves source
weight, including its signed coefficient on the other residues. -/
theorem dualReward_abs_le (n : ℕ) :
    |shortcutDualReward (3 / 2) n| ≤ (n : ℝ) ^ (-3 / 2 : ℝ) := by
  have hc : |((if n % 3 = 2 then 1 else 0) - 1 / 3 : ℝ)| ≤ 1 := by
    split_ifs <;> norm_num
  rw [shortcutDualReward, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ))]
  calc
    _ ≤ 1 / (n : ℝ) ^ (3 / 2 : ℝ) :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring,
        Real.rpow_neg (Nat.cast_nonneg n), one_div]

/-- Bounded stationary profiles and actual published dual inequalities
produce the signed weighted supersolution used by the automatic odd-tail
theorems.  The potential is unrestricted on odd labels. -/
theorem stationary_supersolution {p φ : ℕ → ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hφ_even : ∀ n, 0 ≤ φ (2 * n))
    (hdual : ∀ n, 0 < n → 0 < p n →
      shortcutDualReward (3 / 2) n ≤ φ n - shortcutDualAdjoint φ n) :
    OddNegativeBase.Supersolution
      (fun n => p n * shortcutDualReward (3 / 2) n) (fun n => p n * φ n) := by
  constructor
  · intro n _
    rw [abs_mul, abs_of_nonneg (hbound n).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hbound n).2).trans (dualReward_abs_le n)
  · intro n _ hn
    apply mul_nonneg (hbound n).1
    simp only [shortcutDualReward, hn, ite_true]
    positivity
  · intro n
    exact mul_nonneg (hbound (2 * n)).1 (hφ_even n)
  · intro y hy
    by_cases hz : p y = 0
    · obtain ⟨he, ho⟩ := stationary_zero_parents hp hz
      by_cases hm : y % 3 = 2
      · simp [hz, he, hm, ho hm]
      · simp [hz, he, hm]
    · have hpos : 0 < p y := lt_of_le_of_ne (hbound y).1 (Ne.symm hz)
      have hh := mul_le_mul_of_nonneg_left (hdual y hy hpos) (hbound y).1
      rw [mul_sub, stationary_weighted_adjoint hp φ y] at hh
      linarith only [hh]

end CollatzConjecture.OddNegativeStationaryAdapter

namespace CollatzConjecture.OddNegativeExample

open OddNegativeBase

noncomputable def charge : ℝ := (3 : ℝ) ^ (-3 / 2 : ℝ)
noncomputable def reward (n : ℕ) : ℝ := if n = 3 then -charge else 0
noncomputable def potential (n : ℕ) : ℝ := if n = 3 ∨ n = 5 then -charge else 0

theorem charge_pos : 0 < charge := Real.rpow_pos_of_pos (by norm_num) _

theorem potential_even_zero (n : ℕ) : potential (2 * n) = 0 := by
  simp [potential, show 2 * n ≠ 3 by omega, show 2 * n ≠ 5 by omega]

theorem potential_nonpos (n : ℕ) : potential n ≤ 0 := by
  unfold potential
  split_ifs <;> linarith [charge_pos]

/-- The functional class genuinely permits negative odd values. This is
an admissible signed example, not an escaping Collatz orbit. -/
theorem example_supersolution : Supersolution reward potential := by
  constructor
  · intro n _hn
    by_cases hn : n = 3
    · subst n
      change |-charge| ≤ charge
      rw [abs_neg, abs_of_pos charge_pos]
    · simp only [reward, ite_eq_right hn, abs_zero]
      positivity
  · intro n _hn hmod
    have hne : n ≠ 3 := by intro he; subst n; norm_num at hmod
    simp [reward, hne]
  · intro n
    rw [potential_even_zero]
  · intro y _hy
    by_cases h3 : y = 3
    · subst y
      norm_num [reward, potential]
    by_cases h5 : y = 5
    · subst y
      norm_num [reward, potential]
    rw [reward, ite_eq_right h3, potential_even_zero,
      show potential y = 0 by simp [potential, h3, h5], zero_add, zero_add]
    split_ifs
    · exact potential_nonpos _
    · exact le_rfl

theorem negative_odd_values : potential 3 < 0 ∧ potential 5 < 0 := by
  simp only [potential, true_or, ite_eq_left, or_true]
  constructor <;> linarith [charge_pos]

#print axioms example_supersolution
#print axioms negative_odd_values

end CollatzConjecture.OddNegativeExample

namespace CollatzConjecture.OddNegativePotentialControl

open Filter OddNegativeBase

/-- A complete proof of the EXACT registered target. The registration
draft's open theorem is never used by this proof. -/
theorem control_verified : Routes.OddNegativePotential.Control := by
  unfold Routes.OddNegativePotential.Control
  refine ⟨?_, ?_, ?_⟩
  · intro W Ψ hS
    refine ⟨?_, OddNegativeSummability.negativePart_summable hS, ?_, ?_⟩
    · intro R hR Y hY
      exact OddNegativeTail.finite_negative_tail_le hS hR Y hY
    · intro R hR
      exact OddNegativeSummability.infinite_negative_tail_le hS hR
    · exact OddNegativeSummability.negative_tail_tendsto hS
  · intro ε hε
    exact OddNegativeSummability.uniform_epsilon_cutoff hε
  · intro p φ hbound hp hφ hdual
    exact OddNegativeStationaryAdapter.stationary_supersolution hbound hp hφ hdual

/-- Direct actual-profile consumer: no negative-part summability premise
is needed in addition to the stated stationary and dual equations. -/
theorem stationary_negative_tail {p φ : ℕ → ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hφ : ∀ n, 0 ≤ φ (2 * n))
    (hdual : ∀ n, 0 < n → 0 < p n →
      shortcutDualReward (3 / 2) n ≤ φ n - shortcutDualAdjoint φ n) :
    Summable (negativePart (fun n => p n * φ n)) ∧
      ∀ R : ℕ, 1 ≤ R →
        (∑' n : ℕ, if R ≤ n then negativePart (fun n => p n * φ n) n else 0) ≤
          1024 * (8 / 5 : ℝ) * ((R : ℝ) + 1) ^ (-5 / 32 : ℝ) := by
  have hS := OddNegativeStationaryAdapter.stationary_supersolution hbound hp hφ hdual
  exact ⟨OddNegativeSummability.negativePart_summable hS,
    fun _ hR => OddNegativeSummability.infinite_negative_tail_le hS hR⟩

#print axioms control_verified
#print axioms stationary_negative_tail

end CollatzConjecture.OddNegativePotentialControl
