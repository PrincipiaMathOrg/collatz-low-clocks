import Collatz.Community.Ledger.EscapingComponentShellFrontier
import Collatz.Community.Ledger.UniformLandingFloor
import Collatz.Community.Ledger.IntegerTritTrace

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# Summable normalized delays for stationary harmonic contrast

Builds directly on Christian Kudeba's StationaryShellConcentration,
StationaryShellFrontier and EscapingComponentShellFrontier (n-43ae3f0bb1),
Anton's stationary campaign and HarmonicShortcut, and the project's port
of Lech Mazur's work through the community landing and trit results.

* maximal_population: for every invariant predicate with density D,
  its count on [1,N] is at most B*N*D, with one constant for all
  predicates and all N. In particular this controls each component.
* contrast_by_population: if p is harmonic-stationary and its support
  has count at most D*N, at least member a >= 16 there is a cutoff X
  with X*p(a) <= 16*a^2*D and 168*a*C(X) >= p(a).
* component_witness, witness_bound and witness_series: on each actual
  escaping component with least label a, let X_a be the FIRST X >= a
  with 168*a*C(X) >= c, for an absolute c>0. Then X_a/a^2 is bounded
  by an absolute multiple of the component's density, and summable over
  all such least representatives. The density is constructed internally.
* witness_tail supplies an explicit upper estimate beyond 2*3^L
  in terms of the landing, survival and trit oscillation constants.

A necessary sign condition. Neither a uniform upper bound contradicting
these witnesses nor the absence of escaping components is claimed.
-/

namespace CollatzConjecture.Ceiling.ComponentContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A maximal inequality for invariant sets

Each eligible member up to R has a disjoint initial landing cell,
and every start of that cell belongs to the same set.
-/

def ClosedUnderSteps (P : ℕ → Prop) : Prop :=
  ∀ n : ℕ, P n ↔ P (shortcutStep n)

noncomputable def eligibleMembers (P : ℕ → Prop) (R : ℕ) :=
  (Icc 1 R).filter fun n => P n ∧ Odd n ∧ ¬3 ∣ n

noncomputable def population (P : ℕ → Prop) (R : ℕ) :=
  (Icc 1 R).filter P

variable {P : ℕ → Prop} {D : ℝ}

lemma ClosedUnderSteps.doubles (p : ClosedUnderSteps P) (n : ℕ) :
    P (2*n) ↔ P n := by
  rw [p (2*n),shortcutStep,ite_eq_left (even_two_mul n),Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

lemma ClosedUnderSteps.standard (p : ClosedUnderSteps P) (n : ℕ) :
    P n ↔ P (collatzStep n) := by
  rcases Nat.even_or_odd n with e|o
  · simpa only [shortcutStep,collatzStep,e,ite_true] using p n
  have t : collatzStep n = 2*T n := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]
  rw [t,p.doubles]
  exact p n

lemma ClosedUnderSteps.at_landing (p : ClosedUnderSteps P)
    (q : firstOddLanding R n = some a) (l : P a) : P n := by
  obtain ⟨i,rfl,-⟩ := cell_iff.mp q
  clear q
  induction i generalizing n with
  | zero => exact l
  | succ i ih =>
    rw [Function.iterate_succ_apply] at l
    exact (p.standard n).mpr (ih l)

lemma ClosedUnderSteps.density (p : ClosedUnderSteps P) :
    ∃ d : ℝ, Tendsto (positiveStartsFraction P) atTop (𝓝 d) := by
  obtain ⟨d,q,_⟩ := odd_limit p.doubles 0 (fun x _ => (p x).symm)
  exact ⟨d,q⟩

lemma population_rate (P : ℕ → Prop) (N : ℕ) :
    (↑(population P N).card : ℝ)/N = positiveStartsFraction P N := by
  have t : Icc 1 N = Ico 1 (N+1) := by ext;simp
  rw [population,← sum_boole,t,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [sum_boole,positiveStartsFraction,add_comm 1]

lemma cell_union_le (p : ClosedUnderSteps P) (R N : ℕ) :
    (∑ a ∈ eligibleMembers P R,
      positiveStartsFraction (fun x => firstOddLanding R x = some a) N) ≤
        positiveStartsFraction P N := by
  simp_rw [← population_rate,population,← sum_boole]
  rw [← sum_div,sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  by_cases e : ∃ a ∈ eligibleMembers P R, firstOddLanding R x = some a
  · obtain ⟨a,t,q⟩ := e
    rw [sum_eq_single_of_mem a t,ite_eq_left q,
      ite_eq_left (p.at_landing q (mem_filter.mp t).2.1)]
    intro b _ v
    exact ite_eq_right (fun g => v (Option.some.inj (g.symm.trans q)))
  refine le_trans (b:=(0:ℝ)) (le_of_eq (sum_eq_zero fun a l => ?_)) (ite_nonneg zero_le_one le_rfl)
  exact ite_eq_right fun q => e ⟨a,l,q⟩

theorem eligible_members_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ P, ClosedUnderSteps P → ∀ D : ℝ,
      Tendsto (positiveStartsFraction P) atTop (𝓝 D) → ∀ R,
        ((eligibleMembers P R).card:ℝ) ≤ A*R*D := by
  obtain ⟨A,w,h,t⟩ := uniform_cells
  refine ⟨A,h,fun P p D d R => ?_⟩
  have b : ∑ a ∈ eligibleMembers P R, w R a ≤ D :=
    le_of_tendsto_of_tendsto' (tendsto_finsetSum
      (f:=fun a => positiveStartsFraction (fun x => firstOddLanding R x = some a))
      _ (fun a _ => (t R a).1)) d (cell_union_le p R)
  have f (a : ℕ) (u : a ∈ eligibleMembers P R) : 1 ≤ A*R*w R a := by
    obtain ⟨l,_,o,z⟩ := mem_filter.mp u
    exact (t R a).2.2 o z (mem_Icc.mp l).2
  have j := sum_le_sum f
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at j
  exact j.trans (mul_le_mul_of_nonneg_left b (by positivity))

end CollatzConjecture.Ceiling.ComponentContrast

namespace CollatzConjecture.Ceiling.ComponentContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Uniform including all dyadic multiples and all multiples of 3

For an odd member n divisible by 3 use 4n+1. Its third shortcut
lands at the first shortcut of n and its residue is 1 mod 3.
-/

variable {P : ℕ → Prop} {D : ℝ}

lemma ClosedUnderSteps.lift (p : ClosedUnderSteps P) (o : Odd n) :
    P n ↔ P (4*n+1) := by
  have t : shortcutStep (4*n+1) = 2*(2*shortcutStep n) := by
    have q : ¬ Even (4*n+1) := by rw [Nat.even_iff];omega
    rw [shortcutStep,ite_eq_right q,shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
    have := Nat.odd_iff.mp o
    omega
  rw [p (4*n+1),t,p.doubles,p.doubles,p n]

lemma population_step (p : ClosedUnderSteps P) (N : ℕ) :
    (population P N).card ≤ (population P (N/2)).card +
      (eligibleMembers P N).card + (eligibleMembers P (4*N+1)).card := by
  let E := (population P N).filter Even
  let O := (population P N).filter fun n => Odd n ∧ 3 ∣ n
  have s : population P N ⊆ E ∪ eligibleMembers P N ∪ O := by
    intro n h
    obtain ⟨l,g⟩ := mem_filter.mp h
    rcases Nat.even_or_odd n with e|o
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,e⟩))
    by_cases q : 3 ∣ n
    · exact mem_union_right _ (mem_filter.mpr ⟨h,o,q⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨l,g,o,q⟩))
  have a : E.card ≤ (population P (N/2)).card := by
    refine card_le_card_of_injOn (fun n => n/2) ?_ ?_
    · intro n h
      change n/2 ∈ population P (N/2)
      obtain ⟨t,e⟩ := mem_filter.mp h
      obtain ⟨l,g⟩ := mem_filter.mp t
      obtain ⟨u,v⟩ := mem_Icc.mp l
      rw [Nat.even_iff] at e
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        (p.doubles _).mp ((show 2*(n/2) = n by omega).symm ▸ g)⟩
    intro n h m w l
    have := Nat.even_iff.mp (mem_filter.mp h).2
    have := Nat.even_iff.mp (mem_filter.mp w).2
    dsimp at l
    omega
  have b : O.card ≤ (eligibleMembers P (4*N+1)).card := by
    refine card_le_card_of_injOn (fun n => 4*n+1) ?_ ?_
    · intro n h
      change 4*n+1 ∈ eligibleMembers P (4*N+1)
      obtain ⟨t,o,q⟩ := mem_filter.mp h
      obtain ⟨l,g⟩ := mem_filter.mp t
      have := (mem_Icc.mp l).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        (p.lift o).mp g,Nat.odd_iff.mpr (by omega),by omega⟩
    intro n _ m _ l
    dsimp at l
    omega
  exact (card_le_card s).trans ((card_union_le ..).trans
    (add_le_add ((card_union_le ..).trans (add_le_add_left a _)) b))

theorem maximal_population :
    ∃ B : ℝ, 0 < B ∧ ∀ P, ClosedUnderSteps P → ∀ D : ℝ,
      Tendsto (positiveStartsFraction P) atTop (𝓝 D) → ∀ N,
        ((population P N).card:ℝ) ≤ B*N*D := by
  obtain ⟨A,h,f⟩ := eligible_members_bound
  refine ⟨12*A,by positivity,fun P p D d => ?_⟩
  have e : 0 ≤ D := ge_of_tendsto' d fun n => by rw [← population_rate];positivity
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases Nat.eq_zero_or_pos N with rfl|u
    · simp [population]
    have r := Nat.cast_le (α:=ℝ) |>.mpr (population_step p N)
    push_cast at r
    have b := add_le_add (add_le_add (ih (N/2) (by omega)) (f P p D d N)) (f P p D d (4*N+1))
    push_cast at b
    refine (r.trans b).trans ?_
    have w : (2:ℝ)*(N/2:ℕ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
    have z : (1:ℝ) ≤ N := by exact_mod_cast u
    linarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ A*D by positivity),
      mul_le_mul_of_nonneg_right z (show 0 ≤ A*D by positivity)]

end CollatzConjecture.Ceiling.ComponentContrast

namespace CollatzConjecture.Ceiling.ComponentContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A moving barrier on the stationary contrast

This adapts Christian Kudeba's StationaryShell.z_strict_step
to a barrier scaled at the least representative a. The integer
cutoffs add to exactly 2n, so the concavity gap can be kept.
-/

noncomputable def scaleBarrier (a n : ℕ) :=
  (n:ℝ) + Real.sqrt a * Real.sqrt n

lemma barrier_positive (a : ℕ) (u : 0 < n) : 0 < scaleBarrier a n := by
  unfold scaleBarrier
  positivity

lemma barrier_at (a : ℕ) : scaleBarrier a a = 2*a := by
  rw [scaleBarrier,Real.mul_self_sqrt (Nat.cast_nonneg _),two_mul]

lemma half_gap (a n : ℕ) : (n:ℝ)/2 ≤ scaleBarrier a n - scaleBarrier a (n/2) := by
  have e : (2:ℝ) * (n/2:ℕ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have f : Real.sqrt (n/2:ℕ) ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show n/2 ≤ n by omega))
  unfold scaleBarrier
  linarith only [e,mul_le_mul_of_nonneg_left f (Real.sqrt_nonneg a)]

lemma barrier_step (l : 16 ≤ a) (b : a ≤ n) :
    scaleBarrier a (n/2) + scaleBarrier a ((3*n+1)/2) + (a:ℝ)/28 ≤
      2 * scaleBarrier a n := by
  have high : (16:ℝ) ≤ n := by exact_mod_cast (show 16 ≤ n by omega)
  have r1 : (2:ℝ) * (n/2:ℕ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have r2 : (2:ℝ) * ((3*n+1)/2:ℕ) ≤ 3*n+1 :=
    by exact_mod_cast (show 2*((3*n+1)/2) ≤ 3*n+1 by omega)
  have r3 : (↑(n/2:ℕ):ℝ) + ((3*n+1)/2:ℕ) = 2*n :=
    by exact_mod_cast (show n/2+(3*n+1)/2=2*n by omega)
  have left : 7 * Real.sqrt (n/2:ℕ) ≤ 5 * Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith
  have right : 4 * Real.sqrt ((3*n+1)/2:ℕ) ≤ 5 * Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith
  have gap : (a:ℝ) ≤ Real.sqrt a * Real.sqrt n := by
    simpa only [Real.mul_self_sqrt (Nat.cast_nonneg a)] using mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr b)) (Real.sqrt_nonneg a)
  unfold scaleBarrier
  linarith only [r3,gap,mul_le_mul_of_nonneg_left left (Real.sqrt_nonneg a),
    mul_le_mul_of_nonneg_left right (Real.sqrt_nonneg a)]

end CollatzConjecture.Ceiling.ComponentContrast

namespace CollatzConjecture.Ceiling.ComponentContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Bounding a maximizing argument by the density of its own component

The quantity to maximize is the cumulative harmonic mass divided by
the scaled barrier. The half-shell bound uses all initial intervals.
-/

variable {f : ℕ → ℝ} {P : ℕ → Prop} {U : ℕ} {D M' : ℝ}

lemma shell_mass (w : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (s : ∀ n, 0 < f n → P n)
    (d : ∀ N, ((population P N).card : ℝ) ≤ D*N) (l : 0 < x) :
    harmonicSum f x ≤ harmonicSum f (x/2) + 2*D := by
  rw [harmonic_half_shell]
  apply add_le_add_right
  have t : (0:ℝ) < x := by positivity
  calc
    _ ≤ ∑ n ∈ Ioc (x/2) x, if P n then 2/(x:ℝ) else 0 := by
      refine sum_le_sum fun n u => ?_
      obtain ⟨b,h⟩ := mem_Ioc.mp u
      by_cases q : P n
      · rw [ite_eq_left q]
        have v : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        rw [div_le_div_iff₀ v t]
        exact (mul_le_of_le_one_left t.le (w n).2).trans
          (by exact_mod_cast (show x ≤ 2*n by omega))
      rw [ite_eq_right q,le_antisymm (le_of_not_gt (mt (s n) q)) (w n).1,zero_div]
    _ ≤ ∑ _n ∈ population P x, 2/(x:ℝ) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro n h
      obtain ⟨v,q⟩ := mem_filter.mp h
      obtain ⟨r,u⟩ := mem_Ioc.mp v
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,u⟩,q⟩
    _ ≤ 2*D := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ t]
      linarith only [d x]

lemma shell_peak (l : 16 ≤ a) (u : a ≤ U)
    (w : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (t : 0 < f a)
    (v : ∀ n, 0 < n → n < a → f n = 0) :
    ∃ x : ℕ, ∃ M : ℝ, a ≤ x ∧ x ≤ U ∧ 0 < M ∧
      harmonicSum f x = M * scaleBarrier a x ∧
      (∀ n ≤ U, harmonicSum f n ≤ M * scaleBarrier a n) ∧
      f a ≤ 2*M*(a:ℝ)^2 := by
  let g (n : ℕ) := harmonicSum f n / scaleBarrier a n
  obtain ⟨x,h,r⟩ := exists_max_image (range (U+1)) g ⟨a,mem_range.mpr (by omega)⟩
  have ra := r a (mem_range.mpr (Nat.lt_succ_of_le u))
  have p : 0 < a := by omega
  have high : 0 < g x :=
    lt_of_lt_of_le (div_pos ((div_pos t (by positivity)).trans_le
      (term_le_harmonic (fun n => (w n).1) p)) (barrier_positive a p)) ra
  have ax : a ≤ x := by
    by_contra! e
    simp [g,harmonic_below_min v e] at high
  have low : 0 < x := p.trans_le ax
  refine ⟨x,g x,ax,Nat.le_of_lt_succ (mem_range.mp h),high,
    (div_mul_cancel₀ _ (barrier_positive a low).ne').symm,?_,?_⟩
  · intro n b
    rcases Nat.eq_zero_or_pos n with rfl|e
    · simp [scaleBarrier,StationaryShell.harmonic_zero]
    exact (div_le_iff₀ (barrier_positive a e)).mp
      (r _ (mem_range.mpr (Nat.lt_succ_of_le b)))
  have z := (div_le_iff₀ (barrier_positive a p)).mp ra
  rw [barrier_at] at z
  have q := (term_le_harmonic (fun n => (w n).1) p).trans z
  linarith only [(div_le_iff₀ (show (0:ℝ) < a by positivity)).mp q]

lemma peak_location
    (w : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (s : ∀ n, 0 < f n → P n)
    (d : ∀ N, ((population P N).card : ℝ) ≤ D*N) (l : 0 < x)
    (v : 0 < M') (e : harmonicSum f x = M' * scaleBarrier a x)
    (b : harmonicSum f (x/2) ≤ M' * scaleBarrier a (x/2)) :
    M' * x ≤ 4*D := by
  have g := mul_le_mul_of_nonneg_left (half_gap a x) v.le
  linarith only [e,b,g,shell_mass w s d l]

end CollatzConjecture.Ceiling.ComponentContrast

namespace CollatzConjecture.Ceiling.ComponentContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A quantitative sign witness

The search bound includes the actual population bound D. The sign
gained at the chosen cutoff also has a uniform lower estimate.
-/

variable {f : ℕ → ℝ} {P : ℕ → Prop} {U : ℕ} {D M' : ℝ}

lemma contrast_at_peak (l : 16 ≤ a) (b : a ≤ x) (q : HarmonicStationary f)
    (v : 0 < M') (e : harmonicSum f x = M' * scaleBarrier a x)
    (h1 : harmonicSum f (x/2) ≤ M' * scaleBarrier a (x/2))
    (h2 : harmonicSum f ((3*x+1)/2) ≤ M' * scaleBarrier a ((3*x+1)/2))
    (base : f a ≤ 2*M'*(a:ℝ)^2) :
    f a ≤ 168*a*harmonicResidueContrast f ((3*x+1)/2) := by
  have g : M'*(a:ℝ) ≤ 84*harmonicResidueContrast f ((3*x+1)/2) := by
    unfold harmonicResidueContrast
    linarith only [e,h1,h2,harmonic_transport q x,
      mul_le_mul_of_nonneg_left (barrier_step l b) v.le]
  linarith only [base,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg a : (0:ℝ) ≤ a)]

theorem contrast_by_population (q : HarmonicStationary f) (l : 16 ≤ a)
    (w : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (t : 0 < f a)
    (v : ∀ n, 0 < n → n < a → f n = 0)
    (s : ∀ n, 0 < f n → P n) (d : ∀ N, ((population P N).card : ℝ) ≤ D*N) :
    ∃ x : ℕ, a ≤ x ∧ f a * ((3*x+1)/2:ℕ) ≤ 16*(a:ℝ)^2*D ∧
      f a ≤ 168*a*harmonicResidueContrast f ((3*x+1)/2) := by
  obtain ⟨U,h⟩ := exists_nat_gt (16*(a:ℝ)^2*D/f a)
  have cut := (div_lt_iff₀ t).mp h
  obtain ⟨x,M,b,r,p,e,g,base⟩ := shell_peak l (le_max_left a U) w t v
  have low : 0 < x := by omega
  have a1 := g (x/2) (by omega)
  have k := peak_location w s d low p e a1
  have m : f a * (2*(x:ℝ)) ≤ 16*(a:ℝ)^2*D := by
    linarith only [mul_le_mul_of_nonneg_right base (Nat.cast_nonneg x : (0:ℝ) ≤ x),
      mul_le_mul_of_nonneg_left k (sq_nonneg (a:ℝ))]
  have z : ((3*x+1)/2:ℕ) ≤ 2*x := by omega
  have n : 2*x < U := by
    have d : 2*(x:ℝ) < U := (mul_lt_mul_iff_right₀ t).mp (by linarith only [m,cut])
    exact_mod_cast d
  refine ⟨x,b,le_trans (mul_le_mul_of_nonneg_left ?_ t.le) m,
    contrast_at_peak l b q p e a1 (g _ (by omega)) base⟩
  exact_mod_cast z

end CollatzConjecture.Ceiling.ComponentContrast

namespace CollatzConjecture.Ceiling.ComponentContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A sign witness and an upper bound charged to a single actual component

The component, its least member and the harmonic weight are those of
StationaryShell. This theorem uses the same survival floor and no
conditional density assumptions.
-/

def LeastRay (a : ℕ) : Prop :=
  0 < a ∧ HasUnboundedOrbit a ∧
  ∀ n : ℕ, 0 < n → InComponent a n → a ≤ n

lemma component_closed (x : ℕ) : ClosedUnderSteps (InComponent x) :=
  inComponent_step_iff x

noncomputable def componentMass (x : ℕ) :=
  Classical.choose (component_closed x).density

lemma component_mass_limit (x : ℕ) :
    Tendsto (positiveStartsFraction (InComponent x)) atTop (𝓝 (componentMass x)) :=
  Classical.choose_spec (component_closed x).density

lemma component_mass_nonnegative (x : ℕ) : 0 ≤ componentMass x :=
  ge_of_tendsto' (component_mass_limit x) fun n => by rw [← population_rate];positivity

lemma together_trans (u : InComponent x y) (v : InComponent y z) : InComponent x z := by
  obtain ⟨i,j,e⟩ := u
  obtain ⟨k,m,g⟩ := v
  refine ⟨i+k,m+j,?_⟩
  rw [Function.iterate_add_apply,g,← Function.iterate_add_apply,add_comm i m,
    Function.iterate_add_apply,e,Function.iterate_add_apply]

lemma together_flip (q : InComponent x y) : InComponent y x := by
  obtain ⟨i,j,e⟩ := q
  exact ⟨j,i,e.symm⟩

lemma ray_exists (l : 0 < x) (q : HasUnboundedOrbit x) :
    ∃ a : ℕ, 16 ≤ a ∧ InComponent x a ∧ LeastRay a := by
  obtain ⟨_,_,_,_,g⟩ := escaping_component_quadratic_forcing
  obtain ⟨a,u,v,h,_⟩ := g x l q
  exact ⟨a,u,v,by omega,inComponent_unbounded q v,fun n p r => h n p (together_trans v r)⟩

lemma LeastRay.floor (q : LeastRay a) : 16 ≤ a := by
  obtain ⟨b,t,u,r⟩ := ray_exists q.1 q.2.1
  exact t.trans (r.2.2 _ q.1 (together_flip u))

lemma LeastRay.unique (p : LeastRay a) (q : LeastRay x) (s : InComponent x y)
    (t : InComponent a y) : a = x :=
  le_antisymm (p.2.2 _ q.1 (together_trans t (together_flip s)))
    (q.2.2 _ p.1 (together_trans s (together_flip t)))

lemma profile_member (p : 0 < componentProfile a n) : InComponent a n := by
  by_contra v
  simp [componentProfile,v] at p

def AtContrast (c : ℝ) (a X : ℕ) : Prop :=
  a ≤ X ∧ c ≤ 168*a*harmonicResidueContrast (componentProfile a) X

theorem component_witness :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ a : ℕ, LeastRay a →
      ∃ X : ℕ, AtContrast c a X ∧ (X:ℝ) ≤ B*a^2*componentMass a := by
  obtain ⟨c,h,f⟩ := shortcutStationarySurvival_uniform_floor_of_unbounded
  obtain ⟨A,u,b⟩ := maximal_population
  refine ⟨c,16*A/c,h,by positivity,fun a p => ?_⟩
  have t : c ≤ componentProfile a a := by
    simpa only [componentProfile,ite_eq_left (inComponent_self a)] using f a p.1 p.2.1
  have s (n : ℕ) (l : 0 < n) (r : n < a) : componentProfile a n = 0 := by
    have d : ¬InComponent a n := fun m => r.not_ge (p.2.2 n l m)
    simp [componentProfile,d]
  have z (N : ℕ) : ((population (InComponent a) N).card : ℝ) ≤ A*componentMass a*N :=
    (b _ (component_closed a) _ (component_mass_limit a) _).trans_eq (by ring)
  obtain ⟨x,l,r,e⟩ := contrast_by_population
    (harmonicStationary_of_survival (componentProfile_step a)) p.floor
    (componentProfile_bounds a) (h.trans_le t) s (fun _ => profile_member) z
  let X := (3*x+1)/2
  refine ⟨X,⟨by unfold X;omega,t.trans e⟩,?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ h]
  have g : c*X ≤ _ := (mul_le_mul_of_nonneg_right t (Nat.cast_nonneg X)).trans r
  linarith only [g]

end CollatzConjecture.Ceiling.ComponentContrast

namespace CollatzConjecture.Ceiling.ComponentContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A common budget across all escaping components

Different least representatives have disjoint preimages at every
sample size. The total price of their normalized delays is finite.
-/

variable {S : Finset ℕ} {c B : ℝ}

lemma at_most_one (s : ∀ a ∈ S, LeastRay a) (n : ℕ) :
    ∑ a ∈ S, (if InComponent a n then (1:ℝ) else 0) ≤ 1 := by
  by_cases q : ∃ a ∈ S, InComponent a n
  · obtain ⟨a,u,t⟩ := q
    rw [sum_eq_single_of_mem a u,ite_eq_left t]
    exact fun b h v => ite_eq_right fun e => v ((s b h).unique (s a u) t e)
  rw [sum_eq_zero (s:=S) (f:=fun a => if InComponent a n then (1:ℝ) else 0)
    (fun a h => ite_eq_right fun e => q ⟨a,h,e⟩)]
  exact zero_le_one

lemma mass_total_le (s : ∀ a ∈ S, LeastRay a) : ∑ a ∈ S, componentMass a ≤ 1 := by
  refine le_of_tendsto' (tendsto_finsetSum (f:=fun a => positiveStartsFraction (InComponent a))
    S (fun a _ => component_mass_limit a)) ?_
  intro N
  simp_rw [← population_rate,population,← sum_boole]
  rw [← sum_div,sum_comm]
  have z := sum_le_sum (s:=Icc 1 N) (fun x _ => at_most_one s x)
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one] at z
  exact (div_le_div_of_nonneg_right z (Nat.cast_nonneg N)).trans (div_self_le_one _)

noncomputable def firstContrast (c : ℝ) (a : ℕ) :=
  if h : ∃ X, AtContrast c a X then Nat.find h else 0

noncomputable def witnessPrice (c : ℝ) (a : ℕ) :=
  if LeastRay a then (firstContrast c a:ℝ)/(a:ℝ)^2 else 0

def WitnessBound (c B : ℝ) : Prop :=
  ∀ a : ℕ, LeastRay a → AtContrast c a (firstContrast c a) ∧
    witnessPrice c a ≤ B*componentMass a

lemma price_nonneg (c : ℝ) (a : ℕ) : 0 ≤ witnessPrice c a := by
  unfold witnessPrice
  split <;> positivity

theorem witness_bound : ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ WitnessBound c B := by
  obtain ⟨c,B,h,l,t⟩ := component_witness
  refine ⟨c,B,h,l,fun a p => ?_⟩
  obtain ⟨X,r,u⟩ := t a p
  have v : ∃ X, AtContrast c a X := ⟨X,r⟩
  have z := p.1
  rw [witnessPrice,ite_eq_left p,firstContrast,dite_eq_left v,div_le_iff₀ (by positivity)]
  exact ⟨Nat.find_spec v,(Nat.cast_le.mpr (Nat.find_min' v r)).trans (u.trans_eq (by ring))⟩

lemma price_sum_le (m : WitnessBound c B) (S : Finset ℕ) :
    ∑ a ∈ S, witnessPrice c a ≤ B * ∑ a ∈ S.filter LeastRay, componentMass a := by
  rw [← sum_subset (filter_subset LeastRay S) (fun a u v =>
    show witnessPrice c a = 0 from ite_eq_right fun g => v (mem_filter.mpr ⟨u,g⟩)),mul_sum]
  exact sum_le_sum fun a s => (m a (mem_filter.mp s).2).2

lemma price_total (m : WitnessBound c B) (l : 0 < B) (S : Finset ℕ) :
    ∑ a ∈ S, witnessPrice c a ≤ B :=
  (price_sum_le m S).trans (mul_le_of_le_one_right l.le
    (mass_total_le fun _ h => (mem_filter.mp h).2))

theorem witness_series :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ WitnessBound c B ∧
      Summable (witnessPrice c) ∧ (∑' a, witnessPrice c a) ≤ B := by
  obtain ⟨c,B,h,u,g⟩ := witness_bound
  have s := summable_of_sum_le (price_nonneg c) (price_total g u)
  exact ⟨c,B,h,u,g,s,le_of_tendsto' s.hasSum (price_total g u)⟩

end CollatzConjecture.Ceiling.ComponentContrast

namespace CollatzConjecture.Ceiling.ComponentContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A one-sided unconditional bound on the positive trit changes

This counts the upward half of total variation. It applies without
requiring any distributional assertion about the selected labels.
-/

noncomputable def tritUp (k y : ℕ) := max (h (k+1) y - h k y) 0
noncomputable def changeUp (y : ℕ) := max (changeAt y) 0

lemma tritUp_nonneg (k y : ℕ) : 0 ≤ tritUp k y := le_max_right ..
lemma changeUp_nonneg (y : ℕ) : 0 ≤ changeUp y := le_max_right ..

lemma up_variation (k : ℕ) :
    2 * ∑ y ∈ range (3^(k+1)), tritUp k y =
      ∑ y ∈ range (3^(k+1)), |h (k+1) y - h k y| := by
  have g (y : ℕ) : 2 * tritUp k y = |h (k+1) y - h k y| + (h (k+1) y - h k y) := by
    unfold tritUp
    rcases le_total (h k y) (h (k+1) y) with l|l
    · rw [max_eq_left (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr l)]
      ring
    rw [max_eq_right (sub_nonpos.mpr l),abs_of_nonpos (sub_nonpos.mpr l)]
    ring
  simp only [mul_sum,g,sum_add_distrib,sum_sub_distrib,h_three_blocks,h_sum,sub_self,add_zero]

lemma one_up {k : ℕ} (u : kk y = k) :
    changeUp y ≤ 2/(3:ℝ)^k * tritUp k y := by
  have z := mul_nonneg (by positivity : 0 ≤ 2/(3:ℝ)^k) (tritUp_nonneg k y)
  rw [changeUp]
  refine max_le ?_ z
  rcases lt_or_ge (2*y) (3^(kk y)) with l|l
  · rw [lower_half l]
    exact z
  rw [upper_half l,u]
  rw [u] at l
  have e : (3:ℝ)^k ≤ 2*(y:ℝ) := by exact_mod_cast l
  have d : 0 < (y:ℝ) := by
    have : (0:ℝ) < 3^k := by positivity
    linarith
  refine (div_le_div_of_nonneg_right (show h (k+1) y - h k y ≤ tritUp k y from le_max_left ..)
    d.le).trans ?_
  rw [div_eq_mul_one_div,mul_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_div_iff₀ d (by positivity)).mpr
    (by rwa [one_mul])) (tritUp_nonneg ..)

variable {C : ℝ}

theorem shell_up (c : AdjacentBound C) (L : ℕ) :
    ∑ y ∈ Ico (3^L) (3^(L+1)), changeUp y ≤ 3 * C / ((L+1:ℕ):ℝ)^6 := by
  let k := L+1
  have p := c.2 k (by dsimp [k];omega)
  rw [← up_variation] at p
  have s : Ico (3^L) (3^(L+1)) ⊆ range (3^(k+1)) := by
    intro y m
    exact mem_range.mpr ((mem_Ico.mp m).2.trans_le (Nat.pow_le_pow_right (by decide)
      (by dsimp [k];omega)))
  have a : ∑ y ∈ Ico (3^L) (3^(L+1)), changeUp y ≤
      2/(3:ℝ)^k * ∑ y ∈ range (3^(k+1)), tritUp k y := by
    rw [mul_sum]
    refine le_trans (sum_le_sum (fun y m => ?_))
      (sum_le_sum_of_subset_of_nonneg s (fun y _ _ =>
        mul_nonneg (by positivity) (tritUp_nonneg ..)))
    have q := mem_Ico.mp m
    exact one_up (congrArg (· + 1) (shell_kk q.1 q.2))
  refine a.trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact p.trans_eq (by rw [pow_succ];dsimp [k];ring)

theorem finite_up (c : AdjacentBound C) (l : 1 ≤ L) (n : ℕ) :
    (∑ y ∈ range (3^(L+n)), changeUp y) + allowance C (L+n) ≤
      (∑ y ∈ range (3^L), changeUp y) + allowance C L := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [← Nat.add_assoc,← sum_range_add_sum_Ico changeUp
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ (L+n)))]
    linarith [(shell_up c (L+n)).trans (allowance_drop c (by omega))]

end CollatzConjecture.Ceiling.ComponentContrast

namespace CollatzConjecture.Ceiling.ComponentContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A common error for all the landing labels together
-/

lemma pay_small_inputs (u : 2*M ≤ K+1) :
    eligibleSum (fun _ => True) M ≤ ∑ y ∈ range (K+1), unitGain y := by
  let S := (range M).filter (eligible (fun _ => True))
  have b (x) (m : x ∈ S) : 2*T x = 3*x+1 :=
    T_odd (Nat.odd_iff.mpr (mem_filter.mp m).2.1)
  have f : Set.InjOn T S := fun x a y t e => by
    have := b x a
    have := b y t
    omega
  have v : S.image T ⊆ range (K+1) := by
    intro y h
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    have := b x m
    have := mem_range.mp (mem_filter.mp m).1
    exact mem_range.mpr (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg v fun _ _ _ => unitGain_nonneg _)
  rw [sum_image f]
  refine sum_le_sum fun x m => ?_
  have t := b x m
  have e : 2*(T x:ℝ) = 3*(x:ℝ)+1 := by exact_mod_cast t
  rw [unitGain,ite_eq_left (show T x % 3 = 2 by omega),
    show (2*T x-1)/3=x by omega,e,payment]

lemma gain_outside (r : K+1 ≤ N) (u : 2*3^L ≤ K+1) :
    ∑ y ∈ Ico (K+1) N, unitGain y ≤ 3/2*(1/3:ℝ)^L := by
  have q := gain_abs (P:=fun _ => True) (fun _ => Iff.rfl) L N
  simp only [flag_yes trivial,one_mul] at q
  rw [← sum_range_add_sum_Ico _ r] at q
  linarith only [q,pay_small_inputs u]

noncomputable def boundaryError (C : ℝ) (L : ℕ) :=
  2*allowance C L + 3/2*(1/3:ℝ)^L

end CollatzConjecture.Ceiling.ComponentContrast

namespace CollatzConjecture.Ceiling.ComponentContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A one-sided trit budget for any disjoint family supported above K

Only the upward variations and the input gain are required.
-/

noncomputable def upperTail (C : ℝ) (L : ℕ) :=
  allowance C L + 3/2*(1/3:ℝ)^L

variable {C : ℝ}

lemma shell_allowance (c : AdjacentBound C) (l : 1 ≤ L) (u : 2*3^L ≤ K+1)
    (r : K+1 ≤ N) :
    ∑ y ∈ Ico (K+1) N, (changeUp y + unitGain y) ≤ upperTail C L := by
  rw [sum_add_distrib,upperTail]
  refine add_le_add ?_ (gain_outside r u)
  have e : N ≤ 3^(L+N) := (show N ≤ L+N by omega).trans
    (Nat.lt_pow_self (by decide : 1 < 3)).le
  have s : Ico (K+1) N ⊆ Ico (3^L) (3^(L+N)) :=
    Ico_subset_Ico (by omega) e
  have a := finite_up c l N
  have t : 3^L ≤ 3^(L+N) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← sum_range_add_sum_Ico _ t] at a
  have f := c.1
  have v : 0 ≤ allowance C (L+N) := by unfold allowance;positivity
  exact (sum_le_sum_of_subset_of_nonneg s (fun y _ _ => changeUp_nonneg y)).trans
    (by linarith only [a,v])

lemma supply_upper (y : ℕ) (g : ℝ) (u : 0 ≤ g) (v : g ≤ 1) :
    g*supply y ≤ changeUp y + unitGain y := by
  rcases le_total (supply y) 0 with l|l
  · exact (mul_nonpos_of_nonneg_of_nonpos u l).trans (add_nonneg
      (changeUp_nonneg _) (unitGain_nonneg _))
  refine (mul_le_of_le_one_left l v).trans ?_
  rw [source_split]
  exact add_le_add_left (le_max_left ..) _

lemma sharp_tail (c : AdjacentBound C) (l : 1 ≤ L) (u : 2*3^L ≤ K+1)
    (F : ℕ → ℝ) (p : ∀ n, 0 ≤ F n ∧ F n ≤ 1) (h : ∀ n, 0 < n → n ≤ K → F n = 0)
    (r : K+1 ≤ N) :
    (∑ n ∈ range N, F n*supply n) ≤ upperTail C L := by
  rw [← sum_range_add_sum_Ico _ r, sum_eq_zero (s:=range (K+1)) (by
    intro n e
    rcases Nat.eq_zero_or_pos n with rfl|v
    · simp [supply,InvariantDensity.D]
    rw [h n v (Nat.le_of_lt_succ (mem_range.mp e)),zero_mul]),zero_add]
  exact (sum_le_sum (fun n _ => supply_upper n (F n) (p n).1 (p n).2)).trans
    (shell_allowance c l u r)

end CollatzConjecture.Ceiling.ComponentContrast

namespace CollatzConjecture.Ceiling.ComponentContrast
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Summable witness deadlines with an explicit tail

The upper bound is uniform in the number of components being tested.
The first landing constant is left abstract, as is the community
survival floor.
-/

variable {S : Finset ℕ} {c B C : ℝ}

lemma shell_trit (a : ℕ) :
    Tendsto (fun N => ∑ n ∈ range N, flag (InComponent a n) * supply n)
      atTop (𝓝 (scale * componentMass a)) := by
  have g : ∀ n : ℕ, InComponent a (T n) ↔ InComponent a n :=
    fun n => (inComponent_step_iff a n).symm
  rw [← invariant_formula g (component_mass_limit a)]
  exact (label_summable (fun _ => (flag_bounds _).1)
    (fun _ => (flag_bounds _).2)).hasSum.tendsto_sum_nat

lemma shell_mass_tail (g : AdjacentBound C) (l : 1 ≤ L) (u : 2*3^L ≤ K+1)
    (s : ∀ a ∈ S, LeastRay a) (h : ∀ a ∈ S, K < a) :
    scale * ∑ a ∈ S, componentMass a ≤ upperTail C L := by
  rw [mul_sum]
  refine le_of_tendsto
    (tendsto_finsetSum (f:=fun a N => ∑ n ∈ range N, flag (InComponent a n) * supply n)
      S (fun a _ => shell_trit a)) ?_
  filter_upwards [eventually_ge_atTop (K+1)] with N r
  rw [sum_comm]
  simp_rw [← sum_mul]
  refine sharp_tail g l u _ ?_ ?_ r
  · intro n
    exact ⟨sum_nonneg (fun a _ => (flag_bounds _).1),at_most_one s n⟩
  intro n v b
  exact sum_eq_zero fun a e => flag_no fun t =>
    (h a e).not_ge (((s a e).2.2 n v t).trans b)

theorem price_tail (m : WitnessBound c B) (p : 0 < B) (g : AdjacentBound C)
    (l : 1 ≤ L) (u : 2*3^L ≤ K+1) (h : ∀ a ∈ S, K < a) :
    scale * ∑ a ∈ S, witnessPrice c a ≤ B * upperTail C L := by
  have t := shell_mass_tail g l u (S:=S.filter LeastRay) (fun _ r => (mem_filter.mp r).2)
    (fun a r => h a (mem_filter.mp r).1)
  refine (mul_le_mul_of_nonneg_left (price_sum_le m S) scale_pos.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left t p.le

theorem witness_tail (m : WitnessBound c B) (p : 0 < B) (g : AdjacentBound C)
    (l : 1 ≤ L) :
    scale * (∑' a : ℕ, witnessPrice c (a+2*3^L)) ≤ B * upperTail C L := by
  let k := 2*3^L
  have r : 2*3^L ≤ k - 1 + 1 := by
    dsimp [k]
    have : 0 < 3^L := by positivity
    omega
  have s := summable_of_sum_le (price_nonneg c) (price_total m p)
  have f := (summable_nat_add_iff k).mpr s
  refine le_of_tendsto' (f.hasSum.tendsto_sum_nat.const_mul scale) fun n => ?_
  have e : ∑ i ∈ range n, witnessPrice c (i+k) =
      ∑ a ∈ (range n).image (fun i => i+k), witnessPrice c a :=
    (sum_image (by intro i _ j _ q;dsimp at q;omega)).symm
  rw [e]
  apply price_tail m p g l r
  intro a t
  obtain ⟨i,_,rfl⟩ := mem_image.mp t
  have z : 0 < k := by unfold k;positivity
  omega

end CollatzConjecture.Ceiling.ComponentContrast
