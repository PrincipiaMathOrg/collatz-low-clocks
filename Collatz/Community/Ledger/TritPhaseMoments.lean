import Collatz.Community.Ledger.TritRowTransport
import Collatz.Community.Ledger.TritBandScreen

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
# Positive frequencies in windows of the odd trit table

Write chi(y)=exp(2 pi i log_2 y), w=chi(3). On old odd rows y<3^k
put R_k(y)=(h_{k+1}(y)-h_k(y))/y. For m a natural number,

    w^(-km) sum_y R_k(y) chi(y)^m  ->  L_m.

* prism_converges. This limit is the m-th moment of a single
  absolutely summable signed list of phases. L_0 = netLimit.
* prism_multiples. For any positive tolerance, every spacing q
  has a positive multiple q d with L_{q d} within tolerance of
  L_0, with d bounded independently of q.
* prism_peak_window. Put P(k,m) equal to the sum over odd y<3^k
  of chi(y)^m times max(h_k(y)-length_3(y)^4,0)/y. For fixed
  m,t the size of P(k+t,m)-P(k,m) tends to
  |1+w^m+...+w^((t-1)m)| |L_m|.
* prism_growth. If any trajectory escapes, there exists B such
  that for every t>0 there is some m in [1,B t] with this
  difference eventually larger in norm than t L_0/4.
* prism_test. All orbits are bounded iff there are arbitrarily
  large squares 1<=m,t<=N with all these differences smaller
  than epsilon N at arbitrarily late common starting depths,
  for every epsilon>0. Apply to prism_peak_window for P.

No upper estimate proving that test and no cycle exclusion are
claimed. The argument uses the community trit law, the discounted
odd transport, compactness and Dirichlet approximation.
-/

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- The multiplicative phase with period two on the positive reals. -/
noncomputable def prism (a : ℝ) : Circle :=
  Circle.exp (Real.log a / Real.log 2 * (2 * Real.pi))

lemma prism_mul (p : 0 < a₁) (q : 0 < a₂) :
    prism (a₁*a₂) = prism a₁ * prism a₂ := by
  rw [prism,prism,prism,Real.log_mul p.ne' q.ne',add_div,add_mul,Circle.exp_add]

lemma prism_two : prism 2 = 1 := by
  have v := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [prism,div_self v.ne',one_mul,Circle.exp_two_pi]

lemma prism_cont (p : 0 < a₁) : ContinuousAt prism a₁ :=
  Circle.exp.continuous.continuousAt.comp
    (((Real.continuousAt_log p.ne').div_const _).mul_const _)

lemma prism_stem (p : 0 < x) : prism (oddStem x) = prism x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.even_or_odd x with e|o
    · have h : T x < x := by
        obtain ⟨z,rfl⟩ := e
        rw [← two_mul,T_even];omega
      rw [← stem_even e,ih (T x) h (t_pos p)]
      obtain ⟨z,rfl⟩ := e
      rw [← two_mul,T_even,Nat.cast_mul,Nat.cast_ofNat,
        prism_mul (by norm_num) (by exact_mod_cast (show 0 < z by omega)),prism_two,one_mul]
    rw [stem_odd o]

lemma prism_step (o : Odd x) :
    prism (oddAdvance x) * prism (factor x) = prism 3 * prism x := by
  have hx : (0:ℝ) < x := by exact_mod_cast o.pos
  have ht : (0:ℝ) < T x := by exact_mod_cast t_pos o.pos
  have t : 2*(T x:ℝ) = 3*x+1 := by exact_mod_cast (show 2*T x=3*x+1 by have := T_odd o;omega)
  have f : prism (T x) = prism (3*x+1) := by
    rw [← t,prism_mul (by norm_num) ht,prism_two,one_mul]
  rw [oddAdvance,prism_stem (t_pos o.pos),f,← prism_mul (by positivity) (factor_pos _),
    factor,ite_eq_left o,mul_div_cancel₀ _ (by positivity),prism_mul (by norm_num) hx]

end CollatzConjecture.Ceiling.TritPhaseMoments

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma prism_travel (p : 0 < x) (t : ℕ) :
    prism (oddPath x t) * prism (rowPath x t) = prism 3 ^ t * prism x := by
  induction t with
  | zero =>
    have h : prism 1 = 1 := by simp [prism]
    simp [oddPath,prism_stem p,rowPath,oddDiscount,h]
  | succ t ih =>
    have u : rowPath x (t+1) = rowPath x t * factor (oddPath x t) := by
      rw [rowPath,rowPath,oddDiscount,oddDiscount,prod_range_succ];rfl
    have d : 0 < rowPath x t := (odd_discount_range ..).1
    have a : oddPath x (t+1) = oddAdvance (oddPath x t) :=
      Function.iterate_succ_apply' .. 
    rw [u,a,prism_mul d (factor_pos _),mul_comm (prism (rowPath x t)),← mul_assoc,
      prism_step (visits_odd p _),mul_assoc,ih,pow_succ',mul_assoc]

noncomputable def prismOrigin (x : ℕ) :=
  prism x / (prism 3 ^ kk x * prism (kept x))

noncomputable def prismHere (k y : ℕ) := prism y / prism 3 ^ k

lemma prism_place (p : 0 < x) (h : kk x ≤ k) :
    prismHere k (foilFront k x) = prism x / (prism 3 ^ kk x * prism (rowPath x (k-kk x))) := by
  have a : prism 3 ^ k = prism 3 ^ (k-kk x) * prism 3 ^ kk x := by
    rw [← pow_add,Nat.sub_add_cancel h]
  rw [prismHere,foilFront,a]
  have v := prism_travel p (k-kk x)
  rw [div_eq_div_iff_mul_eq_mul]
  calc
    _ = (prism (oddPath x (k-kk x)) * prism (rowPath x (k-kk x))) * prism 3 ^ kk x := by ac_rfl
    _ = _ := by rw [v];ac_rfl

lemma prism_limit (p : ¬Bounded x) :
    Tendsto (fun k => prismHere k (foilFront k x)) atTop (𝓝 (prismOrigin x)) := by
  have t := (prism_cont (kept_pos p)).tendsto.comp
    ((weight_path_limit x).comp (foil_age (kk x)))
  have g : Tendsto (fun k => prism x / (prism 3 ^ kk x * prism (rowPath x (k-kk x))))
      atTop (𝓝 (prismOrigin x)) :=
    tendsto_const_nhds.div' (tendsto_const_nhds.mul t)
  exact g.congr' ((eventually_ge_atTop (kk x)).mono fun _ q =>
    (prism_place (escaping_pos p) q).symm)

end CollatzConjecture.Ceiling.TritPhaseMoments

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- The measured moment on the old odd rows. -/
noncomputable def prismTest (k m : ℕ) :=
  ∑ y ∈ range (3^k), (galeRow k y:ℂ) * (prism y : ℂ)^m

noncomputable def prismTerm (k m x : ℕ) :=
  (swellEdge k x:ℂ) * (prismHere k (foilFront k x):ℂ)^m

noncomputable def prismAtom (m x : ℕ) :=
  (keptTrit x:ℂ) * (prismOrigin x : ℂ)^m

noncomputable def prismCoeff (m : ℕ) := ∑' x, prismAtom m x

lemma prism_real (k : ℕ) (g : ℕ → ℝ) :
    (∑ y ∈ range (3^k), galeRow k y * g y) =
      ∑ x ∈ range (3^k), swellEdge k x * g (foilFront k x) := by
  have t := (gale_rows 1 k g).symm.trans (gale_origins 1 k g)
  simp only [one_mul] at t
  exact (sum_congr rfl fun _ _ => mul_comm ..).trans
    (t.trans (sum_congr rfl fun _ _ => mul_comm ..))

lemma prism_complex (k : ℕ) (g : ℕ → ℂ) :
    (∑ y ∈ range (3^k), (galeRow k y:ℂ) * g y) =
      ∑ x ∈ range (3^k), (swellEdge k x:ℂ) * g (foilFront k x) := by
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact prism_real k (fun y => (g y).re)
  simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact prism_real k (fun y => (g y).im)

theorem prism_demodulate (k m : ℕ) :
    prismTest k m / ((prism 3:ℂ)^k)^m = ∑' x, prismTerm k m x := by
  rw [tsum_eq_sum (s:=range (3^k)) (fun x u => by
    simp [prismTerm,foil_off (le_of_not_gt (mt mem_range.mpr u))]),
    prismTest,prism_complex k (fun y => (prism y:ℂ)^m),sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [prismTerm,prismHere,Circle.coe_div,Circle.coe_pow,div_pow,mul_div_assoc]

lemma prism_term_bound (k m x : ℕ) : ‖prismTerm k m x‖ ≤ ‖newTrit 0 x‖ := by
  rw [prismTerm,norm_mul,Complex.norm_real,norm_pow,Circle.norm_coe,one_pow,mul_one]
  exact swell_edge_bound ..

lemma prism_atom_bound (m x : ℕ) : ‖prismAtom m x‖ ≤ ‖keptTrit x‖ := by
  rw [prismAtom,norm_mul,Complex.norm_real,norm_pow,Circle.norm_coe,one_pow,mul_one]

end CollatzConjecture.Ceiling.TritPhaseMoments

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma prism_coe_cont : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val

lemma prism_term_limit (m x : ℕ) :
    Tendsto (fun k => prismTerm k m x) atTop (𝓝 (prismAtom m x)) := by
  by_cases q : Bounded x
  · have t := (foil_edge x).norm
    rw [foil_zero q,norm_zero] at t
    rw [prismAtom,foil_zero q,Complex.ofReal_zero,zero_mul]
    refine squeeze_zero_norm (fun k => ?_) t
    rw [prismTerm,norm_mul,Complex.norm_real,norm_pow,Circle.norm_coe,one_pow,mul_one]
  exact ((Complex.continuous_ofReal.tendsto _).comp (foil_edge x)).mul
    (((prism_coe_cont.tendsto _).comp (prism_limit q)).pow m)

/-- The normalized complex moments of individual signed increases
converge, for every nonnegative frequency. -/
theorem prism_converges (m : ℕ) :
    Tendsto (fun k => prismTest k m / ((prism 3:ℂ)^k)^m) atTop
      (𝓝 (prismCoeff m)) := by
  simp_rw [prism_demodulate]
  exact tendsto_tsum_of_dominated_convergence newTrit_first.norm (prism_term_limit m)
    (Eventually.of_forall fun k x => prism_term_bound k m x)

theorem prism_modulus (m : ℕ) :
    Tendsto (fun k => ‖prismTest k m‖) atTop (𝓝 ‖prismCoeff m‖) := by
  simpa only [norm_div,norm_pow,Circle.norm_coe,one_pow,div_one] using (prism_converges m).norm

theorem prism_bounded (q : NoDivergentOrbit) (m : ℕ) : prismCoeff m = 0 := by
  have b (x : ℕ) : Bounded x := by
    by_contra v
    exact v (q x (escaping_pos v))
  simp [prismCoeff,prismAtom,fun x => foil_zero (b x)]

lemma prism_zero : prismCoeff 0 = (netLimit : ℂ) := by
  simp only [prismCoeff,prismAtom,pow_zero,mul_one,netLimit,Complex.ofReal_tsum]

end CollatzConjecture.Ceiling.TritPhaseMoments

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- In every sequence of arbitrarily located frequency intervals of
lengths n, a subsequence admits simultaneous return of countably many
unit phases, at a frequency inside the chosen interval. -/
theorem prism_return (z : ℕ → Circle) (u : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, (∀ n, ∃ i, u i ≤ r n ∧ r n ≤ u i+i) ∧
      ∀ x, Tendsto (fun n => (z x)^(r n)) atTop (𝓝 1) := by
  let a := fun n => u n + n
  let F : ℕ → ℕ → Circle := fun n x => z x ^ a n
  obtain ⟨v,f,h,p⟩ := CompactSpace.tendsto_subseq F
  let g := fun n => n + a (f n)
  have t : Tendsto g atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with i e
    exact e.trans (Nat.le_add_right ..)
  have d (n : ℕ) : a (f n) ≤ f (g n) := (Nat.le_add_left _ _).trans h.le_apply
  let r := fun n => a (f (g n)) - a (f n)
  refine ⟨r,fun n => ⟨f (g n),?_,?_⟩,fun x => ?_⟩
  · have := d n
    dsimp only [r,a] at *
    omega
  · exact Nat.sub_le .. 
  have q := tendsto_pi_nhds.mp p x
  have b := (q.comp t).div' q
  rw [div_self'] at b
  refine b.congr fun n => ?_
  change z x ^ a (f (g n)) / z x ^ a (f n) = _
  rw [show a (f (g n)) = r n + a (f n) by
    have := d n
    dsimp only [r,a] at *
    omega,pow_add,mul_div_cancel_right]

end CollatzConjecture.Ceiling.TritPhaseMoments

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma prism_atom_return (d : ℕ) {r : ℕ → ℕ}
    (p : ∀ x, Tendsto (fun n => (prismOrigin x ^ d)^r n) atTop (𝓝 1)) :
    Tendsto (fun n => prismCoeff (d*r n)) atTop (𝓝 (netLimit : ℂ)) := by
  rw [← prism_zero]
  refine tendsto_tsum_of_dominated_convergence keptTrit_summable.norm
    (fun x => ?_) (Eventually.of_forall fun _ _ => prism_atom_bound ..)
  have t := ((prism_coe_cont.tendsto 1).comp (p x)).const_mul (keptTrit x:ℂ)
  simp only [Function.comp_def,Circle.coe_one,mul_one] at t
  simp only [prismAtom,pow_zero,mul_one,pow_mul]
  exact t.congr fun n => by simp only [Circle.coe_pow]

/-- The measured complex coefficients come back arbitrarily close
to the signed escape rate with bounded gaps along every set of multiples.
The zero frequency need never be observed. -/
theorem prism_blocks (d : ℕ) (u : 0 < C) :
    ∃ L : ℕ, ∀ b : ℕ, ∃ m : ℕ, b ≤ m ∧ m ≤ b+L ∧
      dist (prismCoeff (d*m)) (netLimit:ℂ) < C := by
  by_contra v
  push Not at v
  choose a h using v
  obtain ⟨r,q,p⟩ := prism_return (fun x => prismOrigin x ^ d) a
  obtain ⟨n,f⟩ := ((prism_atom_return d p).eventually (Metric.ball_mem_nhds _ u)).exists
  obtain ⟨i,l,e⟩ := q n
  exact (h i _ l e).not_gt f

theorem prism_signal (p : ¬Bounded x) (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ b : ℕ, ∃ m : ℕ, b ≤ m ∧ m ≤ b+L ∧
      ∀ᶠ k in atTop, c < ‖prismTest k (d*m)‖ := by
  have t := net_pos p
  obtain ⟨L,h⟩ := prism_blocks d (half_pos t)
  refine ⟨netLimit/2,half_pos t,L,fun b => ?_⟩
  obtain ⟨m,l,e,u⟩ := h b
  have a : netLimit/2 < ‖prismCoeff (d*m)‖ := by
    have z := norm_sub_norm_le (netLimit:ℂ) (prismCoeff (d*m))
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos t,← dist_eq_norm,dist_comm] at z
    linarith
  exact ⟨m,l,e,(prism_modulus _).eventually (lt_mem_nhds a)⟩

end CollatzConjecture.Ceiling.TritPhaseMoments

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- The signed sum over the phase vector z. -/
noncomputable def prismValue (z : ℕ → Circle) : ℂ :=
  ∑' x, (keptTrit x:ℂ) * (z x:ℂ)

lemma prism_value_limit {f : ℕ → ℕ → Circle} {z : ℕ → Circle} (p : Tendsto f atTop (𝓝 z)) :
    Tendsto (fun n => prismValue (f n)) atTop (𝓝 (prismValue z)) := by
  refine tendsto_tsum_of_dominated_convergence keptTrit_summable.norm
    (fun x => ?_) (Eventually.of_forall fun n x => ?_)
  · exact ((prism_coe_cont.tendsto _).comp (tendsto_pi_nhds.mp p x)).const_mul _
  rw [norm_mul,Complex.norm_real,Circle.norm_coe,mul_one]

lemma prism_value_one : prismValue (fun _ => 1) = (netLimit : ℂ) := by
  simp only [prismValue,Circle.coe_one,mul_one,netLimit,Complex.ofReal_tsum]

lemma prism_one_multiple (z : ℕ → Circle) (u : 0 < C) :
    ∃ a : ℕ, 0 < a ∧ dist (prismValue (fun x => z x ^ a)) (netLimit:ℂ) < C := by
  obtain ⟨r,h,g⟩ := prism_return z (fun _ => 1)
  have f : Tendsto (fun n x => z x ^ r n) atTop (𝓝 (fun _ => 1)) := tendsto_pi_nhds.mpr g
  have t := prism_value_limit f
  rw [prism_value_one] at t
  obtain ⟨n,q⟩ := (t.eventually (Metric.ball_mem_nhds _ u)).exists
  obtain ⟨_,e,_⟩ := h n
  exact ⟨r n,e,q⟩

/-- Bounded multiplier, uniform even in the initial spacing.
This is stronger at the origin than the bounded-gaps assertion. -/
theorem prism_multiples (u : 0 < C) :
    ∃ D : ℕ, 0 < D ∧ ∀ q : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ∧
      dist (prismCoeff (q*d)) (netLimit:ℂ) < C := by
  by_contra v
  push Not at v
  choose q h using fun i : ℕ => v (i+1) (Nat.succ_pos i)
  let F : ℕ → ℕ → Circle := fun n x => prismOrigin x ^ q n
  obtain ⟨z,f,b,p⟩ := CompactSpace.tendsto_subseq F
  obtain ⟨d,l,t⟩ := prism_one_multiple z u
  have w : Tendsto (fun n x => F (f n) x ^ d) atTop (𝓝 (fun x => z x ^ d)) :=
    tendsto_pi_nhds.mpr fun x => (tendsto_pi_nhds.mp p x).pow d
  have e := (prism_value_limit w).dist (tendsto_const_nhds (x:=(netLimit:ℂ)))
  obtain ⟨n,g,a⟩ := ((eventually_ge_atTop d).and (e.eventually (gt_mem_nhds t))).exists
  have r : d ≤ f n+1 := (g.trans (b.le_apply (x:=n))).trans (Nat.le_succ _)
  apply (h (f n) d l r).not_gt
  simpa only [prismValue,prismCoeff,prismAtom,F,Circle.coe_pow,pow_mul] using a

end CollatzConjecture.Ceiling.TritPhaseMoments

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma prism_chord (r : ℝ) : ‖(Circle.exp r : ℂ) - 1‖ ≤ |r| := by
  rw [Circle.coe_exp,mul_comm,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma prism_dilate (q r : ℕ) (j : ℤ) :
    ‖(prism 3:ℂ) ^ (q*r) - 1‖ ≤
      |q * (Real.log 3 / Real.log 2) - j| * r * (2 * Real.pi) := by
  let a := Real.log 3 / Real.log 2
  have v : Circle.exp (((q*a-j)*r)*(2*Real.pi)) = prism 3 ^ (q*r) := by
    rw [show (q*a-j)*r*(2*Real.pi) =
      ((q*r:ℕ):ℝ)*(a*(2*Real.pi)) - (j:ℝ)*(2*Real.pi)*r by push_cast;ring,
      mul_comm ((j:ℝ)*(2*Real.pi)),Circle.exp_sub,Circle.exp_natCast_mul,
      Circle.exp_natCast_mul,Circle.exp_intCast_mul,Circle.exp_two_pi,one_zpow,one_pow,div_one]
    rfl
  have h := prism_chord (((q*a-j)*r)*(2*Real.pi))
  rw [v,Circle.coe_pow,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r),
    abs_of_pos (by positivity : 0 < 2*Real.pi)] at h
  exact h

lemma prism_close {D : ℕ} (u : 0 < D) (v : 0 < t) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 16*D*t ∧
      ∀ r ≤ D*t, ‖(prism 3:ℂ)^(q*r) - 1‖ ≤ (1:ℝ)/2 := by
  obtain ⟨q,h,g,a⟩ := Real.exists_nat_abs_mul_sub_round_le (Real.log 3 / Real.log 2)
    (show 0 < 16*D*t by positivity)
  refine ⟨q,h,g,fun r e => ?_⟩
  have b : (r:ℝ) ≤ D*(t:ℝ) := by exact_mod_cast e
  refine le_trans (prism_dilate q r _) ((mul_le_mul
    (mul_le_mul a b (by positivity) (by positivity))
    (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four]) (by positivity) (by positivity)).trans ?_)
  push_cast
  field_simp
  linarith

end CollatzConjecture.Ceiling.TritPhaseMoments

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- A centered moment at one table. Its differences only need the
two endpoint tables and the diagonal values at birth. -/
noncomputable def prismTable (k m : ℕ) :=
  ∑ y ∈ range (3^k), if Odd y then (pulse k y:ℂ)*(prism y:ℂ)^m else 0

lemma prism_change (k m : ℕ) :
    prismTable (k+1) m - prismTable k m = prismTest k m := by
  let A (y : ℕ) := if Odd y then (pulse k y:ℂ)*(prism y:ℂ)^m else 0
  have v : (∑ y ∈ range (3^(k+1)), A y) = prismTable k m := by
    symm
    apply sum_subset (range_mono (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ k)))
    intro y _ h
    simp [pulse_boundary (le_of_not_gt (mt mem_range.mpr h))]
  have e : (∑ y ∈ range (3^(k+1)), (galeRow k y:ℂ)*(prism y:ℂ)^m) = prismTest k m := by
    symm
    apply sum_subset (range_mono (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ k)))
    intro y _ h
    simp [gale_off (le_of_not_gt (mt mem_range.mpr h))]
  rw [← v,← e,prismTable,← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases o : Odd y <;> simp [A,o,galeRow,sub_mul]

noncomputable def prismArc (m t : ℕ) :=
  ∑ i ∈ range t, (prism 3:ℂ)^(m*i)

lemma prism_finite (m k t : ℕ) :
    (prismTable (k+t) m - prismTable k m) / ((prism 3:ℂ)^k)^m =
      ∑ i ∈ range t, (prism 3:ℂ)^(m*i) *
        (prismTest (k+i) m / ((prism 3:ℂ)^(k+i))^m) := by
  have e := sum_range_sub (fun i => prismTable (k+i) m) t
  rw [Nat.add_zero] at e
  rw [← e,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.add_assoc,prism_change,pow_add,mul_pow,Nat.mul_comm m i,pow_mul]
  have z : (prism 3:ℂ) ≠ 0 := by
    intro r
    have := Circle.norm_coe (prism 3)
    rw [r,norm_zero] at this
    exact zero_ne_one this
  field_simp

theorem prism_window (m t : ℕ) :
    Tendsto (fun k => ‖prismTable (k+t) m - prismTable k m‖)
      atTop (𝓝 (‖prismArc m t‖ * ‖prismCoeff m‖)) := by
  have v : Tendsto (fun k => (prismTable (k+t) m - prismTable k m) / ((prism 3:ℂ)^k)^m)
      atTop (𝓝 (prismArc m t * prismCoeff m)) := by
    simp_rw [prism_finite,prismArc,sum_mul]
    exact tendsto_finsetSum _ (fun i _ =>
      ((prism_converges m).comp (tendsto_add_atTop_nat i)).const_mul _)
  simpa only [norm_div,norm_pow,Circle.norm_coe,one_pow,div_one,norm_mul] using v.norm

end CollatzConjecture.Ceiling.TritPhaseMoments

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma prism_arc_size (p : ∀ i < t, ‖(prism 3:ℂ)^(m*i) - 1‖ ≤ (1:ℝ)/2) :
    (t:ℝ)/2 ≤ ‖prismArc m t‖ := by
  have v : ‖prismArc m t - (t:ℂ)‖ ≤ (t:ℝ)/2 := by
    have e : (t:ℂ) = ∑ _i ∈ range t, (1:ℂ) := by simp
    rw [prismArc,e,← sum_sub_distrib]
    refine le_trans (norm_sum_le ..) ((sum_le_sum fun i k => p i (mem_range.mp k)).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have f := abs_norm_sub_norm_le (prismArc m t) (t:ℂ)
  rw [Complex.norm_natCast] at f
  linarith [(abs_le.mp (f.trans v)).1]

lemma prism_frequency (p : ¬Bounded x) :
    ∃ B : ℕ, 0 < B ∧ ∀ t : ℕ, 0 < t → ∃ m : ℕ, 0 < m ∧ m ≤ B*t ∧
      (t:ℝ)/2 ≤ ‖prismArc m t‖ ∧ netLimit/2 < ‖prismCoeff m‖ := by
  obtain ⟨D,u,h⟩ := prism_multiples (half_pos (net_pos p))
  refine ⟨16*D*D,by positivity,fun t v => ?_⟩
  obtain ⟨q,a,b,g⟩ := prism_close u v
  obtain ⟨d,l,r,j⟩ := h q
  refine ⟨q*d,by positivity,(Nat.mul_le_mul b r).trans_eq (by ring),prism_arc_size ?_,?_⟩
  · intro i e
    rw [Nat.mul_assoc]
    exact g _ (Nat.mul_le_mul r e.le)
  have z := norm_sub_norm_le (netLimit:ℂ) (prismCoeff (q*d))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (net_pos p),← dist_eq_norm,dist_comm] at z
  linarith

/-- Under escape, every window length admits a nonzero frequency no
larger than a fixed multiple of the length. Its limiting oscillation
between the endpoint tables is at least linear in the length. -/
theorem prism_linear (p : ¬Bounded x) :
    ∃ B : ℕ, 0 < B ∧ ∀ t : ℕ, 0 < t → ∃ m : ℕ, 0 < m ∧ m ≤ B*t ∧
      ∀ᶠ k in atTop, (t:ℝ) * (netLimit/4) <
        ‖prismTable (k+t) m - prismTable k m‖ := by
  obtain ⟨B,h,w⟩ := prism_frequency p
  refine ⟨B,h,fun t e => ?_⟩
  obtain ⟨m,l,r,v,a⟩ := w t e
  refine ⟨m,l,r,(prism_window m t).eventually (lt_mem_nhds ?_)⟩
  have b := mul_lt_mul_of_pos_left a (by positivity : 0 < (t:ℝ)/2)
  exact lt_of_eq_of_lt (by ring) (b.trans_le (mul_le_mul_of_nonneg_right v (norm_nonneg _)))

end CollatzConjecture.Ceiling.TritPhaseMoments

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- A moment of one table with the fourth-power threshold, with no
need to retain any values at the birth of the rows. -/
noncomputable def prismPeak (k m : ℕ) :=
  ∑ y ∈ range (3^k), if Odd y then
    (max (hRow k y - swellCut y) 0:ℝ) * (prism y:ℂ)^m else 0

lemma prism_peak_identity (m : ℕ) (hk : 0 < k) :
    prismPeak k m - prismTable k m =
      ∑' y, (swellAt swellCut k y:ℂ) * (prism y:ℂ)^m := by
  have g : ∀ y ∉ range (3^k), (swellAt swellCut k y:ℂ) * (prism y:ℂ)^m = 0 := by
    intro y hy
    simp [swellAt,mt mem_range.mpr hy]
  rw [tsum_eq_sum g,prismPeak,prismTable,← sum_sub_distrib]
  refine sum_congr rfl fun y hy => ?_
  have hl := mem_range.mp hy
  by_cases a : Odd y
  · rw [ite_eq_left a,ite_eq_left a,pulse_inside ((fits_trits hk).mpr hl),
      swellAt,ite_eq_left (And.intro a hl),← sub_mul,← Complex.ofReal_sub]
    rcases le_total (hRow k y) (swellCut y) with q|q
    · rw [max_eq_right (sub_nonpos.mpr q),min_eq_left q];push_cast;ring
    rw [max_eq_left (sub_nonneg.mpr q),min_eq_right q];push_cast;ring
  simp [a,swellAt]

theorem prism_peak_correction (m : ℕ) :
    Tendsto (fun k => prismPeak k m - prismTable k m) atTop
      (𝓝 (∑' y, (swellLimit swellCut y:ℂ) * (prism y:ℂ)^m)) := by
  obtain ⟨C,p⟩ : ∃ C, DepthBound C := h_osc
  have t : Tendsto (fun k => ∑' y, (swellAt swellCut k y:ℂ) * (prism y:ℂ)^m)
      atTop (𝓝 (∑' y, (swellLimit swellCut y:ℂ) * (prism y:ℂ)^m)) := by
    refine tendsto_tsum_of_dominated_convergence (swell_bill_sum p swell_admissible)
      (fun y => ((Complex.continuous_ofReal.tendsto _).comp
        (swell_at_limit swellCut y)).mul_const _) ?_
    filter_upwards [eventually_gt_atTop 0] with k hk y
    rw [norm_mul,Complex.norm_real,norm_pow,Circle.norm_coe,one_pow,mul_one]
    exact swell_error p swell_admissible hk y
  exact t.congr' ((eventually_gt_atTop 0).mono (fun _ hk => (prism_peak_identity m hk).symm))

end CollatzConjecture.Ceiling.TritPhaseMoments

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- The window law is the same for any family whose one-step errors
tend to zero at each frequency. -/
def prismWindowLaw (Z : ℕ → ℕ → ℂ) : Prop :=
  ∀ m t, Tendsto (fun k => ‖Z (k+t) m - Z k m‖)
    atTop (𝓝 (‖prismArc m t‖ * ‖prismCoeff m‖))

lemma prism_transmit {Z : ℕ → ℕ → ℂ}
    (h : ∀ m t, Tendsto (fun k => (Z (k+t) m - Z k m) -
      (prismTable (k+t) m - prismTable k m)) atTop (𝓝 0)) :
    prismWindowLaw Z := by
  intro m t
  have v := (h m t).norm
  rw [norm_zero] at v
  have e : Tendsto (fun k => ‖Z (k+t) m - Z k m‖ -
      ‖prismTable (k+t) m - prismTable k m‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) v
    rw [Real.norm_eq_abs]
    exact abs_norm_sub_norm_le .. 
  simpa only [zero_add,sub_add_cancel] using e.add (prism_window m t)

theorem prism_peak_window : prismWindowLaw prismPeak := by
  apply prism_transmit
  intro m t
  have a := prism_peak_correction m
  have b := (a.comp (tendsto_add_atTop_nat t)).sub a
  rw [sub_self] at b
  refine b.congr fun k => ?_
  simp only [Function.comp_apply]
  ring

theorem prism_growth {Z : ℕ → ℕ → ℂ} (h : prismWindowLaw Z) (p : ¬Bounded x) :
    ∃ B : ℕ, 0 < B ∧ ∀ t : ℕ, 0 < t → ∃ m : ℕ, 0 < m ∧ m ≤ B*t ∧
      ∀ᶠ k in atTop, (t:ℝ) * (netLimit/4) < ‖Z (k+t) m - Z k m‖ := by
  obtain ⟨B,hB,w⟩ := prism_frequency p
  refine ⟨B,hB,fun t e => ?_⟩
  obtain ⟨m,l,r,v,a⟩ := w t e
  refine ⟨m,l,r,(h m t).eventually (lt_mem_nhds ?_)⟩
  have b := mul_lt_mul_of_pos_left a (by positivity : 0 < (t:ℝ)/2)
  exact lt_of_eq_of_lt (by ring) (b.trans_le (mul_le_mul_of_nonneg_right v (norm_nonneg _)))

end CollatzConjecture.Ceiling.TritPhaseMoments

namespace CollatzConjecture.Ceiling.TritPhaseMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open SquareRootClock (DepthBound)
open InwardBalance (escapeRate escape_law escapeRate_nonneg)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- Simultaneous test on a square of positive frequencies and lengths.
The origin in frequency can be discarded. -/
def prismSmall (Z : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
    ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∀ t : ℕ, 0 < t → t ≤ N →
      ∀ m : ℕ, 0 < m → m ≤ N → ‖Z (k+t) m - Z k m‖ ≤ ε*N

lemma prism_rect {Z : ℕ → ℕ → ℂ} (h : prismWindowLaw Z) (q : NoDivergentOrbit)
    (N : ℕ) (u : 0 < C) :
    ∀ᶠ k in atTop, ∀ t : ℕ, t ≤ N → ∀ m : ℕ, m ≤ N →
      ‖Z (k+t) m - Z k m‖ < C := by
  have v : ∀ᶠ k in atTop, ∀ t ∈ range (N+1), ∀ m ∈ range (N+1),
      ‖Z (k+t) m - Z k m‖ < C := by
    refine (eventually_all_finset _).mpr fun t _ => (eventually_all_finset _).mpr fun m _ => ?_
    have f := h m t
    rw [prism_bounded q m,norm_zero,mul_zero] at f
    exact f.eventually (gt_mem_nhds u)
  simpa only [mem_range,Nat.lt_succ_iff] using v

lemma prism_width {B : ℕ} (u : 0 < B) (v : B ≤ N) :
    ∃ t : ℕ, 0 < t ∧ t ≤ N ∧ B*t ≤ N ∧ N ≤ 2*B*t := by
  have g : 0 < N/B := Nat.div_pos v u
  have h : N < (N/B+1)*B := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ N u
  refine ⟨N/B,g,Nat.div_le_self _ _,Nat.mul_div_le _ _,?_⟩
  rw [show 2*B*(N/B) = (N/B+N/B)*B by ring]
  exact h.le.trans (Nat.mul_le_mul_right _ (by omega))

theorem prism_test {Z : ℕ → ℕ → ℂ} (h : prismWindowLaw Z) :
    NoDivergentOrbit ↔ prismSmall Z := by
  constructor
  · intro q ε e M
    refine ⟨M+1,Nat.le_succ _,fun K => ?_⟩
    obtain ⟨k,r,p⟩ := ((eventually_ge_atTop K).and
      (prism_rect h q (M+1) (show 0 < ε*((M+1:ℕ):ℝ) by positivity))).exists
    exact ⟨k,r,fun t _ b m _ a => (p t b m a).le⟩
  intro q x _
  by_contra v
  obtain ⟨B,hB,f⟩ := prism_growth h v
  have g := net_pos v
  obtain ⟨N,r,p⟩ := q (netLimit/(8*B)) (by positivity) B
  obtain ⟨t,a,b,c,d⟩ := prism_width hB r
  obtain ⟨m,l,e,i⟩ := f t a
  obtain ⟨K,s⟩ := eventually_atTop.mp i
  obtain ⟨k,rk,hk⟩ := p K
  apply (s k rk).not_ge
  refine (hk t a b m l (e.trans c)).trans ?_
  have z : (N:ℝ) ≤ 2*B*(t:ℝ) := by exact_mod_cast d
  refine (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ netLimit/(8*B))).trans_eq ?_
  field_simp
  norm_num

end CollatzConjecture.Ceiling.TritPhaseMoments
