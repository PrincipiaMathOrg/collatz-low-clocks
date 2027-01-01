import Collatz.Community.Ledger.InverseDigitDepths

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
# Actual suffixes conditional on the terminal trit residue

Write y_i = U^i a and A_t(y) for the total number of halvings in
the first t odd steps starting from y. At a positive odd unit y
the inverse of the conditional probability of the last t actual
valuations, given the resulting trit residue at depth n+t, is

  Q(y,n,t) = 2^A_t(y) * pi_{n+t}(U^t y) / pi_n(y).

All results are in terms of this explicit finite-table ratio
(ilexRatio, ilex_table), using the project's Syracuse PMF.

* ilex_envelope, ilex_suffix. On a hypothetical escape starting
  at an odd unit a, Q(y_i,n,t) tends to 1 uniformly in all n >= i
  and all t >= 0. For shorter tables there is a prefix correction.
* ilex_bounded. On bounded paths Q(y,n,t) grows at least exponentially
  in t, with a base depending on y but independent of n.
* ilex_equal. NoDivergentOrbit is equivalent to finding arbitrarily
  large X and one common t with Q(y,X,t) >= 2 throughout
  X <= y < 3X/2, y = 5 mod 6.
* ilex_flexible, ilex_sparse. Varying depths and lengths are
  allowed. In particular at X = 2^(20m), use depth 1701*524272^m
  by the orbit bound of ShortcutSparsity.

The work extends InverseDigitDepths from the comparison with one
digit to all other suffixes simultaneously. It gives the criterion,
not the missing cofinal inequality.
-/

namespace CollatzConjecture.Ceiling.ConditionalSuffixTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels InverseDigitDepths
open ShortcutSparsity (orbit_twentieth every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}



/-- Inflow from the other valuation suffixes of length t. -/
noncomputable def ilexExtra (y n t : ℕ) :=
  hRow (n+t) (oddAdvance^[t] y) - oddDiscount y t * hRow n y

lemma ilex_succ (y n t : ℕ) :
    ilexExtra y n (t+1) = basilExtra (n+t) (oddAdvance^[t] y) +
      factor (oddAdvance^[t] y) * ilexExtra y n t := by
  rw [ilexExtra,ilexExtra,basilExtra,Function.iterate_succ_apply',← Nat.add_assoc,
    oddDiscount,prod_range_succ,oddDiscount]
  ring

lemma ilex_nn (o : Odd y) (n t : ℕ) : 0 ≤ ilexExtra y n t :=
  sub_nonneg.mpr (basil_propagate o n t)

theorem ilex_level (o : Odd y) (v : ¬Bounded y) (n t : ℕ) :
    ilexExtra y n t ≤ harmonicLevel {oddAdvance^[t] y} (n+t) - harmonicLevel {y} n := by
  induction t with
  | zero => simp [ilexExtra,oddDiscount]
  | succ t ih =>
    let z := oddAdvance^[t] y
    have q : ¬Cyclic (oddAdvance z) :=
      dahlia_off (escaping_later v (clock_reach odd_advance_clock y t)) 1
    have e := basil_upper (show Odd z from laurel_odd o t) q (n+t)
    have g := mul_le_of_le_one_left (ilex_nn o n t) (factor_le z)
    rw [ilex_succ,Function.iterate_succ_apply',← Nat.add_assoc]
    exact (add_le_add e (g.trans ih)).trans (by unfold z;linarith)

theorem ilex_cost (p : DensityList f) (o : Odd y)
    (v : ¬Bounded y) (c : DahliaFloor C) (n t : ℕ) :
    ilexExtra y n t ≤ 22*C*(f (oddAdvance^[t] y)-f y) :=
  (ilex_level o v n t).trans (dahlia_all p o (dahlia_off v _) c n).2

end CollatzConjecture.Ceiling.ConditionalSuffixTest

namespace CollatzConjecture.Ceiling.ConditionalSuffixTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels InverseDigitDepths
open ShortcutSparsity (orbit_twentieth every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}





/-- Reciprocal of the conditional probability of the last t observed
valuations, given the resulting trit residue at depth n+t. -/
noncomputable def ilexRatio (y n t : ℕ) :=
  hRow (n+t) (oddAdvance^[t] y) / (oddDiscount y t * hRow n y)

lemma ilex_pos (o : Odd y) (u : ¬3 ∣ y) (n : ℕ) :
    0 < hRow n y := div_pos (unit_trit u n) (by exact_mod_cast o.pos)

lemma ilex_base (o : Odd y) (u : ¬3 ∣ y) (n t : ℕ) :
    1 ≤ ilexRatio y n t :=
  (one_le_div (mul_pos (odd_discount_range ..).1 (ilex_pos o u n))).mpr
    (basil_propagate o n t)

lemma ilex_identity (o : Odd y) (u : ¬3 ∣ y) (n t : ℕ) :
    (ilexRatio y n t - 1) * (oddDiscount y t * hRow n y) = ilexExtra y n t := by
  have b := mul_pos (odd_discount_range y t).1 (ilex_pos o u n)
  rw [ilexRatio,sub_mul,div_mul_cancel₀ _ b.ne',one_mul,ilexExtra]

theorem ilex_table (o : Odd y) (n t : ℕ) :
    ilexRatio y n t =
      (2:ℝ)^(indigoBits y t) *
        syracPMFMassVector (n+t) ((oddAdvance^[t] y : ℕ) : ZMod (3^(n+t))) /
          syracPMFMassVector n (y : ZMod (3^n)) := by
  have w : 0 < (y:ℝ) := by exact_mod_cast o.pos
  have g : 0 < (oddAdvance^[t] y:ℝ) := by exact_mod_cast (laurel_odd o t).pos
  have d := (odd_discount_range y t).1
  simp only [ilexRatio,hRow,h,pow_add]
  generalize syracPMFMassVector (n+t) ((oddAdvance^[t] y : ℕ) : ZMod (3^(n+t))) = u
  generalize syracPMFMassVector n (y : ZMod (3^n)) = v
  by_cases f : v = 0
  · simp [f]
  field_simp
  linear_combination -u * indigo_clock o t

end CollatzConjecture.Ceiling.ConditionalSuffixTest

namespace CollatzConjecture.Ceiling.ConditionalSuffixTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels InverseDigitDepths
open ShortcutSparsity (orbit_twentieth every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}



lemma ilex_kept (a i t : ℕ) :
    kept a ≤ oddDiscount (oddAdvance^[i] a) t := by
  rw [laurel_path a i]
  exact (mul_le_of_le_one_left (kept_range _).1 (odd_discount_range _ _).2).trans
    (indigo_discount ..)

theorem ilex_envelope (p : DensityList f) (o : Odd a)
    (u : ¬3 ∣ a) (v : ¬Bounded a) :
    ∃ B : ℝ, 0 < B ∧ ∀ i n t : ℕ,
      basilLag a (i-n) * (ilexRatio (oddAdvance^[i] a) n t - 1) ≤
        B * (f (oddAdvance^[i+t] a)-f (oddAdvance^[i] a)) := by
  obtain ⟨C,c⟩ := dahlia_floor
  obtain ⟨b,w,h⟩ := basil_all o u v
  have g := mul_pos (kept_pos v) w
  refine ⟨22*C/(kept a*b),div_pos (mul_pos (by norm_num) c.1) g,fun i n t => ?_⟩
  let z := oddAdvance^[i] a
  have l : Odd z := laurel_odd o i
  have r : ¬3 ∣ z := basil_head o u i
  rw [div_mul_eq_mul_div,le_div_iff₀ g]
  calc
    _ = (ilexRatio z n t - 1) * (kept a * (b*basilLag a (i-n))) := by unfold z;ring
    _ ≤ (ilexRatio z n t - 1) * (oddDiscount z t * hRow n z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (ilex_kept a i t) (h i n)
        (mul_nonneg w.le (basil_lag_pos ..).le) (odd_discount_range ..).1.le)
        (sub_nonneg.mpr (ilex_base l r n t))
    _ = ilexExtra z n t := ilex_identity l r n t
    _ ≤ 22*C*(f (oddAdvance^[t] z)-f z) :=
      ilex_cost p l (escaping_later v (clock_reach odd_advance_clock a i)) c n t
    _ = _ := by unfold z;rw [add_comm i t,Function.iterate_add_apply]

theorem ilex_uniform (o : Odd a) (u : ¬3 ∣ a) (v : ¬Bounded a) (e : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ n t : ℕ,
      basilLag a (i-n)*(ilexRatio (oddAdvance^[i] a) n t - 1) < ε := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨B,h,g⟩ := ilex_envelope p o u v
  have w : Tendsto (fun i => B*(dahliaMass f a-f (oddAdvance^[i] a))) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using
      ((dahlia_density p a).const_sub (dahliaMass f a)).const_mul B
  filter_upwards [w.eventually (gt_mem_nhds e)] with i hi
  intro n t
  exact (g i n t).trans_lt ((mul_le_mul_of_nonneg_left
    (sub_le_sub (dahlia_bound p a _) le_rfl) h.le).trans_lt hi)

theorem ilex_suffix (o : Odd a) (u : ¬3 ∣ a) (v : ¬Bounded a) (e : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ n t : ℕ, i ≤ n →
      ilexRatio (oddAdvance^[i] a) n t < 1+ε := by
  filter_upwards [ilex_uniform o u v e] with i hi
  intro n t g
  have b := hi n t
  rw [Nat.sub_eq_zero_of_le g,basil_start,one_mul] at b
  linarith only [b]

end CollatzConjecture.Ceiling.ConditionalSuffixTest

namespace CollatzConjecture.Ceiling.ConditionalSuffixTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels InverseDigitDepths
open ShortcutSparsity (orbit_twentieth every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}



lemma ilex_grow (o : Odd y) (u : ¬3 ∣ y) (n t : ℕ) :
    (1+basilShare (oddAdvance^[t] y) (n+t))*ilexRatio y n t ≤ ilexRatio y n (t+1) := by
  let z := oddAdvance^[t] y
  have b : Odd z := laurel_odd o t
  have p := mul_pos (odd_discount_range y t).1 (ilex_pos o u n)
  have f : oddDiscount y (t+1) * hRow n y =
      factor z * (oddDiscount y t * hRow n y) := by
    rw [oddDiscount,prod_range_succ,oddDiscount];unfold z;ring
  have w := (basil_product b (unit_trit (basil_head o u t) (n+t))).le.trans
    (basil_split b (n+t))
  rw [basilExtra] at w
  rw [ilexRatio,ilexRatio,f,← Nat.add_assoc,Function.iterate_succ_apply',← mul_div_assoc,
    le_div_iff₀ (mul_pos (factor_pos _) p),← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ p.ne']
  change (1+basilShare z (n+t))*hRow (n+t) z * factor z ≤ _
  linarith only [w]

theorem ilex_bounded (o : Odd y) (u : ¬3 ∣ y) (v : Bounded y) :
    ∃ B : ℝ, 0 < B ∧ ∀ n t : ℕ, (1+B)^t ≤ ilexRatio y n t := by
  obtain ⟨B,h,g⟩ := basil_bounded o u v
  refine ⟨B,h,fun n t => ?_⟩
  induction t with
  | zero => rw [pow_zero];exact ilex_base o u _ _
  | succ t ih =>
    rw [pow_succ']
    exact le_trans (mul_le_mul (add_le_add le_rfl (g t (n+t))) ih (by positivity)
      (add_nonneg (by norm_num) (basil_nonneg ..))) (ilex_grow o u n t)

theorem ilex_witness (o : Odd y) (u : ¬3 ∣ y) (v : Bounded y) (C : ℝ) :
    ∃ t : ℕ, ∀ n : ℕ, C ≤ ilexRatio y n t := by
  obtain ⟨b,h,g⟩ := ilex_bounded o u v
  obtain ⟨t,l⟩ := pow_unbounded_of_one_lt C (show 1 < 1+b by linarith)
  exact ⟨t,fun n => l.le.trans (g n _)⟩

end CollatzConjecture.Ceiling.ConditionalSuffixTest

namespace CollatzConjecture.Ceiling.ConditionalSuffixTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels InverseDigitDepths
open ShortcutSparsity (orbit_twentieth every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}



/-- Odd addresses where a first passage from below X is possible. -/
def IlexGate (X y : ℕ) :=
  X ≤ y ∧ 2*y < 3*X ∧ y % 6 = 5

/-- Either the elementary count or the project's sparse-orbit bound is
enough prehistory. Only the states before the crossing are counted. -/
def IlexDepth (X n : ℕ) :=
  X ≤ n ∨ ∃ m : ℕ, X ≤ 2^(20*m) ∧ 1701*524272^m ≤ n

lemma ilex_arrival (o : Odd a) (v : ¬Bounded a) (X : ℕ) (g : a < X) :
    ∃ i : ℕ, IlexGate X (oddAdvance^[i] a) ∧ ∀ j < i, oddAdvance^[j] a < X := by
  have e : ∃ i : ℕ, X ≤ oddAdvance^[i] a := by
    obtain ⟨i,u⟩ := ((odd_high v).eventually (eventually_ge_atTop X)).exists
    rw [oddPath,stem_odd o] at u
    exact ⟨i,u⟩
  let i := Nat.find e
  have u : X ≤ oddAdvance^[i] a := Nat.find_spec e
  have l (j : ℕ) (w : j < i) : oddAdvance^[j] a < X := lt_of_not_ge (Nat.find_min e w)
  refine ⟨i,⟨u,?_⟩,l⟩
  have b : i ≠ 0 := by intro h;rw [h,Function.iterate_zero_apply] at u;omega
  obtain ⟨j,h⟩ := Nat.exists_eq_succ_of_ne_zero b
  have r := l j (by omega)
  rw [h,Function.iterate_succ_apply'] at u ⊢
  obtain ⟨q,f⟩ := indigo_up (laurel_odd o j) (r.trans_le u)
  have w := T_odd (laurel_odd o j)
  have z := Nat.odd_iff.mp (laurel_odd o (j+1))
  rw [Function.iterate_succ_apply'] at z
  constructor <;> omega

lemma ilex_inj (o : Odd a) (v : ¬Bounded a) :
    Function.Injective fun i : ℕ => oddAdvance^[i] a := by
  intro i j h
  apply odd_successive v
  rwa [oddPath,oddPath,stem_odd o]

lemma ilex_depth (o : Odd a) (v : ¬Bounded a) (X : ℕ)
    (l : ∀ j < i, oddAdvance^[j] a < X) (g : IlexDepth X n) : i ≤ n := by
  let S := (range i).image fun j => oddAdvance^[j] a
  have z : S.card = i := (card_image_of_injective _ (ilex_inj o v)).trans (card_range i)
  have h (y : ℕ) (b : y ∈ S) : y < X ∧ Arrive y a := by
    obtain ⟨j,w,rfl⟩ := mem_image.mp b
    exact ⟨l j (mem_range.mp w),
      arrive_ordinary_odd (laurel_odd o j) (clock_reach odd_advance_clock _ _)⟩
  rw [← z]
  rcases g with b|⟨m,c,w⟩
  · have e : S ⊆ range n := fun y hy => mem_range.mpr ((h y hy).1.trans_le b)
    exact (card_le_card e).trans (card_range n).le
  refine le_trans (card_le_card ?_) ((orbit_twentieth a m).trans w)
  exact fun y hy => mem_filter.mpr ⟨mem_range.mpr ((h y hy).1.trans_le c),(h y hy).2⟩

end CollatzConjecture.Ceiling.ConditionalSuffixTest

namespace CollatzConjecture.Ceiling.ConditionalSuffixTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels InverseDigitDepths
open ShortcutSparsity (orbit_twentieth every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}



/-- Every sufficiently high shell contains an address where the observed
suffix dominates all the alternatives, for every admissible comparison
depth and every length at once. -/
theorem ilex_obstruction (v : ¬Bounded x) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ y : ℕ, IlexGate X y ∧
      ∀ n t : ℕ, IlexDepth X n → ilexRatio y n t < 1+ε := by
  obtain ⟨a,_,q,h,_⟩ := indigo_failure v e 0
  have o : Odd a := Nat.odd_iff.mpr (by omega)
  obtain ⟨N,w⟩ := eventually_atTop.mp (ilex_suffix o (by omega) h e)
  have f : ∀ᶠ X : ℕ in atTop, ∀ j ∈ range N, oddAdvance^[j] a < X :=
    (eventually_all_finset _).mpr fun j _ => eventually_gt_atTop _
  filter_upwards [f,eventually_gt_atTop a] with X g l
  obtain ⟨i,u,r⟩ := ilex_arrival o h X l
  have d : N ≤ i := le_of_not_gt fun p => (g i (mem_range.mpr p)).not_ge u.1
  exact ⟨_,u,fun n t k => w i d n t (ilex_depth o h _ r k)⟩

lemma ilex_gate (h : IlexGate N y) : Odd y ∧ ¬3 ∣ y := by
  obtain ⟨_,_,u⟩ := h
  exact ⟨Nat.odd_iff.mpr (by omega),by omega⟩

/-- On bounded paths a single length works for the whole shell, at
every prehistory depth, with any fixed amplification. -/
theorem ilex_shell (p : NoDivergentOrbit) (X : ℕ) (C : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ y : ℕ, IlexGate X y → ∀ n : ℕ, C ≤ ilexRatio y n t := by
  have f : ∀ᶠ t : ℕ in atTop, ∀ y ∈ range (3*X), IlexGate X y →
      ∀ n : ℕ, C ≤ ilexRatio y n t := by
    refine (eventually_all_finset _).mpr fun y _ => ?_
    by_cases q : IlexGate X y
    · obtain ⟨o,u⟩ := ilex_gate q
      obtain ⟨b,h,g⟩ := ilex_bounded o u (p y o.pos)
      have e := tendsto_pow_atTop_atTop_of_one_lt (show 1 < 1+b by linarith)
      filter_upwards [e.eventually (eventually_ge_atTop C)] with t r
      exact fun _ n => r.trans (g n t)
    exact Eventually.of_forall fun _ w => (q w).elim
  filter_upwards [f] with t ht
  intro y u
  exact ht y (mem_range.mpr (by have := u.2.1;omega)) u

end CollatzConjecture.Ceiling.ConditionalSuffixTest

namespace CollatzConjecture.Ceiling.ConditionalSuffixTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels InverseDigitDepths
open ShortcutSparsity (orbit_twentieth every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}





/-- A common window in two finite trit tables. The PMFs are evaluated
only at the actual initial and terminal odd addresses. -/
def IlexTest (X n t : ℕ) :=
  ∀ y : ℕ, IlexGate X y →
    2 * syracPMFMassVector n (y : ZMod (3^n)) ≤
      (2:ℝ)^(indigoBits y t) *
        syracPMFMassVector (n+t) ((oddAdvance^[t] y : ℕ) : ZMod (3^(n+t)))

lemma ilex_event (X n t : ℕ) :
    IlexTest X n t ↔ ∀ y : ℕ, IlexGate X y → 2 ≤ ilexRatio y n t := by
  refine forall_congr' fun y => imp_congr_right fun q => ?_
  obtain ⟨o,u⟩ := ilex_gate q
  have g : 0 < syracPMFMassVector n (y : ZMod (3^n)) := by
    have e := unit_trit u n
    rw [h] at e
    exact pos_of_mul_pos_right e (by positivity)
  rw [ilex_table o,le_div_iff₀ g]

/-- On arbitrarily large shells allow each address to choose its own
two depths. A fixed positive excess above 1 is sufficient. -/
theorem ilex_flexible (e : 0 < ε) :
    (∀ M : ℕ, ∃ X ≥ M, ∀ y : ℕ, IlexGate X y →
      ∃ n t : ℕ, IlexDepth X n ∧ 1+ε ≤ ilexRatio y n t) ↔ NoDivergentOrbit := by
  constructor
  · intro p x _
    by_contra v
    obtain ⟨M,h⟩ := eventually_atTop.mp (ilex_obstruction v e)
    obtain ⟨X,l,r⟩ := p M
    obtain ⟨y,f,b⟩ := h X l
    obtain ⟨n,t,q,a⟩ := r y f
    exact (b n t q).not_ge a
  intro p M
  obtain ⟨t,g⟩ := (ilex_shell p M (1+ε)).exists
  exact ⟨M,le_rfl,fun y q => ⟨M,t,Or.inl le_rfl,g y q M⟩⟩

theorem ilex_test (D : ℕ → ℕ) (g : ∀ X, IlexDepth X (D X)) :
    (∀ M : ℕ, ∃ X ≥ M, ∃ t : ℕ, IlexTest X (D X) t) ↔ NoDivergentOrbit := by
  constructor
  · intro p
    refine (ilex_flexible (ε:=1) (by norm_num)).mp fun M => ?_
    obtain ⟨X,l,t,h⟩ := p M
    refine ⟨X,l,fun y q => ⟨D X,t,g X,?_⟩⟩
    simpa only [one_add_one_eq_two] using (ilex_event ..).mp h y q
  intro p M
  obtain ⟨t,w⟩ := (ilex_shell p M 2).exists
  exact ⟨M,le_rfl,t,(ilex_event ..).mpr fun y q => w y q (D M)⟩

theorem ilex_equal :
    (∀ M : ℕ, ∃ X ≥ M, ∃ t : ℕ, IlexTest X X t) ↔ NoDivergentOrbit :=
  ilex_test id fun _ => Or.inl le_rfl

end CollatzConjecture.Ceiling.ConditionalSuffixTest

namespace CollatzConjecture.Ceiling.ConditionalSuffixTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels InverseDigitDepths
open ShortcutSparsity (orbit_twentieth every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}



/-- Specialization to the thinner tables supplied by orbit_twentieth.
The depth is o(X^(19/20)) for X = 2^(20*m). -/
theorem ilex_sparse :
    (∀ M : ℕ, ∃ m ≥ M, ∃ t : ℕ,
      IlexTest (2^(20*m)) (1701*524272^m) t) ↔ NoDivergentOrbit := by
  constructor
  · intro p
    refine (ilex_flexible (ε:=1) (by norm_num)).mp fun M => ?_
    obtain ⟨m,l,t,h⟩ := p M
    have q : M ≤ 2^(20*m) := le_trans (show M ≤ 20*m by omega)
      (Nat.lt_pow_self (by decide : 1 < 2)).le
    refine ⟨_,q,fun y g => ⟨_,t,Or.inr ⟨m,le_rfl,le_refl _⟩,?_⟩⟩
    simpa only [one_add_one_eq_two] using (ilex_event ..).mp h y g
  intro p M
  obtain ⟨t,w⟩ := (ilex_shell p (2^(20*M)) 2).exists
  exact ⟨M,le_rfl,t,(ilex_event ..).mpr fun y q => w y q _⟩

end CollatzConjecture.Ceiling.ConditionalSuffixTest
