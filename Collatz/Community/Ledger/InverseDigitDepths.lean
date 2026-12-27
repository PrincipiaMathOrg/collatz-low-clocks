import Collatz.Community.Ledger.MovingOddLevels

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
# Competing inverse digits at any depth

This is a response to Eric Hou's question about carrying the cost of
a competing inverse digit. Use U for the odd map, pi_n for the trit
law, y_i = U^i a and A_r for the sum of the first r valuations. The
first shortcut split gives a competitor with relative contribution
J_n(y) = pi_{n+1}(3y+1)/pi_n(y) at a unit y (basilShare).

* basil_peak. On an escape starting at an odd unit a,
  sum_i sup_n (2^A_r / 3^r) J_n(y_i) < infinity, where r = (i-n)_+.
  Tables reaching at least back to the start have no prefactor.
  The depth is maximized separately at each step.
* basil_iff. For any choice of one depth at each i the series above
  is summable iff a escapes. On bounded paths the summands have a
  common positive lower bound. See also basil_deep_iff.
* basil_trace_iff. This equivalence holds for the limiting trit
  weights too, with no prefactor.
* basil_absolute. Without a denominator, the whole extra inflow
  W_{n+1}(Uy) - beta(y) W_n(y) also has a summable envelope on
  escape. Here W_n(y)=3^n*pi_n(y)/y and beta(y)=3y/(3y+1).

The point is that the entire competing inflow is paid for by a
single increase in the harmonic inverse level (basil_upper), hence
by MovingOddLevels. The lower bound on the denominator uses the
actual product along a segment and the fixed-unit trace floor.
The universal divergence needed for boundedness is open.
-/

namespace CollatzConjecture.Ceiling.InverseDigitDepths
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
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



lemma basil_zero (o : Odd y) (k : ℕ) :
    ashLevel {y} k 0 = hRow k y := by
  rw [ashLevel,tsum_eq_single y]
  · have h : AshHit {y} 0 y := (ash_base o).mpr (mem_singleton_self _)
    rw [ashOdd,flag_yes h,one_mul,rowOdd,ite_eq_left o]
  intro z h
  simp [ash_start,ashInitial,h]

lemma basil_slice (v : ¬Cyclic y) (o : Odd x) (k n : ℕ) :
    ashSlice {y} k n x =
      if oddAdvance^[n+1] x = y then tableCost k x else 0 := by
  have e := dahlia_time o v (n+1)
  rw [ash_step o] at e
  rw [ashSlice,ashCorrect,ashInitial]
  by_cases q : AshHit {y} n (T x)
  · have l : x ∉ ({y} : Finset ℕ) := by
      intro hx
      have g : oddPath x (n+1) = y := (ash_path o n).trans (mem_singleton.mp q.1)
      have f : oddPath x 0 = y := (stem_odd o).trans (mem_singleton.mp hx)
      have := dahlia_once v g f
      omega
    rw [flag_yes q,ite_eq_right l,ite_eq_left (e.mp ⟨l,q⟩),sub_zero,one_mul,one_mul]
  rw [flag_no q,ite_eq_right (fun p => q (e.mpr p).2),zero_mul,zero_mul]

lemma basil_even (e : ¬Odd x) (y k n : ℕ) : ashSlice {y} k n x = 0 := by
  simp [ashSlice,tableCost,e]

lemma basil_slice_nn (v : ¬Cyclic y) (k n x : ℕ) : 0 ≤ ashSlice {y} k n x := by
  by_cases o : Odd x
  · rw [basil_slice v o]
    split
    · exact table_nonneg ..
    exact le_rfl
  rw [basil_even o]

end CollatzConjecture.Ceiling.InverseDigitDepths

namespace CollatzConjecture.Ceiling.InverseDigitDepths
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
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



lemma basil_mono (v : ¬Cyclic (oddAdvance y)) (k n : ℕ) :
    (∑' x, ashSlice {y} k n x) ≤ (∑' x, ashSlice {oddAdvance y} k (n+1) x) := by
  have a : ¬Cyclic y := fun h => v (h.forward (clock_reach odd_advance_clock y 1))
  refine (ash_slice_sum ..).tsum_le_tsum (fun x => ?_) (ash_slice_sum ..)
  by_cases o : Odd x
  · rw [basil_slice a o,basil_slice v o,Function.iterate_succ_apply' _ (n+1)]
    by_cases q : oddAdvance^[n+1] x = y
    · simp [q]
    rw [ite_eq_right q]
    split
    · exact table_nonneg ..
    exact le_rfl
  rw [basil_even o,basil_even o]

lemma basil_self (o : Odd y) (v : ¬Cyclic (oddAdvance y)) (k : ℕ) :
    tableCost k y ≤ ∑' x, ashSlice {oddAdvance y} k 0 x := by
  have b := (ash_slice_sum {oddAdvance y} k 0).le_tsum y
    (fun z _ => basil_slice_nn v _ _ _)
  rwa [basil_slice v o,ite_eq_left (show oddAdvance^[0+1] y = oddAdvance y from rfl)] at b

/-- Discounted inflow from all parents other than the observed one. -/
noncomputable def basilExtra (n y : ℕ) :=
  hRow (n+1) (oddAdvance y) - factor y * hRow n y

theorem basil_paid (o : Odd y) (v : ¬Cyclic (oddAdvance y)) (k n : ℕ) :
    basilExtra (k+n) y ≤ ashLevel {oddAdvance y} k (n+1) - ashLevel {y} k n := by
  induction n generalizing k with
  | zero =>
    rw [Nat.add_zero,ash_level_step,basil_zero (show Odd (oddAdvance y) from laurel_odd o 1),basil_zero o,basilExtra]
    have b := basil_self o v k
    rw [show tableCost k y = (1-factor y)*hRow k y from table_pay ..] at b
    linarith only [b]
  | succ n ih =>
    rw [show k+(n+1)=k+1+n by omega,ash_level_step,ash_level_step {y}]
    linarith only [ih (k+1),basil_mono v k n]

theorem basil_upper (o : Odd y) (v : ¬Cyclic (oddAdvance y)) (n : ℕ) :
    basilExtra n y ≤ harmonicLevel {oddAdvance y} (n+1) - harmonicLevel {y} n := by
  simpa only [Nat.zero_add,harmonicLevel,ash_equal,ashLevel] using basil_paid o v 0 n

end CollatzConjecture.Ceiling.InverseDigitDepths

namespace CollatzConjecture.Ceiling.InverseDigitDepths
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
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





noncomputable def basilShare (y n : ℕ) :=
  h (n+1) (3*y+1) / (3*h n y)

lemma basil_nonneg (y n : ℕ) : 0 ≤ basilShare y n :=
  div_nonneg (h_nonneg ..) (mul_nonneg (by norm_num) (h_nonneg ..))

lemma basil_split (o : Odd y) (n : ℕ) :
    hRow (n+1) (3*y+1) ≤ basilExtra n y := by
  let r := syracuseExponent y
  have g : (2:ℝ)^r * (oddAdvance y:ℝ) = 3*y+1 := by
    exact_mod_cast (show 2^r * oddAdvance y = 3*y+1 by
      rw [indigo_syracuse o,two_pow_syracuseExponent_mul_syracuse])
  have yp : 0 < (y:ℝ) := by exact_mod_cast o.pos
  have w : 0 < (oddAdvance y:ℝ) := by
    exact_mod_cast (show Odd (oddAdvance y) from laurel_odd o 1).pos
  have a : hRow (n+1) (oddAdvance y)*(3*y+1:ℝ) =
      (2:ℝ)^r * h (n+1) (oddAdvance y) := by
    rw [hRow,← g]
    field_simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 3*y+1 by positivity)
  rw [basilExtra,sub_mul,a,factor,ite_eq_left o,hRow,hRow]
  push_cast
  have b := indigo_branch o n
  change _ ≤ (2:ℝ)^r * _ at b
  rw [div_mul_cancel₀ _ (by positivity)]
  have l : (3*(y:ℝ)/(3*y+1) * (h n y / y)) *
      (3*y+1) = 3 * h n y := by field_simp
  rw [l]
  linarith only [b]

lemma basil_product (o : Odd y) (b : 0 < h n y) :
    factor y * hRow n y * basilShare y n = hRow (n+1) (3*y+1) := by
  have v : (0:ℝ) < y := by exact_mod_cast o.pos
  rw [basilShare,factor,ite_eq_left o,hRow,hRow]
  push_cast
  field_simp

end CollatzConjecture.Ceiling.InverseDigitDepths

namespace CollatzConjecture.Ceiling.InverseDigitDepths
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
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



lemma basil_extra_nn (o : Odd y) (n : ℕ) : 0 ≤ basilExtra n y :=
  (h_row_nn ..).trans (basil_split o n)

lemma basil_propagate (o : Odd a) (n i : ℕ) :
    oddDiscount a i * hRow n a ≤ hRow (n+i) (oddAdvance^[i] a) := by
  induction i generalizing a n with
  | zero => simp [oddDiscount]
  | succ i ih =>
    rw [indigo_first,Function.iterate_succ_apply,show n+(i+1)=n+1+i by omega,mul_assoc]
    have q : Odd (oddAdvance a) := laurel_odd o 1
    exact le_trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp (basil_extra_nn o n))
      (odd_discount_range _ _).1.le) (ih q (n+1))

lemma basil_min {g : ℕ → ℝ} (p : ∀ i, 0 < g i) (h : 0 < C)
    (w : ∀ᶠ i in atTop, C ≤ g i) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, B ≤ g i := by
  obtain ⟨N,l⟩ := eventually_atTop.mp w
  obtain ⟨i,_,e⟩ := exists_min_image (range (N+1)) g ⟨N,mem_range.mpr (by omega)⟩
  refine ⟨min C (g i),lt_min h (p i),fun j => ?_⟩
  rcases le_total N j with v|v
  · exact (min_le_left ..).trans (l j v)
  exact (min_le_right ..).trans (e j (mem_range.mpr (by omega)))

lemma basil_floor (o : Odd y) (u : ¬3 ∣ y) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, B ≤ hRow n y := by
  obtain ⟨C,c⟩ := floor_exists
  have b := (half_lt_self c.1).trans_le (c.2 y u)
  have e := (positive_integer_trace y o.pos).eventually (lt_mem_nhds b)
  have h : (0:ℝ) < y := by exact_mod_cast o.pos
  exact basil_min (g:=fun n => hRow n y) (fun i => div_pos (unit_trit u i) h)
    (div_pos (half_pos c.1) h) (e.mono fun _ l => div_le_div_of_nonneg_right l.le h.le)

/-- Every depth reaching back at least to the start retains a common
positive lower bound. Here the start is an odd unit. -/
theorem basil_keep (o : Odd a) (u : ¬3 ∣ a) (v : ¬Bounded a) :
    ∃ B : ℝ, 0 < B ∧ ∀ i n : ℕ, i ≤ n → B ≤ hRow n (oddAdvance^[i] a) := by
  obtain ⟨b,h,g⟩ := basil_floor o u
  refine ⟨kept a*b,mul_pos (kept_pos v) h,fun i n l => ?_⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [add_comm i r]
  exact (mul_le_mul (indigo_discount a i) (g r) h.le
    (odd_discount_range ..).1.le).trans (basil_propagate o r i)

end CollatzConjecture.Ceiling.InverseDigitDepths

namespace CollatzConjecture.Ceiling.InverseDigitDepths
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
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



/-- The factor for the part of the observed path before the chosen
window. It equals one when the table covers the whole path. -/
noncomputable def basilLag (a r : ℕ) :=
  (2:ℝ)^(indigoBits a r) / 3^r

lemma basil_start (a : ℕ) : basilLag a 0 = 1 := by
  simp [basilLag,indigoBits]

lemma basil_lag_pos (a r : ℕ) : 0 < basilLag a r := by
  unfold basilLag
  positivity

lemma basil_clock (o : Odd a) (r : ℕ) :
    (kept a / a) * basilLag a r = kept (oddAdvance^[r] a) * hRow 0 (oddAdvance^[r] a) := by
  have b : 0 < (a:ℝ) := by exact_mod_cast o.pos
  have u : 0 < (oddAdvance^[r] a:ℝ) := by exact_mod_cast (laurel_odd o r).pos
  rw [basilLag,hRow,trit_zeroth,laurel_path a r]
  field_simp
  linear_combination kept (oddAdvance^[r] a) * indigo_clock o r

lemma basil_short (o : Odd a) (n r : ℕ) :
    (kept a / a) * basilLag a r ≤ hRow n (oddAdvance^[n+r] a) := by
  rw [basil_clock o,Function.iterate_add_apply]
  have h := basil_propagate (laurel_odd o r) 0 n
  rw [Nat.zero_add] at h
  exact le_trans (mul_le_mul_of_nonneg_right (indigo_discount ..) (h_row_nn ..)) h

lemma basil_all (o : Odd a) (u : ¬3 ∣ a) (v : ¬Bounded a) :
    ∃ B : ℝ, 0 < B ∧ ∀ i n : ℕ, B*basilLag a (i-n) ≤ hRow n (oddAdvance^[i] a) := by
  obtain ⟨b,h,g⟩ := basil_keep o u v
  have l : 0 < kept a / a := div_pos (kept_pos v) (by exact_mod_cast o.pos)
  refine ⟨min b (kept a / a),lt_min h l,fun i n => ?_⟩
  rcases le_total i n with w|w
  · rw [Nat.sub_eq_zero_of_le w,basil_start,mul_one]
    exact (min_le_left ..).trans (g i n w)
  have f := basil_short o n (i-n)
  rw [Nat.add_sub_of_le w] at f
  exact le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) (basil_lag_pos ..).le) f

end CollatzConjecture.Ceiling.InverseDigitDepths

namespace CollatzConjecture.Ceiling.InverseDigitDepths
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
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



lemma basil_cover (o : Odd y) (v : ¬Cyclic (oddAdvance y)) (n : ℕ) :
    basilExtra n y ≤ dahliaRise y 1 := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨C,c⟩ := dahlia_floor
  have b := dahlia_all p o (t:=1) v c
  exact (basil_upper o v n).trans (le_ciSup (f:=fun i =>
    harmonicLevel {oddAdvance y} (i+1)-harmonicLevel {y} i)
    ⟨_,Set.forall_mem_range.mpr fun i => (b i).2⟩ n)

lemma basil_head (o : Odd a) (u : ¬3 ∣ a) (i : ℕ) :
    ¬3 ∣ oddAdvance^[i] a := by
  cases i with
  | zero => exact u
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact indigo_unit (laurel_odd o i)

lemma basil_point (o : Odd a) (u : ¬3 ∣ a) (v : ¬Bounded a)
    (b : 0 < C) (h : ∀ i n, C*basilLag a (i-n) ≤ hRow n (oddAdvance^[i] a))
    (i n : ℕ) :
    basilLag a (i-n) * basilShare (oddAdvance^[i] a) n ≤
      dahliaRise (oddAdvance^[i] a) 1 / (C/2) := by
  let y := oddAdvance^[i] a
  have t : Odd y := laurel_odd o i
  have w : ¬Cyclic (oddAdvance y) :=
    dahlia_off (escaping_later v (clock_reach odd_advance_clock a i)) 1
  rw [le_div_iff₀ (half_pos b)]
  calc
    _ = ((1:ℝ)/2*(C*basilLag a (i-n)))*basilShare y n := by unfold y;ring
    _ ≤ factor y * hRow n y * basilShare y n :=
      mul_le_mul_of_nonneg_right (mul_le_mul (indigo_half t) (h i n)
        (mul_nonneg b.le (basil_lag_pos ..).le) (factor_pos _).le) (basil_nonneg ..)
    _ = hRow (n+1) (3*y+1) := basil_product t (unit_trit (basil_head o u i) _)
    _ ≤ basilExtra n y := basil_split t n
    _ ≤ dahliaRise y 1 := basil_cover t w n

theorem basil_rises (o : Odd a) (v : ¬Bounded a) :
    Summable (fun i => dahliaRise (oddAdvance^[i] a) 1) := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨A,c⟩ := dahlia_floor
  exact (dahlia_variation p o v c).1

end CollatzConjecture.Ceiling.InverseDigitDepths

namespace CollatzConjecture.Ceiling.InverseDigitDepths
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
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



/-- Peak over every comparison depth. The statement of the summability
test below supplies the upper bound needed for the real supremum. -/
noncomputable def basilPeak (a i : ℕ) :=
  ⨆ n, basilLag a (i-n) * basilShare (oddAdvance^[i] a) n

theorem basil_peak (o : Odd a) (u : ¬3 ∣ a) (v : ¬Bounded a) :
    Summable (basilPeak a) ∧ ∀ i n : ℕ,
      basilLag a (i-n) * basilShare (oddAdvance^[i] a) n ≤ basilPeak a i := by
  obtain ⟨C,b,h⟩ := basil_all o u v
  have g := basil_point o u v b h
  have r (i n : ℕ) : basilLag a (i-n) * basilShare (oddAdvance^[i] a) n ≤
      basilPeak a i := le_ciSup (f:=fun k => basilLag a (i-k) * basilShare (oddAdvance^[i] a) k)
    ⟨_,Set.forall_mem_range.mpr (g i)⟩ n
  exact ⟨Summable.of_nonneg_of_le (fun i =>
    (mul_nonneg (basil_lag_pos ..).le (basil_nonneg ..)).trans (r i i))
    (fun i => ciSup_le (g i)) ((basil_rises o v).div_const (C/2)),r⟩

/-- A nonnegative summable upper bound for every deeper table
simultaneously. It is the same bound as for the discounted short tables. -/
theorem basil_deep (o : Odd a) (u : ¬3 ∣ a) (v : ¬Bounded a) (i n : ℕ) (e : i ≤ n) :
    basilShare (oddAdvance^[i] a) n ≤ basilPeak a i := by
  have g := (basil_peak o u v).2 i n
  rwa [Nat.sub_eq_zero_of_le e,basil_start,one_mul] at g

theorem basil_select (o : Odd a) (u : ¬3 ∣ a) (v : ¬Bounded a) (N : ℕ → ℕ) :
    Summable fun i => basilLag a (i-N i) * basilShare (oddAdvance^[i] a) (N i) := by
  obtain ⟨b,h⟩ := basil_peak o u v
  exact Summable.of_nonneg_of_le (fun _ =>
    mul_nonneg (basil_lag_pos ..).le (basil_nonneg ..)) (fun i => h i (N i)) b

end CollatzConjecture.Ceiling.InverseDigitDepths

namespace CollatzConjecture.Ceiling.InverseDigitDepths
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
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



/-- The competing split at a fixed integer using the limiting trit law. -/
noncomputable def basilTrace (y : ℕ) :=
  traceValue (3*y+1) / (3*traceValue y)

lemma basil_trace_pos (u : ¬3 ∣ y) : 0 < basilTrace y := by
  obtain ⟨C,c⟩ := floor_exists
  exact div_pos (c.1.trans_le (c.2 _ (by omega)))
    (mul_pos (by norm_num) (c.1.trans_le (c.2 y u)))

lemma basil_limit (o : Odd y) (u : ¬3 ∣ y) :
    Tendsto (basilShare y) atTop (𝓝 (basilTrace y)) := by
  obtain ⟨C,c⟩ := floor_exists
  exact (single_trace_limit (3*y+1)).div ((positive_integer_trace y o.pos).const_mul 3)
    (mul_pos (by norm_num) (show 0 < traceValue y from c.1.trans_le (c.2 y u))).ne'

theorem basil_trace_sum (o : Odd a) (u : ¬3 ∣ a) (v : ¬Bounded a) :
    Summable fun i => basilTrace (oddAdvance^[i] a) := by
  refine Summable.of_nonneg_of_le (fun i => (basil_trace_pos (basil_head o u i)).le)
    (fun i => ?_) (basil_peak o u v).1
  apply le_of_tendsto (basil_limit (laurel_odd o i) (basil_head o u i))
  filter_upwards [eventually_ge_atTop i] with n hn
  exact basil_deep o u v _ _ hn

lemma basil_fixed (o : Odd y) (u : ¬3 ∣ y) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, B ≤ basilShare y n := by
  have b := basil_trace_pos u
  exact basil_min (g:=basilShare y) (fun n =>
    div_pos (unit_trit (by omega) _) (mul_pos (by norm_num) (unit_trit u n)))
    (half_pos b) (((basil_limit o u).eventually (lt_mem_nhds (half_lt_self b))).mono
      fun _ h => h.le)

end CollatzConjecture.Ceiling.InverseDigitDepths

namespace CollatzConjecture.Ceiling.InverseDigitDepths
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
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



lemma basil_bounded (o : Odd a) (u : ¬3 ∣ a) (v : Bounded a) :
    ∃ B : ℝ, 0 < B ∧ ∀ i n : ℕ, B ≤ basilShare (oddAdvance^[i] a) n := by
  obtain ⟨K,h⟩ := v
  let S := (range (K+1)).filter fun y => Odd y ∧ ¬3 ∣ y
  have f (i : ℕ) : oddAdvance^[i] a ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,laurel_odd o i,basil_head o u i⟩
    obtain ⟨j,r⟩ := clock_reach odd_advance_clock a i
    exact Nat.lt_succ_iff.mpr (r ▸ h j)
  have e (y : ℕ) : ∃ B : ℝ, 0 < B ∧ (y ∈ S → ∀ n : ℕ, B ≤ basilShare y n) := by
    by_cases q : y ∈ S
    · obtain ⟨t,l⟩ := (mem_filter.mp q).2
      obtain ⟨b,w,g⟩ := basil_fixed t l
      exact ⟨b,w,fun _ => g⟩
    exact ⟨1,by norm_num,fun w => (q w).elim⟩
  choose b w g using e
  obtain ⟨y,_,z⟩ := exists_min_image S b ⟨_,f 0⟩
  exact ⟨b y,w _,fun i n => (z _ (f i)).trans (g _ (f i) n)⟩

lemma basil_lag_lower (o : Odd a) (v : Bounded a) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℕ, B ≤ basilLag a r := by
  obtain ⟨K,h⟩ := v
  have p := o.pos.trans_le (h 0)
  have l : (0:ℝ) < K := by exact_mod_cast p
  have b : (0:ℝ) < a := by exact_mod_cast o.pos
  refine ⟨(a:ℝ)/K,div_pos b l,fun r => ?_⟩
  obtain ⟨i,q⟩ := clock_reach odd_advance_clock a r
  have g : (oddAdvance^[r] a:ℝ) ≤ K := by
    exact_mod_cast (show oddAdvance^[r] a ≤ K from q ▸ h i)
  rw [basilLag,div_le_div_iff₀ l (by positivity)]
  have w := indigo_clock o r
  exact le_trans (by rw [mul_comm,← w]) (le_trans
    (mul_le_of_le_one_right (by positivity) (odd_discount_range a r).2)
    (mul_le_mul_of_nonneg_left g (by positivity)))

end CollatzConjecture.Ceiling.InverseDigitDepths

namespace CollatzConjecture.Ceiling.InverseDigitDepths
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass MovingOddLevels
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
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



/-- Every selection of table depths, with the exact prefix factor,
has the same answer to the boundedness question. -/
theorem basil_iff (o : Odd a) (u : ¬3 ∣ a) (N : ℕ → ℕ) :
    (Summable fun i =>
      basilLag a (i-N i) * basilShare (oddAdvance^[i] a) (N i)) ↔ ¬Bounded a := by
  refine ⟨fun h v => ?_,fun v => basil_select o u v N⟩
  obtain ⟨b,t,g⟩ := basil_bounded o u v
  obtain ⟨c,l,f⟩ := basil_lag_lower o v
  apply (mul_pos l t).not_ge
  exact ge_of_tendsto' h.tendsto_atTop_zero fun i =>
    mul_le_mul (f (i-N i)) (g i (N i)) t.le (basil_lag_pos ..).le

theorem basil_deep_iff (o : Odd a) (u : ¬3 ∣ a) (N : ℕ → ℕ) (g : ∀ i, i ≤ N i) :
    (Summable fun i => basilShare (oddAdvance^[i] a) (N i)) ↔ ¬Bounded a := by
  have b := basil_iff o u N
  simpa only [Nat.sub_eq_zero_of_le (g _),basil_start,one_mul] using b

theorem basil_trace_iff (o : Odd a) (u : ¬3 ∣ a) :
    (Summable fun i => basilTrace (oddAdvance^[i] a)) ↔ ¬Bounded a := by
  refine ⟨fun h v => ?_,basil_trace_sum o u⟩
  obtain ⟨b,t,g⟩ := basil_bounded o u v
  exact t.not_ge (ge_of_tendsto' h.tendsto_atTop_zero fun i =>
    ge_of_tendsto' (basil_limit (laurel_odd o i) (basil_head o u i)) (g i))

/-- The extra discounted contribution of all competing inverse parents
has a summable envelope, without a prefix factor and without a unit
hypothesis on the initial odd start. -/
theorem basil_absolute (o : Odd a) (v : ¬Bounded a) (N : ℕ → ℕ) :
    Summable fun i => basilExtra (N i) (oddAdvance^[i] a) := by
  refine Summable.of_nonneg_of_le (fun i => basil_extra_nn (laurel_odd o i) _) (fun i =>
    basil_cover (laurel_odd o i) ?_ (N i)) (basil_rises o v)
  exact dahlia_off (escaping_later v (clock_reach odd_advance_clock _ i)) 1

end CollatzConjecture.Ceiling.InverseDigitDepths
