import Collatz.Community.Ledger.ValuationListRatio
import Collatz.Community.Ledger.HarmonicLevels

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
# Harmonic mass of an entire same-date class

Let U(x) be the odd part of 3x+1. For a fixed odd a keep every
positive odd x with U^n(x)=U^n(a) at some common date n. Include
a itself. Count every partner just once with weight 1/x.

* woad_iff. The whole class has summable weights if and only if a
  has an unbounded trajectory. This is a pointwise dichotomy.
* woad_escape_cap and woad_vanish. One constant bounds all such
  finite sums on all escapes. They tend to zero when the start is
  advanced along one escaping path.
* woad_linear. On a bounded path the mass synchronized by date n
  grows at least linearly, with constants allowed to depend on a.
* woad_fixed, woad_test. NoDivergentOrbit is equivalent to finding
  for each a=5 mod 12 just one finite set of synchronous odd partners
  with sum of reciprocals >=1. Any fixed positive threshold works,
  with a finite initial exception allowed.
* violet_test and violet_fixed. All partners may themselves be
  5 mod 12 and larger than a, or above any prescribed cutoff.
* woad_individual. For one sufficiently large absolute threshold,
  such a finite set at a certifies boundedness at a itself.

Use the project's harmonic inverse-level transfer (HarmonicLevels)
and uniform segment bound via ValuationListRatio. For escapes, no
start can synchronize to two distinct phases of the same orbit.
For bounded paths, charge the matching state itself at each date.
The missing lower bound on finite sets is left open. This test
does not by itself address the cycle question.
-/

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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




/-!
## Synchronous classes of the actual odd graph

The starting odd state is a. Keep original odd inputs that agree
with its odd path at the SAME date n. The classes are nested as
n grows, even when there are cycles.
-/

def WoadAt (a n x : ℕ) := oddPath x n = oddAdvance^[n] a

def WoadSync (a x : ℕ) := ∃ n : ℕ, WoadAt a n x

lemma woad_odd (o : Odd x) (a n : ℕ) :
    WoadAt a n x ↔ oddAdvance^[n] x = oddAdvance^[n] a := by
  rw [WoadAt,oddPath,stem_odd o]

lemma woad_step (o : Odd x) (a n : ℕ) :
    WoadAt a (n+1) x ↔ WoadAt (oddAdvance a) n (T x) := by
  rw [WoadAt,ash_path o,Function.iterate_succ_apply]
  rfl

lemma woad_even (a n : ℕ) : AshEven (WoadAt a n) := by
  intro y
  have g : oddStem (2*y) = oddStem y := by
    have e := stem_even (show Even (2*y) from ⟨y,two_mul _⟩)
    rwa [T_even,eq_comm] at e
  simp only [WoadAt,oddPath,g]

lemma woad_light (a n : ℕ) : AshLight (WoadAt a n) := by
  induction n generalizing a with
  | zero =>
    exact ash_sub (ash_light {a} 0) fun x o h => (ash_base o).mpr
      (mem_singleton.mpr ((woad_odd o a 0).mp h))
  | succ n ih =>
    exact ash_sub (ash_pull (woad_even _ n) (ih (oddAdvance a))) fun x o h =>
      (woad_step o a n).mp h

lemma woad_later (l : n ≤ m) (h : WoadAt a n x) : WoadAt a m x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [WoadAt,oddPath] at h ⊢
  rw [Nat.add_comm n,Function.iterate_add_apply,Function.iterate_add_apply,h]

lemma woad_distinct (v : ¬Bounded a) (l : WoadSync (oddAdvance^[i] a) x)
    (r : WoadSync (oddAdvance^[j] a) x) : i = j := by
  obtain ⟨n,h⟩ := l
  obtain ⟨m,g⟩ := r
  have h₁ := woad_later (Nat.le_max_left n m) h
  have h₂ := woad_later (Nat.le_max_right n m) g
  rw [WoadAt,← Function.iterate_add_apply] at h₁ h₂
  exact Nat.add_left_cancel (clock_injective odd_advance_clock v (h₁.symm.trans h₂))

end CollatzConjecture.Ceiling.SameOddDateMass

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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




noncomputable def woadMass (k n a : ℕ) :=
  ∑' x, ashOdd k (WoadAt a n) x

noncomputable def woadFee (k n a : ℕ) :=
  ∑' x, ashFee k (WoadAt a n) x

lemma woad_fee_range (k : ℕ) (Q : ℕ → Prop) (y : ℕ) :
    0 ≤ ashFee k Q y ∧ ashFee k Q y ≤ ashCap y := by
  rw [ashFee]
  exact ⟨mul_nonneg (flag_bounds _).1 (table_nonneg ..),
    (mul_le_of_le_one_left (table_nonneg ..) (flag_bounds _).2).trans (ash_cap ..)⟩

lemma woad_fee_sum (k : ℕ) (Q : ℕ → Prop) : Summable (ashFee k Q) :=
  Summable.of_nonneg_of_le (fun _ => (woad_fee_range ..).1)
    (fun _ => (woad_fee_range ..).2) ash_cap_sum

lemma woad_fee_nn (k n a : ℕ) : 0 ≤ woadFee k n a :=
  tsum_nonneg fun _ => (woad_fee_range ..).1

lemma woad_zero (o : Odd a) (k : ℕ) : woadMass k 0 a = hRow k a := by
  rw [woadMass,tsum_eq_single a]
  · have h : WoadAt a 0 a := (woad_odd o ..).mpr rfl
    rw [ashOdd,flag_yes h,one_mul,rowOdd,ite_eq_left o]
  intro y f
  by_cases b : Odd y
  · have v : ¬WoadAt a 0 y := fun w => f ((woad_odd b ..).mp w)
    rw [ashOdd,flag_no v,zero_mul]
  simp [ashOdd,rowOdd,b]

lemma woad_recur (k n a y : ℕ) :
    ashOdd k (WoadAt a (n+1)) y =
      ashPaid k (WoadAt (oddAdvance a) n ∘ T) y + ashFee k (WoadAt a (n+1)) y := by
  rw [ash_diff,ashOdd,ashOdd,ashFee,ashFee,Function.comp_apply]
  by_cases o : Odd y
  · rw [woad_step o,sub_add_cancel]
  simp [rowOdd,tableCost,o]

theorem woad_transfer (k n a : ℕ) :
    woadMass k (n+1) a = woadMass (k+1) n (oddAdvance a) + woadFee k (n+1) a := by
  have p := woad_even (oddAdvance a) n
  have f := woad_light (oddAdvance a) n
  rw [woadMass,woadMass,woadFee,← ash_push p f,
    ← (ash_payable p f k).tsum_add (woad_fee_sum ..)]
  exact tsum_congr fun y => woad_recur k n a y

theorem woad_expand (o : Odd a) (k n : ℕ) :
    woadMass k n a = hRow (k+n) (oddAdvance^[n] a) +
      ∑ i ∈ range n, woadFee (k+i) (n-i) (oddAdvance^[i] a) := by
  induction n generalizing k a with
  | zero => simp [woad_zero o]
  | succ n ih =>
    rw [woad_transfer,ih (a:=oddAdvance a) (laurel_odd o 1),sum_range_succ']
    have u (i : ℕ) : k+1+i = k+(i+1) := by omega
    simp only [u,Function.iterate_succ_apply,Function.iterate_zero_apply,Nat.add_zero,
      Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    ac_rfl

end CollatzConjecture.Ceiling.SameOddDateMass

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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




/-- The uniform cap is spent only on starts that match the reference
at their own odd date, possibly after its clock has been advanced. -/
noncomputable def woadCharge (a x : ℕ) :=
  flag (∃ i : ℕ, WoadSync (oddAdvance^[i] a) x) * ashCap x

lemma woad_cap_nn (x : ℕ) : 0 ≤ ashCap x :=
  (table_nonneg 0 x).trans (ash_cap ..)

lemma woad_charge_range (a x : ℕ) : 0 ≤ woadCharge a x ∧ woadCharge a x ≤ ashCap x :=
  ⟨mul_nonneg (flag_bounds _).1 (woad_cap_nn x),
    mul_le_of_le_one_left (woad_cap_nn x) (flag_bounds _).2⟩

lemma woad_charge_sum (a : ℕ) : Summable (woadCharge a) :=
  Summable.of_nonneg_of_le (fun _ => (woad_charge_range ..).1)
    (fun _ => (woad_charge_range ..).2) ash_cap_sum

lemma woad_charge (v : ¬Bounded a) (k n x : ℕ) :
    (∑ i ∈ range n, ashFee (k+i) (WoadAt (oddAdvance^[i] a) (n-i)) x) ≤
      woadCharge a x := by
  by_cases u : ∃ i ∈ range n, WoadAt (oddAdvance^[i] a) (n-i) x
  · obtain ⟨i,hi,h⟩ := u
    have d : WoadSync (oddAdvance^[i] a) x := ⟨_,h⟩
    have f : ∃ j : ℕ, WoadSync (oddAdvance^[j] a) x := ⟨i,d⟩
    rw [woadCharge,flag_yes f,one_mul,sum_eq_single_of_mem i hi]
    · exact (woad_fee_range ..).2
    intro j _ b
    have e : ¬WoadAt (oddAdvance^[j] a) (n-j) x := fun w =>
      b (woad_distinct v ⟨_,w⟩ d)
    rw [ashFee,flag_no e,zero_mul]
  rw [sum_eq_zero]
  · exact (woad_charge_range ..).1
  intro i hi
  have e : ¬WoadAt (oddAdvance^[i] a) (n-i) x := fun w => u ⟨i,hi,w⟩
  rw [ashFee,flag_no e,zero_mul]

theorem woad_bound (o : Odd a) (v : ¬Bounded a) (k n : ℕ) :
    woadMass k n a ≤ hRow (k+n) (oddAdvance^[n] a) + ∑' x, woadCharge a x := by
  let f (i : ℕ) := ashFee (k+i) (WoadAt (oddAdvance^[i] a) (n-i))
  have s : ∀ i ∈ range n, Summable (f i) := fun i _ => woad_fee_sum ..
  rw [woad_expand o]
  apply add_le_add_right
  change (∑ i ∈ range n, ∑' x, f i x) ≤ _
  rw [← Summable.tsum_finsetSum s]
  exact (summable_sum s).tsum_le_tsum (woad_charge v k n) (woad_charge_sum a)

end CollatzConjecture.Ceiling.SameOddDateMass

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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




lemma woad_charge_end (v : ¬Bounded a) (x : ℕ) :
    ∀ᶠ i : ℕ in atTop, woadCharge (oddAdvance^[i] a) x = 0 := by
  have vanish (i : ℕ) (u : ∀ j, i ≤ j → ¬WoadSync (oddAdvance^[j] a) x) :
      woadCharge (oddAdvance^[i] a) x = 0 := by
    have d : ¬∃ j : ℕ, WoadSync (oddAdvance^[j] (oddAdvance^[i] a)) x := by
      rintro ⟨j,h⟩
      rw [← Function.iterate_add_apply] at h
      exact u (j+i) (by omega) h
    rw [woadCharge,flag_no d,zero_mul]
  by_cases b : ∃ t : ℕ, WoadSync (oddAdvance^[t] a) x
  · obtain ⟨t,h⟩ := b
    filter_upwards [eventually_gt_atTop t] with i hi
    exact vanish i fun j g w => (hi.trans_le g).ne (woad_distinct v h w)
  exact Eventually.of_forall fun i => vanish i fun j _ w => b ⟨j,w⟩

theorem woad_charge_limit (v : ¬Bounded a) :
    Tendsto (fun i : ℕ => ∑' x, woadCharge (oddAdvance^[i] a) x) atTop (𝓝 0) := by
  have h (x : ℕ) : Tendsto (fun i => woadCharge (oddAdvance^[i] a) x) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((woad_charge_end v x).mono fun _ e => e.symm)
  have u : ∀ᶠ i : ℕ in atTop, ∀ x, ‖woadCharge (oddAdvance^[i] a) x‖ ≤ ashCap x :=
    Eventually.of_forall fun i x => by
      rw [Real.norm_of_nonneg (woad_charge_range ..).1]
      exact (woad_charge_range ..).2
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (g:=fun _ => (0:ℝ)) ash_cap_sum h u

lemma woad_row_small (o : Odd a) (h : indigoRatio a n < ε*a) :
    hRow n (oddAdvance^[n] a) < ε := by
  rw [indigo_exact o,mul_comm ε] at h
  have p : 0 < (a:ℝ) := by exact_mod_cast o.pos
  have u := lt_of_mul_lt_mul_left h p.le
  exact lt_of_le_of_lt (le_div_self (h_row_nn ..)
    (odd_discount_range a n).1 (odd_discount_range a n).2) u

/-- Uniform in the length. Along a hypothetical escape, the entire
mass of starts matching at any one odd date becomes small. -/
theorem woad_uniform (o : Odd a) (v : ¬Bounded a) (e : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, woadMass 0 n (oddAdvance^[i] a) < ε := by
  have d := half_pos e
  filter_upwards [indigo_uniform o v d,(woad_charge_limit v).eventually
    (gt_mem_nhds d)] with i h b n
  have l := laurel_odd o i
  have u := escaping_later v (clock_reach odd_advance_clock _ i)
  have f := woad_bound l u 0 n
  rw [Nat.zero_add] at f
  exact f.trans_lt ((add_lt_add (woad_row_small l (h n)) b).trans_eq (add_halves ε))

end CollatzConjecture.Ceiling.SameOddDateMass

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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




noncomputable def woadWeight (a : ℕ) := ashOdd 0 (WoadSync a)

noncomputable def woadTotal (a : ℕ) := ∑' x, woadWeight a x

lemma woad_grows (a n : ℕ) :
    woadMass 0 n a ≤ woadMass 0 (n+1) a := by
  have g : Summable (ashOdd 0 (WoadAt a n)) := woad_light ..
  refine g.tsum_le_tsum (fun y => ?_) (woad_light ..)
  by_cases b : WoadAt a n y
  · rw [ashOdd,ashOdd,flag_yes b,flag_yes (woad_later (Nat.le_succ n) b)]
  rw [ashOdd,flag_no b,zero_mul]
  exact (ash_odd_range ..).1

lemma woad_complete (a x : ℕ) :
    ∀ᶠ n : ℕ in atTop, ashOdd 0 (WoadAt a n) x = woadWeight a x := by
  by_cases h : WoadSync a x
  · obtain ⟨t,f⟩ := h
    filter_upwards [eventually_ge_atTop t] with n b
    rw [woadWeight,ashOdd,ashOdd,flag_yes (woad_later b f),
      flag_yes (show WoadSync a x from ⟨_,f⟩)]
  refine Eventually.of_forall fun n => ?_
  have e : ¬WoadAt a n x := fun v => h ⟨n,v⟩
  rw [woadWeight,ashOdd,ashOdd,flag_no e,flag_no h]

lemma woad_slice (a : ℕ) (S : Finset ℕ) :
    ∃ n, (∑ x ∈ S, woadWeight a x) ≤ woadMass 0 n a := by
  obtain ⟨n,h⟩ := ((eventually_all_finset S).mpr fun x _ => woad_complete a x).exists
  have b : Summable (ashOdd 0 (WoadAt a n)) := woad_light ..
  rw [← sum_congr rfl h]
  exact ⟨n,b.sum_le_tsum S fun x _ => (ash_odd_range ..).1⟩

lemma woad_upper (h : ∀ n : ℕ, woadMass 0 n a ≤ C) :
    Summable (woadWeight a) ∧ woadTotal a ≤ C := by
  have f (S : Finset ℕ) : ∑ x ∈ S, woadWeight a x ≤ C := by
    obtain ⟨n,b⟩ := woad_slice a S
    exact b.trans (h n)
  have g : Summable (woadWeight a) := summable_of_sum_le
    (fun _ => (ash_odd_range ..).1) f
  exact ⟨g,g.tsum_le_of_sum_le f⟩

lemma woad_below (h : Summable (woadWeight a)) (n : ℕ) :
    woadMass 0 n a ≤ woadTotal a := by
  have g : Summable (ashOdd 0 (WoadAt a n)) := woad_light ..
  refine g.tsum_le_tsum (fun y => ?_) h
  by_cases b : WoadAt a n y
  · rw [woadWeight,ashOdd,ashOdd,flag_yes b,flag_yes (show WoadSync a y from ⟨_,b⟩)]
  rw [ashOdd,flag_no b,zero_mul]
  exact (ash_odd_range ..).1

end CollatzConjecture.Ceiling.SameOddDateMass

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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




/-- Every escaping odd start satisfies one common finite ceiling
for the harmonic sum of all its synchronous odd partners. -/
theorem woad_escape_cap (p : TraceFloor C) (o : Odd a) (v : ¬Bounded a) :
    Summable (woadWeight a) ∧ woadTotal a ≤ (2/C)*scale + ∑' x, ashCap x := by
  apply woad_upper
  intro n
  refine (woad_grows a n).trans ((woad_bound o v 0 (n+1)).trans ?_)
  rw [Nat.zero_add]
  refine add_le_add ?_ ((woad_charge_sum a).tsum_le_tsum
    (fun _ => (woad_charge_range ..).2) ash_cap_sum)
  exact (laurel_top p _ _).trans (mul_le_mul_of_nonneg_left
    (juniper_low (escaping_later v (clock_reach odd_advance_clock a _)))
    (div_nonneg (by norm_num : (0:ℝ) ≤ 2) p.1.le))

lemma woad_escape (o : Odd a) (v : ¬Bounded a) : Summable (woadWeight a) := by
  obtain ⟨c,p⟩ := floor_exists
  exact (woad_escape_cap p o v).1

theorem woad_limit (o : Odd a) (v : ¬Bounded a) :
    Tendsto (woadMass 0 · a) atTop (𝓝 (woadTotal a)) := by
  have g := woad_escape o v
  refine tendsto_tsum_of_dominated_convergence g
    (fun x => tendsto_const_nhds.congr' ((woad_complete a x).mono fun _ e => e.symm))
    (Eventually.of_forall fun n x => ?_)
  rw [Real.norm_of_nonneg (ash_odd_range ..).1]
  by_cases b : WoadAt a n x
  · rw [woadWeight,ashOdd,ashOdd,flag_yes b,flag_yes (show WoadSync a x from ⟨_,b⟩)]
  rw [ashOdd,flag_no b,zero_mul]
  exact (ash_odd_range ..).1

theorem woad_vanish (o : Odd a) (v : ¬Bounded a) :
    Tendsto (fun i : ℕ => woadTotal (oddAdvance^[i] a)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [woad_uniform o v (half_pos e)] with i h
  have g := woad_upper fun n => (h n).le
  have z : 0 ≤ woadTotal (oddAdvance^[i] a) := tsum_nonneg fun _ => (ash_odd_range ..).1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg z]
  exact g.2.trans_lt (half_lt_self e)

end CollatzConjecture.Ceiling.SameOddDateMass

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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




lemma woad_pay_self (o : Odd a) (k n : ℕ) :
    tableCost k a ≤ woadFee k n a := by
  have g : WoadAt a n a := (woad_odd o ..).mpr rfl
  have h := (woad_fee_sum k (WoadAt a n)).le_tsum a
    (fun _ _ => (woad_fee_range ..).1)
  rwa [ashFee,flag_yes g,one_mul] at h

theorem woad_lower (o : Odd a) (n : ℕ) :
    (∑ i ∈ range n, tableCost i (oddAdvance^[i] a)) ≤ woadMass 0 n a := by
  rw [woad_expand o]
  refine le_add_of_nonneg_of_le (h_row_nn ..) (sum_le_sum fun i _ => ?_)
  rw [Nat.zero_add]
  exact woad_pay_self (laurel_odd o i) i _

lemma woad_fee_floor (o : Odd a) (v : Bounded a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop, c ≤ tableCost i (oddAdvance^[i] a) := by
  obtain ⟨B,bound⟩ := v
  obtain ⟨c,p⟩ := floor_exists
  have b : 0 < B := o.pos.trans_le (bound 0)
  have f : ∀ᶠ i : ℕ in atTop, ∀ y ∈ Icc 1 B, ¬3 ∣ y → c/2 < h i y := by
    refine (eventually_all_finset _).mpr fun y hy => ?_
    by_cases q : 3 ∣ y
    · exact Eventually.of_forall fun _ w => (w q).elim
    have e := (half_lt_self p.1).trans_le (p.2 y q)
    exact ((positive_integer_trace y (mem_Icc.mp hy).1).eventually
      (lt_mem_nhds e)).mono fun _ d _ => d
  have t := p.1
  refine ⟨(c/2)/((B:ℝ)*(3*B+1)),by positivity,?_⟩
  filter_upwards [f,eventually_gt_atTop 0] with i hi pi
  let z := oddAdvance^[i] a
  have u : Odd z := laurel_odd o i
  have g : ¬3 ∣ z := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pi.ne'
    unfold z
    rw [Function.iterate_succ_apply']
    exact indigo_unit (laurel_odd o j)
  obtain ⟨j,r⟩ := clock_reach odd_advance_clock a i
  have m : z ≤ B := by rw [show z = collatzStep^[j] a from r.symm]; exact bound j
  have l : (z:ℝ) ≤ B := by exact_mod_cast m
  have zpos := u.pos
  have w := hi z (mem_Icc.mpr ⟨zpos,m⟩) g
  change _ ≤ tableCost i z
  rw [tableCost,ite_eq_left u]
  exact div_le_div₀ (h_nonneg ..) w.le (by positivity)
    (mul_le_mul l (by linarith) (by positivity) (by positivity))

end CollatzConjecture.Ceiling.SameOddDateMass

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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




/-- The diagonal charge alone gives linear growth on a bounded path. -/
theorem woad_linear (o : Odd a) (v : Bounded a) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m : ℕ, m*c ≤ woadMass 0 (N+m) a := by
  obtain ⟨c,p,e⟩ := woad_fee_floor o v
  obtain ⟨N,g⟩ := eventually_atTop.mp e
  refine ⟨c,p,N,fun m => le_trans ?_ (woad_lower o (N+m))⟩
  rw [sum_range_add]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => table_nonneg ..) ?_
  have h : (m:ℝ)*c = ∑ _ ∈ range m, c := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [h]
  exact sum_le_sum fun i _ => g (N+i) (by omega)

theorem woad_infinite (o : Odd a) (v : Bounded a) :
    Tendsto (woadMass 0 · a) atTop atTop := by
  obtain ⟨c,p,N,g⟩ := woad_linear o v
  have t : Tendsto (fun m : ℕ => (m:ℝ)*c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const p
  apply (tendsto_add_atTop_iff_nat N).mp
  exact tendsto_atTop_mono (fun m => by simpa [Nat.add_comm N] using g m) t

/-- A positive odd start has a summable class precisely if its path escapes.
The infinite sum is only used as a real value under summability. -/
theorem woad_iff (o : Odd a) : Summable (woadWeight a) ↔ ¬Bounded a := by
  refine ⟨fun h v => ?_,woad_escape o⟩
  obtain ⟨n,g⟩ := ((woad_infinite o v).eventually (eventually_gt_atTop (woadTotal a))).exists
  exact g.not_ge (woad_below h n)

end CollatzConjecture.Ceiling.SameOddDateMass

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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




/-- A finite certificate in the odd graph alone, with one common date. -/
def WoadWitness (a : ℕ) (c : ℝ) :=
  ∃ (n : ℕ) (S : Finset ℕ),
    (∀ x ∈ S, Odd x ∧ oddAdvance^[n] x = oddAdvance^[n] a) ∧
    c ≤ ∑ x ∈ S, 1/(x:ℝ)

lemma woad_write (o : Odd x) (h : oddAdvance^[n] x = oddAdvance^[n] a) :
    ashOdd 0 (WoadAt a n) x = 1/(x:ℝ) := by
  rw [ashOdd,flag_yes ((woad_odd o ..).mpr h),one_mul,rowOdd,ite_eq_left o,
    hRow,trit_zeroth]

lemma woad_produce (h : C < woadMass 0 n a) : WoadWitness a C := by
  have g : Summable (ashOdd 0 (WoadAt a n)) := woad_light ..
  obtain ⟨S,u⟩ := (g.hasSum.eventually (lt_mem_nhds h)).exists
  let P (x : ℕ) := Odd x ∧ oddAdvance^[n] x = oddAdvance^[n] a
  refine ⟨n,S.filter P,fun x hx => (mem_filter.mp hx).2,u.le.trans ?_⟩
  rw [sum_filter]
  refine sum_le_sum fun x _ => ?_
  split
  next b => exact (woad_write b.1 b.2).le
  next b =>
    by_cases o : Odd x
    · have r : ¬WoadAt a n x := fun v => b ⟨o,(woad_odd o ..).mp v⟩
      rw [ashOdd,flag_no r,zero_mul]
    simp [ashOdd,rowOdd,o]

lemma woad_consume (h : WoadWitness a C) : ∃ n : ℕ, C ≤ woadMass 0 n a := by
  obtain ⟨n,S,b,c⟩ := h
  have g : Summable (ashOdd 0 (WoadAt a n)) := woad_light ..
  refine ⟨n,c.trans (le_trans ?_ (g.sum_le_tsum S fun _ _ => (ash_odd_range ..).1))⟩
  exact sum_le_sum fun x hx => (woad_write (b x hx).1 (b x hx).2).symm.le

theorem woad_success (o : Odd a) (v : Bounded a) (c : ℝ) : WoadWitness a c := by
  obtain ⟨n,h⟩ := ((woad_infinite o v).eventually (eventually_gt_atTop c)).exists
  exact woad_produce h

end CollatzConjecture.Ceiling.SameOddDateMass

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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




/-- Any escape would provide arbitrarily large starting points in
one fixed residue class that defeat every finite group at once. -/
theorem woad_failure (v : ¬Bounded a) (e : 0 < ε) (B : ℕ) :
    ∃ z : ℕ, B < z ∧ z%12=5 ∧ ¬Bounded z ∧ ¬WoadWitness z ε := by
  obtain ⟨t,h,_⟩ := stem_path a
  have u : ¬Bounded (oddStem a) := h ▸ escaping_later v (clock_reach shortcut_clock a t)
  have o := visits_odd_stem (escaping_pos v)
  have g : ∀ᶠ i : ℕ in atTop, B < oddAdvance^[i] (oddStem a) :=
    (odd_high v).eventually (eventually_gt_atTop B)
  obtain ⟨N,f⟩ := eventually_atTop.mp (g.and (woad_uniform o u e))
  obtain ⟨i,l,b⟩ := indigo_late_peak o u N
  refine ⟨_,(f i l).1,b,escaping_later u (clock_reach odd_advance_clock _ i),fun w => ?_⟩
  obtain ⟨n,d⟩ := woad_consume w
  exact ((f i l).2 n).not_ge d

def WoadTest :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ a : ℕ, N < a → a%12 = 5 → WoadWitness a c

theorem woad_test : WoadTest ↔ NoDivergentOrbit := by
  constructor
  · rintro ⟨c,p,N,g⟩ x _
    by_contra v
    obtain ⟨a,u,b,_,w⟩ := woad_failure v p N
    exact w (g a u b)
  exact fun h => ⟨1,by norm_num,0,fun a u b => woad_success
    (Nat.odd_iff.mpr (by omega)) (h a u) _⟩

theorem woad_fixed (e : 0 < ε) :
    (∀ a : ℕ, a%12=5 → WoadWitness a ε) ↔ NoDivergentOrbit := by
  refine ⟨fun h => woad_test.mp ⟨ε,e,0,fun a _ => h a⟩,fun h a b => ?_⟩
  have o : Odd a := Nat.odd_iff.mpr (by omega)
  exact woad_success o (h a o.pos) _

/-- With one absolute threshold, the equivalence even holds
separately at each odd starting point, with no exception. -/
theorem woad_individual :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℕ, Odd a → (WoadWitness a c ↔ Bounded a) := by
  obtain ⟨C,p⟩ := floor_exists
  let L := (2/C)*scale + ∑' x, ashCap x
  have l : 0 ≤ L := add_nonneg
    (mul_nonneg (div_nonneg (by norm_num) p.1.le) scale_pos.le) (tsum_nonneg woad_cap_nn)
  refine ⟨L+1,by positivity,fun a o => ⟨fun h => ?_,fun v => woad_success o v _⟩⟩
  by_contra v
  obtain ⟨s,u⟩ := woad_escape_cap p o v
  obtain ⟨n,g⟩ := woad_consume h
  exact (lt_add_one L).not_ge ((g.trans (woad_below s n)).trans u)

end CollatzConjecture.Ceiling.SameOddDateMass

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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

/-- Three alternatives for increasing an odd start, preserving its
first odd successor and forcing a peak at 5 modulo 12. -/
def violetRaise (r x : ℕ) :=
  if r = 1 then 4*x+1 else if r = 0 then 16*x+5 else 64*x+21

lemma violet_inj (r : ℕ) : Function.Injective (violetRaise r) := by
  intro x y g
  unfold violetRaise at g
  split_ifs at g <;> omega

lemma violet_odd (r x : ℕ) : Odd (violetRaise r x) := by
  rw [Nat.odd_iff,violetRaise]
  split_ifs <;> omega

lemma violet_peak (h : x%3 = r) : x < violetRaise r x ∧ violetRaise r x % 12 = 5 := by
  rw [violetRaise]
  split_ifs <;> omega

lemma violet_quad (o : Odd x) : oddAdvance (4*x+1) = oddAdvance x := by
  have g (y : ℕ) : oddStem (2*y) = oddStem y := by
    have e := stem_even (show Even (2*y) from ⟨y,two_mul _⟩)
    rwa [T_even,eq_comm] at e
  have a := T_odd o
  have b := T_odd (show Odd (4*x+1) by rw [Nat.odd_iff];omega)
  rw [oddAdvance,oddAdvance,show T (4*x+1)=2*(2*T x) by omega,g,g]

lemma violet_keep (o : Odd x) (r : ℕ) :
    oddAdvance (violetRaise r x) = oddAdvance x := by
  have f : oddAdvance (16*x+5) = oddAdvance x := by
    rw [show 16*x+5=4*(4*x+1)+1 by omega,
      violet_quad (show Odd (4*x+1) by rw [Nat.odd_iff];omega),violet_quad o]
  unfold violetRaise
  split
  · exact violet_quad o
  split
  · exact f
  rw [show 64*x+21=4*(16*x+5)+1 by omega,
    violet_quad (show Odd (16*x+5) by rw [Nat.odd_iff];omega),f]

lemma violet_pay (o : Odd x) (r : ℕ) :
    1/(x:ℝ) ≤ 85 * (1/(violetRaise r x:ℝ)) := by
  have p := o.pos
  have g : (violetRaise r x:ℝ) ≤ 85*x := by
    exact_mod_cast (show violetRaise r x ≤ 85*x from by
      unfold violetRaise
      split_ifs <;> omega)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
    (by exact_mod_cast (violet_odd r x).pos),one_mul]
  exact g

end CollatzConjecture.Ceiling.SameOddDateMass

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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

lemma violet_above (S : Finset ℕ) (B : ℕ) :
    (∑ x ∈ S, 1/(x:ℝ)) ≤
      (∑ x ∈ S with B < x, 1/(x:ℝ)) + ∑ x ∈ range (B+1), 1/(x:ℝ) := by
  rw [← sum_filter_add_sum_filter_not S (fun x => B < x)]
  refine add_le_add_right (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) _
  intro x hx
  have g := (mem_filter.mp hx).2
  exact mem_range.mpr (by omega)

lemma violet_three (b : 3*C ≤ ∑ x ∈ S, 1/(x:ℝ)) :
    ∃ r : ℕ, C ≤ ∑ x ∈ S with x%3=r, 1/(x:ℝ) := by
  let f (r : ℕ) := ∑ x ∈ S with x%3=r, 1/(x:ℝ)
  have g : f 0 + f 1 + f 2 = ∑ x ∈ S, 1/(x:ℝ) := by
    unfold f
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> first | omega | simp
  by_contra! h
  linarith only [b,g,show f 0 < C from h 0,show f 1 < C from h 1,show f 2 < C from h 2]

def VioletWitness (a B : ℕ) (c : ℝ) :=
  ∃ (n : ℕ) (S : Finset ℕ),
    (∀ x ∈ S, B < x ∧ x%12=5 ∧ oddAdvance^[n] x = oddAdvance^[n] a) ∧
    c ≤ ∑ x ∈ S, 1/(x:ℝ)

theorem violet_restrict {B : ℕ} (b : WoadWitness a (255*C + ∑ x ∈ range (B+1), 1/(x:ℝ))) :
    VioletWitness a B C := by
  obtain ⟨n,S,g,h⟩ := b
  have v := violet_above S B
  obtain ⟨r,f⟩ := violet_three (S:=S.filter fun x => B < x) (C:=85*C) (by linarith only [h,v])
  let A := (S.filter fun x => B < x).filter fun x => x%3=r
  have q (x : ℕ) (hx : x ∈ A) : (x ∈ S ∧ B < x) ∧ x%3=r := by
    simpa only [A,mem_filter] using hx
  refine ⟨n+1,A.image (violetRaise r),?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨⟨xs,u⟩,xr⟩ := q x hx
    obtain ⟨o,t⟩ := g x xs
    obtain ⟨l,p⟩ := violet_peak xr
    refine ⟨u.trans l,p,?_⟩
    rw [Function.iterate_succ_apply,violet_keep o,
      ← Function.iterate_succ_apply,Function.iterate_succ_apply',t,Function.iterate_succ_apply']
  rw [sum_image (violet_inj r).injOn]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<85 by norm_num)
  rw [mul_sum]
  exact f.trans (sum_le_sum fun x hx => violet_pay (g x (q x hx).1.1).1 r)

end CollatzConjecture.Ceiling.SameOddDateMass

namespace CollatzConjecture.Ceiling.SameOddDateMass
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels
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

lemma violet_forget {B : ℕ} (h : VioletWitness a B C) : WoadWitness a C := by
  obtain ⟨n,S,g,b⟩ := h
  refine ⟨n,S,fun x hx => ?_,b⟩
  obtain ⟨_,u,f⟩ := g x hx
  exact ⟨Nat.odd_iff.mpr (by omega),f⟩

theorem violet_bounded (o : Odd a) (v : Bounded a) (B : ℕ) (c : ℝ) :
    VioletWitness a B c := violet_restrict (woad_success o v _)

/-- We may take every witness in the same peak residue as the start
and above an arbitrary cutoff depending on the start. -/
theorem violet_fixed (e : 0 < ε) (cut : ℕ → ℕ) :
    (∀ a : ℕ, a%12=5 → VioletWitness a (cut a) ε) ↔ NoDivergentOrbit := by
  refine ⟨fun h => (woad_fixed e).mp (fun a ha => violet_forget (h a ha)),
    fun h a ha => ?_⟩
  have o : Odd a := Nat.odd_iff.mpr (by omega)
  exact violet_bounded o (h a o.pos) _ _

/-- A graph-only test at one fixed numerical threshold. -/
theorem violet_test :
    (∀ a : ℕ, a%12=5 → ∃ (n : ℕ) (S : Finset ℕ),
      (∀ x ∈ S, a < x ∧ x%12=5 ∧ oddAdvance^[n] x = oddAdvance^[n] a) ∧
      1 ≤ ∑ x ∈ S, 1/(x:ℝ)) ↔ NoDivergentOrbit :=
  violet_fixed (ε:=1) (by norm_num) id

end CollatzConjecture.Ceiling.SameOddDateMass
