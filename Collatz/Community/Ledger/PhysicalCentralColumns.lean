import Collatz.Community.Ledger.AveragedEndpointTransfer
import Collatz.Community.Ledger.StoppingDateMargin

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
# Ordinary parity at the central date

For N=2^k set r=ceil(log N/scale) and take t=t(k) tending to
infinity with t/sqrt k tending to zero. Read the actual odd (+1)
and even (-1) input signs of all positive starts through N at
shortcut dates r,...,r+t-1. Let S be the signed sum divided by Nt.

* lotus_power_band. With d the density visiting 1,
  9*(1-d)/70-o(1) <= S <= (1-d)/2+o(1).
* lotus_power_test. S <= o(1) along an unbounded sequence is
  equivalent to all of Collatz.
* lotus_standard. The integer fourth root of k is one choice of t.
* lotus_power_sign. A cofinal upper bound delta+o(1) suffices for
  targetExcess K <= 0 if 2*branches K*((70/9)*delta)^2 <= 1.
* lotus_physical. S is twice the difference of the two physical
  odd count means divided by t, minus 1 when t is positive.
* lotus_band, lotus_test and lotus_sign allow arbitrary start sizes.

Use the central parity result of CentralParityBit, a change of
logarithmic cutoff by less than log 3, and AveragedEndpointTransfer.
The central upper bound is open.
-/

namespace CollatzConjecture.Ceiling.PhysicalCentralColumns
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicParity CentralParityBit EndpointVariation AveragedEndpointTransfer
open UnrestrictedDateAgreement (bight_width)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (certified_by_density)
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

/-- First shortcut date on or past the drift line of the sample. -/
noncomputable def lotusDate (N : ℕ) := ⌈Real.log N / scale⌉₊

lemma lotus_rate : scale ≤ 1 ∧ scale ≤ shoreWidth := by
  obtain ⟨_,a,b,_,c,_,_,d⟩ := shore_const
  constructor <;> linarith only [a,b,c,d]

lemma lotus_clock (p : 0 < N) : Real.log N ≤ scale*lotusDate N ∧
    scale*lotusDate N ≤ Real.log N + shoreWidth := by
  have v := Real.log_nonneg (by exact_mod_cast p : (1:ℝ) ≤ N)
  have f := (Nat.le_ceil (Real.log N/scale))
  have g := Nat.ceil_lt_add_one (div_nonneg v scale_pos.le)
  rw [div_le_iff₀ scale_pos] at f
  have t := mul_le_mul_of_nonneg_right g.le scale_pos.le
  rw [add_mul,div_mul_cancel₀ _ scale_pos.ne',one_mul] at t
  rw [lotusDate]
  constructor <;> linarith only [t,f,lotus_rate.2]

lemma lotus_exceeds (p : 0 < N) : Real.log N ≤ lotusDate N :=
  (lotus_clock p).1.trans (mul_le_of_le_one_left (by positivity) lotus_rate.1)

theorem lotus_late : Tendsto lotusDate atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,h.eventually (eventually_ge_atTop (A:ℝ))] with N p l
  exact Nat.cast_le.mp (l.trans (lotus_exceeds p))

end CollatzConjecture.Ceiling.PhysicalCentralColumns

namespace CollatzConjecture.Ceiling.PhysicalCentralColumns
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicParity CentralParityBit EndpointVariation AveragedEndpointTransfer
open UnrestrictedDateAgreement (bight_width)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (certified_by_density)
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

lemma lotus_bit (x : ℕ) : |pondSign x| ≤ 1 := pond_bit_bound 0 x

lemma lotus_shift (e : 0 < ε) : ∀ᶠ N in atTop,
    |strandSign (lotusDate N)-shoalMass pondSign (lotusDate N) (Real.log N)| ≤ ε := by
  obtain ⟨A,h⟩ := bight_width lotus_bit e
  have t := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,lotus_late.eventually (eventually_ge_atTop A),
    t.eventually (eventually_ge_atTop (A:ℝ))] with N p l v
  obtain ⟨d,a⟩ := lotus_clock p
  let L := scale*lotusDate N - Real.log N
  have g : 0 ≤ L := sub_nonneg.mpr d
  have b := h _ l (Real.log N) v L g (by unfold L;linarith only [a])
  rw [← shoal_exchange pondSign _ _ g,show Real.log N+L=scale*lotusDate N by unfold L;ring] at b
  exact b

lemma lotus_center (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ N in atTop,
      9/70*(1-ρ)-ε ≤ shoalMass pondSign (lotusDate N) (Real.log N)/shoreWidth ∧
      shoalMass pondSign (lotusDate N) (Real.log N)/shoreWidth ≤ (1-ρ)/2+ε := by
  have u := jasmine_width
  have g : 0 < ε*shoreWidth/2 := by positivity
  filter_upwards [lotus_late.eventually (strand_band a g),lotus_shift g] with N f v
  rw [abs_le] at v
  rw [le_div_iff₀ u,div_le_iff₀ u]
  constructor <;> linarith only [f,v]

end CollatzConjecture.Ceiling.PhysicalCentralColumns

namespace CollatzConjecture.Ceiling.PhysicalCentralColumns
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicParity CentralParityBit EndpointVariation AveragedEndpointTransfer
open UnrestrictedDateAgreement (bight_width)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (certified_by_density)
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

/-- The arithmetic mean of the input signs in t consecutive columns
of the shortcut table. The first column read has index lotusDate N. -/
noncomputable def lotusScore (N t : ℕ) :=
  (∑ x ∈ Ico 1 (N+1), jasmineRead pondSign (lotusDate N) t x)/N

lemma lotus_edge (p : 0 < N) (t : ℕ) :
    |lotusScore N t - jasminePlain pondSign (lotusDate N) t (Real.log N)| ≤ 1/(N:ℝ) := by
  have v : (0:ℝ) < N := by exact_mod_cast p
  rw [lotusScore,jasminePlain,strandCut,Real.exp_log v,Nat.ceil_natCast,
    sum_Ico_succ_top p,← sub_div,add_sub_cancel_left,abs_div,abs_of_pos v]
  exact div_le_div_of_nonneg_right (jasmine_read lotus_bit _ _ _) v.le

lemma lotus_bit_sum (s x : ℕ) : (∑ j ∈ range s, pondBit j x) =
    2*(shortcutOddCount s x:ℝ)-s := by
  induction s with
  | zero => simp [shortcutOddCount]
  | succ s ih =>
    rw [sum_range_succ,ih,shortcutOddCount_succ_last,Nat.cast_succ,Nat.cast_add,
      pondBit,pondSign]
    rcases Nat.even_or_odd (T^[s] x) with a|a
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr a)]
      have g : shortcutStep^[s] x % 2 = 0 := Nat.even_iff.mp a
      rw [g,Nat.cast_zero];ring
    rw [ite_eq_left a]
    have g : shortcutStep^[s] x % 2 = 1 := Nat.odd_iff.mp a
    rw [g,Nat.cast_one];ring

lemma lotus_row (r t x : ℕ) :
    jasmineRead pondSign r t x =
      (2*((shortcutOddCount (r+t) x:ℝ)-shortcutOddCount r x)-t)/t := by
  have v := lotus_bit_sum (r+t) x
  rw [sum_range_add,lotus_bit_sum,Nat.cast_add] at v
  rw [jasmineRead]
  apply congrArg (fun z : ℝ => z/(t:ℝ))
  change (∑ j ∈ range t, pondBit (r+j) x) = _
  linarith only [v]

end CollatzConjecture.Ceiling.PhysicalCentralColumns

namespace CollatzConjecture.Ceiling.PhysicalCentralColumns
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicParity CentralParityBit EndpointVariation AveragedEndpointTransfer
open UnrestrictedDateAgreement (bight_width)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (certified_by_density)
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

lemma lotus_sum (s N : ℕ) :
    (∑ x ∈ Ico 1 (N+1), (shortcutOddCount s x:ℝ))/N = physicalOddCountMean s N := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp_rw [Nat.add_comm 1]
  rfl

lemma lotus_physical (p : 0 < N) (t : ℕ) :
    lotusScore N t =
      (2*(physicalOddCountMean (lotusDate N+t) N - physicalOddCountMean (lotusDate N) N) -
        t)/t := by
  have b : (N:ℝ) ≠ 0 := by positivity
  rw [lotusScore]
  simp_rw [lotus_row]
  rw [← sum_div,sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,Nat.card_Ico,
    Nat.add_sub_cancel,nsmul_eq_mul,div_right_comm]
  apply congrArg (fun z : ℝ => z/(t:ℝ))
  rw [sub_div,mul_div_assoc,sub_div,lotus_sum,lotus_sum,mul_div_cancel_left₀ _ b]

variable {start depth width : ℕ → ℕ}

lemma lotus_fit (u : Tendsto start atTop atTop)
    (w : ∀ᶠ i in atTop, 7*depth i ≤ Real.log (start i)) :
    ∀ᶠ i in atTop, 2*depth i ≤ lotusDate (start i) ∧ 7*depth i ≤ Real.log (start i) := by
  filter_upwards [u.eventually (eventually_gt_atTop 0),w] with i p h
  refine ⟨?_,h⟩
  have a : (2:ℝ)*depth i ≤ lotusDate (start i) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤7)
      (Nat.cast_nonneg _)).trans (h.trans (lotus_exceeds p))
  exact_mod_cast a

end CollatzConjecture.Ceiling.PhysicalCentralColumns

namespace CollatzConjecture.Ceiling.PhysicalCentralColumns
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicParity CentralParityBit EndpointVariation AveragedEndpointTransfer
open UnrestrictedDateAgreement (bight_width)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (certified_by_density)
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

variable {start depth width : ℕ → ℕ}

/-- Only the average of ordinary parity columns at the drift line.
Their number may tend to infinity arbitrarily slowly. -/
theorem lotus_band (a : Tendsto basinOneFraction atTop (𝓝 ρ))
    (u : Tendsto start atTop atTop) (v : Tendsto width atTop atTop)
    (l : Tendsto depth atTop atTop)
    (w : ∀ᶠ i in atTop, 7*depth i ≤ Real.log (start i))
    (h : Tendsto (fun i => (width i:ℝ)/Real.sqrt (depth i)) atTop (𝓝 0)) (e : 0 < ε) :
    ∀ᶠ i in atTop,
      9/70*(1-ρ)-ε ≤ lotusScore (start i) (width i) ∧
      lotusScore (start i) (width i) ≤ (1-ρ)/2+ε := by
  have b : Tendsto (fun i => Real.log (start i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp u)
  have f : Tendsto (fun i => 1/(start i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp u)
  have p := show 0 < ε/3 by positivity
  filter_upwards [u.eventually (eventually_gt_atTop 0),
    jasmine_single (lotus_late.comp u) v b l (lotus_fit u w) h p,
    u.eventually (lotus_center a p), f.eventually (gt_mem_nhds p)] with i q g j y
  have m := abs_lt.mp (g _ lotus_bit)
  have z := abs_le.mp (lotus_edge q (width i))
  change 1/(start i:ℝ) < ε/3 at y
  simp only [Function.comp_apply] at m
  constructor <;> linarith only [m,z,j,y]

end CollatzConjecture.Ceiling.PhysicalCentralColumns

namespace CollatzConjecture.Ceiling.PhysicalCentralColumns
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicParity CentralParityBit EndpointVariation AveragedEndpointTransfer
open UnrestrictedDateAgreement (bight_width)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (certified_by_density)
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

variable {start depth width : ℕ → ℕ}

def LotusUpper (start width : ℕ → ℕ) (δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ i ≥ A, lotusScore (start i) (width i) ≤ δ+ε

theorem lotus_force (a : Tendsto basinOneFraction atTop (𝓝 ρ))
    (u : Tendsto start atTop atTop) (v : Tendsto width atTop atTop)
    (l : Tendsto depth atTop atTop)
    (w : ∀ᶠ i in atTop, 7*depth i ≤ Real.log (start i))
    (h : Tendsto (fun i => (width i:ℝ)/Real.sqrt (depth i)) atTop (𝓝 0))
    (p : LotusUpper start width δ) : 1-ρ ≤ (70/9)*δ := by
  by_contra! r
  let c := (9/70*(1-ρ)-δ)/3
  have b : 0 < c := by unfold c; linarith only [r]
  obtain ⟨A,g⟩ := eventually_atTop.1 (lotus_band a u v l w h b)
  obtain ⟨i,d,z⟩ := p _ b A
  have j := (g i d).1
  unfold c at j z
  linarith only [j,z,r]

theorem lotus_reverse (q : ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1)
    (u : Tendsto start atTop atTop) (v : Tendsto width atTop atTop)
    (l : Tendsto depth atTop atTop)
    (w : ∀ᶠ i in atTop, 7*depth i ≤ Real.log (start i))
    (h : Tendsto (fun i => (width i:ℝ)/Real.sqrt (depth i)) atTop (𝓝 0)) :
    Tendsto (fun i => lotusScore (start i) (width i)) atTop (𝓝 0) := by
  obtain ⟨ρ,p,_⟩ := harmonic_law ash_one
  rw [ash_home] at p
  have z := (pond_laws p).2.mpr q
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [lotus_band p u v l w h (half_pos e)] with i b
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith only [b,z,e]

theorem lotus_test (u : Tendsto start atTop atTop) (v : Tendsto width atTop atTop)
    (l : Tendsto depth atTop atTop)
    (w : ∀ᶠ i in atTop, 7*depth i ≤ Real.log (start i))
    (h : Tendsto (fun i => (width i:ℝ)/Real.sqrt (depth i)) atTop (𝓝 0)) :
    LotusUpper start width 0 ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  constructor
  · intro p
    obtain ⟨ρ,a,_⟩ := harmonic_law ash_one
    rw [ash_home] at a
    apply (pond_laws a).2.mp
    linarith only [lotus_force a u v l w h p,(pond_laws a).1]
  intro q ε e A
  rw [zero_add]
  exact ((eventually_ge_atTop A).and
    ((lotus_reverse q u v l w h).eventually (ge_mem_nhds e))).exists

end CollatzConjecture.Ceiling.PhysicalCentralColumns

namespace CollatzConjecture.Ceiling.PhysicalCentralColumns
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicParity CentralParityBit EndpointVariation AveragedEndpointTransfer
open UnrestrictedDateAgreement (bight_width)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (certified_by_density)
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

variable {start depth width : ℕ → ℕ}

theorem lotus_sign (p : DensityList f) (k : 16 ≤ K)
    (u : Tendsto start atTop atTop) (v : Tendsto width atTop atTop)
    (l : Tendsto depth atTop atTop)
    (w : ∀ᶠ i in atTop, 7*depth i ≤ Real.log (start i))
    (h : Tendsto (fun i => (width i:ℝ)/Real.sqrt (depth i)) atTop (𝓝 0))
    (z : 2*branches K*((70/9)*δ)^2 ≤ (1:ℝ))
    (q : LotusUpper start width δ) : targetExcess K f ≤ 0 := by
  have a : Tendsto basinOneFraction atTop (𝓝 (f 1)) := p 1
  have g : 0 ≤ 1-f 1 := sub_nonneg.mpr (pond_laws a).1
  exact certified_by_density p k ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ g (lotus_force a u v l w h q) 2) (by positivity)).trans z)

lemma lotus_dyadic (k : ℕ) :
    7*((k/16 : ℕ):ℝ) ≤ Real.log ((2^k:ℕ):ℝ) := by
  have b : (16:ℝ)*↑(k/16:ℕ) ≤ k := by exact_mod_cast (show 16*(k/16) ≤ k by omega)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  linarith only [b,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k),
    Nat.cast_nonneg (α:=ℝ) k]

lemma lotus_power : Tendsto (fun k : ℕ => 2^k : ℕ → ℕ) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

lemma lotus_depth : Tendsto (fun k : ℕ => k/16) atTop atTop :=
  Nat.tendsto_div_const_atTop (by decide)

end CollatzConjecture.Ceiling.PhysicalCentralColumns

namespace CollatzConjecture.Ceiling.PhysicalCentralColumns
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicParity CentralParityBit EndpointVariation AveragedEndpointTransfer
open UnrestrictedDateAgreement (bight_width)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (certified_by_density)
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

variable {width : ℕ → ℕ}

lemma lotus_short (h : Tendsto (fun k : ℕ => (width k:ℝ)/Real.sqrt k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (width k:ℝ)/Real.sqrt (k/16:ℕ)) atTop (𝓝 0) := by
  have g := h.const_mul 8
  rw [mul_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop (16:ℕ)] with k l
  have p : 0 < k/16 := by omega
  have q : 0 < k := by omega
  have b : Real.sqrt k ≤ 8*Real.sqrt (k/16:ℕ) := by
    have d := Real.sqrt_le_sqrt (by exact_mod_cast
      (show k ≤ 64*(k/16) by omega) : (k:ℝ) ≤ 64*(k/16:ℕ))
    rw [Real.sqrt_mul (by norm_num),show Real.sqrt 64 = 8 by norm_num] at d
    exact d
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (width k))).trans_eq (by ring)

def lotusWidth (k : ℕ) := k.sqrt.sqrt

lemma lotus_wide : Tendsto lotusWidth atTop atTop := by
  have p : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n*n)] with m h
    exact Nat.le_sqrt.mpr h
  exact p.comp p

lemma lotus_thin : Tendsto (fun k : ℕ => (lotusWidth k:ℝ)/Real.sqrt k) atTop (𝓝 0) := by
  have g : Tendsto (fun k : ℕ => 1/(lotusWidth k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp lotus_wide)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0,lotus_wide.eventually (eventually_gt_atTop 0)] with k l p
  have z : (k.sqrt:ℝ) ≤ Real.sqrt k :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' k)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← sq]
  exact (show (lotusWidth k:ℝ)^2 ≤ k.sqrt from by exact_mod_cast Nat.sqrt_le' k.sqrt).trans z

end CollatzConjecture.Ceiling.PhysicalCentralColumns

namespace CollatzConjecture.Ceiling.PhysicalCentralColumns
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicParity CentralParityBit EndpointVariation AveragedEndpointTransfer
open UnrestrictedDateAgreement (bight_width)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches)
open StoppingDateMargin (certified_by_density)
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

variable {width : ℕ → ℕ}

theorem lotus_power_band (a : Tendsto basinOneFraction atTop (𝓝 ρ))
    (v : Tendsto width atTop atTop)
    (h : Tendsto (fun k : ℕ => (width k:ℝ)/Real.sqrt k) atTop (𝓝 0)) (e : 0 < ε) :
    ∀ᶠ k in atTop,
      9/70*(1-ρ)-ε ≤ lotusScore (2^k) (width k) ∧
      lotusScore (2^k) (width k) ≤ (1-ρ)/2+ε :=
  lotus_band a lotus_power v lotus_depth (Eventually.of_forall lotus_dyadic) (lotus_short h) e

theorem lotus_power_test (v : Tendsto width atTop atTop)
    (h : Tendsto (fun k : ℕ => (width k:ℝ)/Real.sqrt k) atTop (𝓝 0)) :
    LotusUpper (fun k => 2^k) width 0 ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 :=
  lotus_test lotus_power v lotus_depth (Eventually.of_forall lotus_dyadic) (lotus_short h)

theorem lotus_standard :
    LotusUpper (fun k => 2^k) lotusWidth 0 ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 :=
  lotus_power_test lotus_wide lotus_thin

theorem lotus_power_sign (p : DensityList f) (k : 16 ≤ K)
    (v : Tendsto width atTop atTop)
    (h : Tendsto (fun i : ℕ => (width i:ℝ)/Real.sqrt i) atTop (𝓝 0))
    (z : 2*branches K*((70/9)*δ)^2 ≤ (1:ℝ))
    (q : LotusUpper (fun i => 2^i) width δ) : targetExcess K f ≤ 0 :=
  lotus_sign p k lotus_power v lotus_depth (Eventually.of_forall lotus_dyadic)
    (lotus_short h) z q

end CollatzConjecture.Ceiling.PhysicalCentralColumns
