import Collatz.Community.Ledger.TruncatedFourier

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
# Ternary translation stability for the exact-weight gap submass

Let Y_j be the Syracuse offset of j independent geometric gaps and S_j
their sum. glazeMass n j L is the law of Y_j modulo 3^n restricted to
S_j=L, with its original probability. For any requested power A,
allow j<=n with B*(n-j)<=n, for B sufficiently large depending on A.

* glaze_all bounds the oscillation at resolution j by C/n^A uniformly
  in L. glaze_translate gives the l1 comparison between any two
  translates by multiples of 3^j.
* glaze_finite, at any t, sums over all j-gap words of total <= t
  with counting measure. The comparison costs C*2^t/n^A for any
  bounded test that retains both the total and the offset.

The head is taken from TritMixingLift. We allow mass loss in both
parts of the convolution, adapting OptionHeadTailConvolution and
GatedSubmassComplement from the project's port of Lech Mazur's work.
The total constraint goes into the tail after the head split.
Use TruncatedFourier.brine_tail and the original quotient bound
to sum over head weights. Converting to counting measure and summing
over totals costs a geometric factor.

This is a finite offset law. The parity-word link and the treatment
of the endpoint intervals are separate steps for the campaign.
-/

namespace CollatzConjecture.Ceiling.TritWeightStability
open Finset Filter Topology InvariantDensity TaoDensity TruncatedFourier TritMixingPowers TritMixingLift
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

/-- Adapt the port's OptionHeadTailConvolution. Both gates may lose mass. -/
noncomputable def gateKernel {N : ℕ} [NeZero N] (τ : PMF (Option (ZMod N))) :
    Option (ZMod N) → PMF (Option (ZMod N))
  | none => PMF.pure none
  | some y => τ.map (Option.map (fun z => y+z))

theorem gateKernel_apply {N : ℕ} [NeZero N] (τ : PMF (Option (ZMod N))) (x y : ZMod N) :
    gateKernel τ (some y) (some x) = τ (some (x-y)) := by
  unfold gateKernel
  rw [PMF.map_apply,tsum_eq_single (some (x-y))]
  · simp
  intro z hz
  cases z with
  | none => simp
  | some z =>
    have hne : some x ≠ Option.map (fun z => y+z) (some z) := by
      intro h
      have hh : x = y+z := Option.some.inj h
      exact hz (congrArg some (by rw [hh]; abel))
    rw [ite_eq_right hne]

theorem gate_convolution {N : ℕ} [NeZero N] (p τ : PMF (Option (ZMod N))) (x : ZMod N) :
    (p.bind (gateKernel τ) (some x)).toReal =
      taoZModRawConvolution (fun y => (p (some y)).toReal) (fun z => (τ (some z)).toReal) x := by
  rw [PMF.bind_apply,tsum_fintype,Fintype.sum_option]
  have h0 : gateKernel τ none (some x) = 0 := by simp [gateKernel]
  rw [h0,mul_zero,zero_add]
  simp only [gateKernel_apply]
  rw [ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,taoZModRawConvolution]
  · exact fun i _ => ENNReal.mul_ne_top (p.apply_ne_top _) (τ.apply_ne_top _)

end CollatzConjecture.Ceiling.TritWeightStability

namespace CollatzConjecture.Ceiling.TritWeightStability
open Finset Filter Topology InvariantDensity TaoDensity TruncatedFourier TritMixingPowers TritMixingLift
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

noncomputable def glazeKey (n k T l : ℕ) (v : List ℕ+) : ZMod (3^n) :=
  (3^k*((2:ZMod (3^n))^l)⁻¹)*taoSection7OffsetPrefix n T v

noncomputable def glazeTail (n k T l L : ℕ) : ZMod (3^n) → ℝ :=
  taoGatedSubmass (geom2PNatListPMF T) (fun v => l+taoTupleWeight v=L) (glazeKey n k T l)

theorem glaze_dft (n k T l L : ℕ) (ξ : ZMod (3^n)) :
    ZMod.dft (fun x => (glazeTail n k T l L x : ℂ)) ξ =
      saltFourier n ξ T (3^k*((2:ZMod (3^n))^l)⁻¹)
        (fun t => if l+t=L then 1 else 0) := by
  let G := fun v => l+taoTupleWeight v=L
  let f := taoGatedOptionKey G (glazeKey n k T l)
  let W : Option (ZMod (3^n)) → ℂ := fun r =>
    match r with
    | none => 0
    | some x => taoForwardDFTKernel x ξ
  have he := finite_kernel_indicator_sum (geom2PNatListPMF T) f W
  rw [Fintype.sum_option,show W none=0 by rfl,zero_mul,zero_add] at he
  rw [tao_dft_apply]
  simp only [smul_eq_mul]
  refine Eq.trans he ?_
  unfold saltFourier
  apply tsum_congr
  intro v
  by_cases hv : l+taoTupleWeight v=L
  · simp [f,G,taoGatedOptionKey,hv,W,kernel_eM,glazeKey,mul_comm]
  · simp [f,G,taoGatedOptionKey,hv,W]

def GlazeEstimate (n m k T : ℕ) (δ : ℝ) :=
  ∀ (l L : ℕ) (ξ : ZMod (3^n)), ¬zmodThreePowMultiple n (n-m) ξ →
    ‖ZMod.dft (fun x => (glazeTail n k T l L x : ℂ)) ξ‖ ≤ δ

theorem glaze_frequency (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ (n m k T : ℕ), 9*n ≤ 10*m → 20*k ≤ 17*n → B*(n-(k+T)) ≤ n →
      GlazeEstimate n m k T (taoSection6TailDecayDelta C A n) := by
  obtain ⟨B,C,hB,hC,h⟩ := brine_tail A
  refine ⟨B,C,hB,hC,?_⟩
  intro n m k T hm hk ht l L ξ hξ
  rw [glaze_dft]
  exact h _ _ _ _ _ hm hk ht ξ hξ _ (fun t => by split <;> simp)

end CollatzConjecture.Ceiling.TritWeightStability

namespace CollatzConjecture.Ceiling.TritWeightStability
open Finset Filter Topology InvariantDensity TaoDensity TruncatedFourier TritMixingPowers TritMixingLift
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

noncomputable def glazeSlice (n k T l L : ℕ) : ZMod (3^n) → ℝ :=
  taoGatedSubmass (geom2PNatListPMF (k+T))
    (fun w => liftGate k l (w.take k) ∧ taoTupleWeight w = L)
    (taoSection7OffsetPrefix n (k+T))

noncomputable def glazePair (n k T l L : ℕ) (u v : List ℕ+) : Option (ZMod (3^n)) :=
  if liftGate k l u ∧ taoTupleWeight (u++v) = L then
    some (taoSection7OffsetPrefix n (k+T) (u++v)) else none

theorem glaze_kernel (n k T l L : ℕ) (u : List ℕ+) :
    (geom2PNatListPMF T).map (glazePair n k T l L u) =
    gateKernel (taoGatedOptionPMF (geom2PNatListPMF T)
      (fun v => l+taoTupleWeight v=L) (glazeKey n k T l))
      (taoGatedOptionKey (liftGate k l) (taoCor63SourceOffsetZMod n l) u) := by
  by_cases hu : liftGate k l u
  · simp only [taoGatedOptionKey,ite_eq_left hu,gateKernel,taoGatedOptionPMF,PMF.map_comp]
    congr 1
    funext v
    rw [glazePair,taoTupleWeight_append,taoSection7OffsetPrefix_append _ _ _ _ _ hu.1,
      taoSection7OffsetPrefix_eq_taoCor63SourceOffsetZMod n k l u hu.1 hu.2,hu.2]
    by_cases hv : l+taoTupleWeight v=L <;>
      simp [glazeKey,taoGatedOptionKey,hu,hv]
  · have hh : glazePair n k T l L u = fun _ => none := by
      funext v
      simp [glazePair,hu]
    rw [hh]
    simp only [taoGatedOptionKey,ite_eq_right hu,gateKernel]
    exact PMF.map_const _ none

theorem glaze_convolution (n k T l L : ℕ) :
    glazeSlice n k T l L = taoZModRawConvolution (liftHead n k l) (glazeTail n k T l L) := by
  let f := fun p : List ℕ+ × List ℕ+ => glazePair n k T l L p.1 p.2
  let g := fun w : List ℕ+ => (w.take k,w.drop k)
  have he : taoGatedOptionKey
      (fun w : List ℕ+ => liftGate k l (w.take k) ∧ taoTupleWeight w = L)
      (taoSection7OffsetPrefix n (k+T)) = f ∘ g := by
    funext w
    simp [taoGatedOptionKey,glazePair,f,g]
  have hs : (geom2PNatListPMF (k+T)).map g =
      (geom2PNatListPMF k).bind fun u =>
        (geom2PNatListPMF T).map fun v => (u,v) :=
    geom2PNatListPMF_map_take_drop_eq k T
  have hc : (geom2PNatListPMF (k+T)).map (f ∘ g) =
      (taoGatedOptionPMF (geom2PNatListPMF k) (liftGate k l)
        (taoCor63SourceOffsetZMod n l)).bind
      (gateKernel (taoGatedOptionPMF (geom2PNatListPMF T)
        (fun v => l+taoTupleWeight v=L) (glazeKey n k T l))) := by
    rw [← PMF.map_comp,hs,PMF.map_bind]
    unfold taoGatedOptionPMF
    rw [PMF.bind_map]
    congr 1
    funext u
    rw [PMF.map_comp]
    exact glaze_kernel n k T l L u
  funext z
  unfold glazeSlice taoGatedSubmass taoGatedOptionPMF
  rw [he,hc,gate_convolution]
  rfl

end CollatzConjecture.Ceiling.TritWeightStability

namespace CollatzConjecture.Ceiling.TritWeightStability
open Finset Filter Topology InvariantDensity TaoDensity TruncatedFourier TritMixingPowers TritMixingLift
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

/-- Split even if there is already a restriction on the words. -/
theorem glaze_partition {α β : Type*} (p : PMF α) (F G : α → Prop) (f : α → β) (y : β) :
    taoGatedSubmass p F f y = taoGatedSubmass p (fun a => G a ∧ F a) f y +
      taoGatedSubmass p (fun a => ¬G a ∧ F a) f y := by
  let H := fun b : Bool => fun a => (if b then G a else ¬G a) ∧ F a
  have hd : ∀ i ∈ (univ : Finset Bool), ∀ j ∈ (univ : Finset Bool), i ≠ j →
      ∀ a, H i a → H j a → False := by
    intro i _ j _ hij a hi hj
    cases i <;> cases j
    · exact hij rfl
    · exact hi.1 hj.1
    · exact hj.1 hi.1
    · exact hij rfl
  have hu : (fun a => ∃ i ∈ (univ : Finset Bool), H i a) = F := by
    funext a
    simp [H]
    tauto
  have hp := taoGatedSubmass_finset_union_eq_sum p univ H f hd y
  rw [hu] at hp
  simpa [H,add_comm] using hp

theorem glaze_subset {α β : Type*} (p : PMF α) (F G : α → Prop) (f : α → β) (y : β) :
    taoGatedSubmass p (fun a => ¬G a ∧ F a) f y ≤
      taoGatedSubmass p (fun a => ¬G a) f y := by
  have h := glaze_partition p (fun a => ¬G a) F f y
  rw [h]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (taoGatedSubmass_nonneg ..))
  congr 1
  funext a
  exact propext and_comm

theorem glaze_reject {α : Type*} (p : PMF α) (F G : α → Prop)
    (f : α → ZMod (3^n)) (hmn : m ≤ n) :
    taoZModPowOscillation m n (taoGatedSubmass p F f) ≤
      taoZModPowOscillation m n (taoGatedSubmass p (fun a => G a ∧ F a) f) +
      2 * taoGatedRejectedMass p G f := by
  rw [funext (glaze_partition p F G f)]
  refine (taoZModPowOscillation_add_le m n _ _).trans (add_le_add le_rfl ?_)
  refine (taoZModPowOscillation_le_two_mul_sum_abs hmn _).trans ?_
  rw [← taoGatedSubmass_complement_sum_eq_rejectedMass]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro y _
  rw [abs_of_nonneg (taoGatedSubmass_nonneg ..)]
  exact glaze_subset p F G f y

end CollatzConjecture.Ceiling.TritWeightStability

namespace CollatzConjecture.Ceiling.TritWeightStability
open Finset Filter Topology InvariantDensity TaoDensity TruncatedFourier TritMixingPowers TritMixingLift
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

theorem glaze_sum_oscillation (hd : GlazeEstimate n m k T (taoSection6TailDecayDelta C B n)) (hC : 0 ≤ C)
    (hn : 100 ≤ n) (hmn : m ≤ n) (hk : k = 17 * n / 20) (L : ℕ) :
    ∑ l ∈ liftLengths n, taoZModPowOscillation m n (glazeSlice n k T l L) ≤
      2 * n * taoSection6TailDecayDelta C B n := by
  let δ := taoSection6TailDecayDelta C B n
  let f := fun l => taoZModPowOscillation m n (glazeSlice n k T l L)
  have he : ∑ l ∈ liftLengths n, (f l) ^ 2 ≤ δ ^ 2 * (2 * n) := by
    calc
      _ ≤ ∑ l ∈ liftLengths n, δ ^ 2 * liftBudget k (2 * n) l := by
        refine sum_le_sum fun l hl => ?_
        change taoZModPowOscillation m n (glazeSlice n k T l L)^2 ≤ _
        rw [glaze_convolution]
        exact lift_scaled_square _ hmn (mem_range.mp (mem_filter.mp hl).1).le
          (mem_filter.mp hl).2 (taoSection6TailDecayDelta_nonneg hC _ _) (hd l L)
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        refine (liftBudget_sum _ _ _).trans ?_
        have h₁ : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
        have h₂ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        linarith
  have hc : ((liftLengths n).card : ℝ) ≤ 2 * n := by
    exact_mod_cast (show (liftLengths n).card ≤ 2 * n from
      (card_filter_le _ _).trans (card_range _).le)
  have hg : (∑ l ∈ liftLengths n, f l) ^ 2 ≤
      ((liftLengths n).card : ℝ) * ∑ l ∈ liftLengths n, (f l)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (liftLengths n) (fun _ => (1 : ℝ)) f
  have hδ : 0 ≤ δ := taoSection6TailDecayDelta_nonneg hC _ _
  apply le_of_sq_le_sq _ (by change 0 ≤ 2 * (n : ℝ) * δ; positivity)
  exact hg.trans ((mul_le_mul hc he (by positivity) (by positivity)).trans (by
    change 2 * (n : ℝ) * (δ ^ 2 * (2 * (n : ℝ))) ≤ (2 * (n : ℝ) * δ)^2
    exact le_of_eq (by ring)))

end CollatzConjecture.Ceiling.TritWeightStability

namespace CollatzConjecture.Ceiling.TritWeightStability
open Finset Filter Topology InvariantDensity TaoDensity TruncatedFourier TritMixingPowers TritMixingLift
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

/-- Joint probability of a fixed total and the offset modulo 3^n.
No renormalization on the specified total. -/
noncomputable def glazeMass (n j L : ℕ) : ZMod (3^n) → ℝ :=
  taoGatedSubmass (geom2PNatListPMF j) (fun w => taoTupleWeight w=L)
    (taoSection7OffsetPrefix n j)

set_option maxHeartbeats 65000 in
theorem glaze_union_oscillation (m n k T L : ℕ) :
    taoZModPowOscillation m n
      (taoGatedSubmass (geom2PNatListPMF (k+T)) (fun w => liftInside n k (w.take k) ∧ taoTupleWeight w = L)
        (taoSection7OffsetPrefix n (k+T))) ≤
      ∑ l ∈ liftLengths n, taoZModPowOscillation m n (glazeSlice n k T l L) := by
  have he : taoGatedSubmass (geom2PNatListPMF (k+T)) (fun w => liftInside n k (w.take k) ∧ taoTupleWeight w = L)
        (taoSection7OffsetPrefix n (k+T)) = fun y => ∑ l ∈ liftLengths n, glazeSlice n k T l L y := by
    funext y
    simp only [liftInside, ← exists_and_right, and_assoc]
    refine taoGatedSubmass_finset_union_eq_sum (geom2PNatListPMF (k+T)) (liftLengths n)
      (fun l w => liftGate k l (w.take k) ∧ taoTupleWeight w = L) (taoSection7OffsetPrefix n (k+T)) ?_ y
    intro i _ j _ hij w hw hw'
    exact hij (hw.1.2.symm.trans hw'.1.2)
  rw [he]
  have hr (y : ZMod (3 ^ n)) :=
    sum_coe_sort (liftLengths n) (fun l => glazeSlice n k T l L y)
  rw [← funext hr, ← sum_coe_sort (liftLengths n)
    (fun l => taoZModPowOscillation m n (glazeSlice n k T l L))]
  exact taoZModPowOscillation_sum_le_sum m n
    (fun l : ↥(liftLengths n) => glazeSlice n k T l.1 L)

set_option maxHeartbeats 65000 in
theorem glaze_all_slices (T L : ℕ) (hn : 100 ≤ n) (hmn : m ≤ n) (hk : k = 17 * n / 20) :
    taoZModPowOscillation m n (glazeMass n (k+T) L) ≤
      (∑ l ∈ liftLengths n, taoZModPowOscillation m n (glazeSlice n k T l L)) +
        4 * Real.exp (-(n : ℝ) / 12800) := by
  unfold glazeMass
  refine (glaze_reject (geom2PNatListPMF (k+T)) _ (fun w => liftInside n k (w.take k))
    _ hmn).trans ?_
  refine add_le_add (glaze_union_oscillation m n k T L) ?_
  rw [taoGatedRejectedMass_eq_toOuterMeasure]
  have hv := lift_outside hn hk
  rw [← geom2PNatListPMF_map_take_eq_of_le (show k ≤ k+T by omega),
    PMF.toOuterMeasure_map_apply] at hv
  change ((geom2PNatListPMF (k+T)).toOuterMeasure {w | ¬liftInside n k (w.take k)}).toReal ≤ _ at hv
  exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)).trans (by
    exact le_of_eq (by ring))

end CollatzConjecture.Ceiling.TritWeightStability

namespace CollatzConjecture.Ceiling.TritWeightStability
open Finset Filter Topology InvariantDensity TaoDensity TruncatedFourier TritMixingPowers TritMixingLift
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

theorem glaze_project (h : j ≤ n) (x r : ZMod (3^n)) :
    taoZModThreeProjection h (x+3^j*r) = taoZModThreeProjection h x := by
  rw [map_add,map_mul,taoZModThreeProjection_three_pow]
  have he : (3:ZMod (3^j))^j = 0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (3^j)
  rw [he,zero_mul,add_zero]

theorem glaze_fiber (h : j ≤ n) (p : ZMod (3^n) → ℝ) (x r : ZMod (3^n)) :
    zmodPowFiberSum j n p (x+3^j*r) = zmodPowFiberSum j n p x := by
  unfold zmodPowFiberSum
  refine sum_congr rfl fun y _ => ?_
  have hh : zmodSameResidueModPow j n y (x+3^j*r) ↔ zmodSameResidueModPow j n y x := by
    rw [zmodSameResidueModPow_iff_projection_eq h,zmodSameResidueModPow_iff_projection_eq h,
      glaze_project]
  simp only [hh]

theorem glaze_dist (h : j ≤ n) (p : ZMod (3^n) → ℝ) (r s : ZMod (3^n)) :
    ∑ y, |p (y+3^j*r)-p (y+3^j*s)| ≤ 2*taoZModPowOscillation j n p := by
  let f := fun y => |p y-zmodPowFiberAverageScale j n*zmodPowFiberSum j n p y|
  have he (r : ZMod (3^n)) : ∑ y, f (y+3^j*r) = taoZModPowOscillation j n p :=
    Equiv.sum_comp (Equiv.addRight (3^j*r)) f
  rw [two_mul,← congrArg₂ (·+·) (he r) (he s),← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  unfold f
  rw [glaze_fiber h,glaze_fiber h,abs_sub_comm (p (y+3^j*s))]
  exact abs_sub_le ..

end CollatzConjecture.Ceiling.TritWeightStability

namespace CollatzConjecture.Ceiling.TritWeightStability
open Finset Filter Topology InvariantDensity TaoDensity TruncatedFourier TritMixingPowers TritMixingLift
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

theorem glaze_local (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ n j L : ℕ, 100 ≤ n → j ≤ n → B*(n-j) ≤ n →
      taoZModPowOscillation j n (glazeMass n j L) ≤
        2*n*(C*20^A/(n:ℝ)^A) + 4*Real.exp (-(n:ℝ)/12800) := by
  obtain ⟨B,C,hB,hC,h⟩ := glaze_frequency A
  refine ⟨B+10,C,by positivity,hC,?_⟩
  intro n j L hn hj ht
  rw [Nat.add_mul] at ht
  have hm : 9*n ≤ 10*j := by omega
  let k := 17*n/20
  have hk : 20*k ≤ 17*n := by unfold k; omega
  obtain ⟨T,he⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
  subst j
  have hd := h n (k+T) k T hm hk (by omega)
  exact (glaze_all_slices T L hn hj (show k=17*n/20 from rfl)).trans
    (add_le_add (glaze_sum_oscillation hd hC.le hn hj rfl L) le_rfl)

theorem glaze_mass_small (h : j ≤ n) (L : ℕ) :
    taoZModPowOscillation j n (glazeMass n j L) ≤ 2 := by
  refine (taoZModPowOscillation_le_two_mul_sum_abs h _).trans ?_
  unfold glazeMass
  simp only [abs_of_nonneg (taoGatedSubmass_nonneg ..)]
  exact mul_le_of_le_one_right (by norm_num) (taoGatedSubmass_sum_le_one ..)

theorem glaze_all (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ n j L : ℕ, 1 ≤ n → j ≤ n → B*(n-j) ≤ n →
      taoZModPowOscillation j n (glazeMass n j L) ≤ C/(n:ℝ)^A := by
  obtain ⟨B,C,hB,hC,h⟩ := glaze_local (A+1)
  refine ⟨B,max (2*100^A) (liftCoefficient A C),hB,by positivity,?_⟩
  intro n j L hn hj ht
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  by_cases hu : 100 ≤ n
  · refine (h _ _ _ hu hj ht).trans (le_trans ?_
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
    unfold liftCoefficient
    rw [add_div,mul_assoc (4:ℝ),mul_div_assoc 4]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (lift_exponential _ _ hn) (by norm_num))
    rw [pow_succ (n:ℝ)]
    exact le_of_eq (by field_simp)
  · refine (glaze_mass_small hj L).trans ?_
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show n ≤ 100 by omega) : (n:ℝ) ≤ 100) _) (by norm_num)) (le_max_left _ _)

end CollatzConjecture.Ceiling.TritWeightStability

namespace CollatzConjecture.Ceiling.TritWeightStability
open Finset Filter Topology InvariantDensity TaoDensity TruncatedFourier TritMixingPowers TritMixingLift
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

theorem glaze_head (n j L : ℕ) : glazeMass n j L = liftHead n j L := by
  funext y
  unfold glazeMass liftHead taoGatedSubmass taoGatedOptionPMF
  rw [PMF.map_apply,PMF.map_apply]
  congr 1
  apply tsum_congr
  intro w
  by_cases hw : w.length=j
  · by_cases he : taoTupleWeight w=L
    · simp [taoGatedOptionKey, liftGate,hw,he,
        taoSection7OffsetPrefix_eq_taoCor63SourceOffsetZMod n j L w hw he]
    · simp [taoGatedOptionKey,liftGate,he]
  · simp [geom2PNatListPMF_apply_eq_zero_of_length_ne j w hw]

theorem glaze_words (h : L ≤ b) (f : ZMod (3^n) → ℝ) :
    ∑ y, glazeMass n j L y * f y =
      (∑ w ∈ liftRow j b L, f (taoSection7OffsetPrefix n j w)) / 2^L := by
  rw [glaze_head,← sum_fiberwise_of_maps_to (s:=liftRow j b L) (t:=univ)
    (g:=taoCor63SourceOffsetZMod n L) (fun _ _ => mem_univ _)
    (fun w => f (taoSection7OffsetPrefix n j w)),sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [lift_card h]
  let S := (liftRow j b L).filter (fun w => taoCor63SourceOffsetZMod n L w=y)
  have he : ∑ w ∈ S, f (taoSection7OffsetPrefix n j w) = ∑ _w ∈ S, f y := by
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨hl,hy⟩ := mem_filter.mp hw
    obtain ⟨hw1,hw2⟩ := (mem_liftRow h).mp hl
    rw [taoSection7OffsetPrefix_eq_taoCor63SourceOffsetZMod n j L w hw1 hw2,hy]
  rw [he,sum_const,nsmul_eq_mul]
  dsimp only [S]
  ring

end CollatzConjecture.Ceiling.TritWeightStability

namespace CollatzConjecture.Ceiling.TritWeightStability
open Finset Filter Topology InvariantDensity TaoDensity TruncatedFourier TritMixingPowers TritMixingLift
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

/-- Translate by multiples of 3^j after requiring a single total of
the j gaps. The bound is uniform in the total and the two translates. -/
theorem glaze_translate (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ n j L : ℕ, 1 ≤ n → j ≤ n → B*(n-j) ≤ n →
      ∀ r s : ZMod (3^n), ∑ y,
        |glazeMass n j L (y+3^j*r) - glazeMass n j L (y+3^j*s)| ≤ C/(n:ℝ)^A := by
  obtain ⟨B,C,hB,hC,h⟩ := glaze_all A
  refine ⟨B,2*C,hB,by positivity,?_⟩
  intro n j L hn hj ht r s
  rw [mul_div_assoc]
  exact (glaze_dist hj (glazeMass n j L) r s).trans
    (mul_le_mul_of_nonneg_left (h _ _ _ hn hj ht) (by norm_num))

/-- A common bounded test can be applied on the two translates. -/
theorem glaze_test (h : j ≤ n) (L : ℕ) (r s : ZMod (3^n)) (f : ZMod (3^n) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    |(∑ y, glazeMass n j L y * f (y+3^j*r)) -
      (∑ y, glazeMass n j L y * f (y+3^j*s))| ≤
      2 * taoZModPowOscillation j n (glazeMass n j L) := by
  let p := glazeMass n j L
  have he (r : ZMod (3^n)) :
      ∑ y, glazeMass n j L y * f (y+3^j*r) =
        ∑ y, p (y+3^j*(-r)) * f y := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (3^j*r)) (fun y => p (y+3^j*(-r))*f y))
    simp [p]
  rw [he r, he s, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (glaze_dist h p (-r) (-s)))
  refine sum_le_sum fun y _ => ?_
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

end CollatzConjecture.Ceiling.TritWeightStability

namespace CollatzConjecture.Ceiling.TritWeightStability
open Finset Filter Topology InvariantDensity TaoDensity TruncatedFourier TritMixingPowers TritMixingLift
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

/-- All gap words of fixed cardinality that fit in a binary word of t bits. -/
noncomputable def shortWords (t j : ℕ) :=
  (letterBox t j).filter (fun w => w.length=j ∧ taoTupleWeight w ≤ t)

theorem mem_shortWords : w ∈ shortWords t j ↔ w.length=j ∧ taoTupleWeight w ≤ t := by
  rw [shortWords,mem_filter]
  exact and_iff_right_of_imp fun h => h.1 ▸ mem_letterBox h.2

theorem glaze_row_sum (t j : ℕ) (f : List ℕ+ → ℝ) :
    ∑ w ∈ shortWords t j, f w = ∑ L ∈ range (t+1), ∑ w ∈ liftRow j t L, f w := by
  have hm : ∀ w ∈ shortWords t j, taoTupleWeight w ∈ range (t+1) :=
    fun w hw => mem_range.mpr (Nat.lt_succ_of_le (mem_shortWords.mp hw).2)
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun L hL => ?_
  have hl := Nat.le_of_lt_succ (mem_range.mp hL)
  refine sum_congr ?_ fun _ _ => rfl
  ext w
  rw [mem_filter,mem_shortWords,mem_liftRow hl]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hl⟩,h.2⟩⟩

theorem glaze_row (hj : j ≤ n) (hl : L ≤ t) (r s : ZMod (3^n))
    (f : ZMod (3^n) → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(∑ w ∈ liftRow j t L, f (taoSection7OffsetPrefix n j w+3^j*r)) -
      (∑ w ∈ liftRow j t L, f (taoSection7OffsetPrefix n j w+3^j*s))| ≤
      (2*taoZModPowOscillation j n (glazeMass n j L))*2^L := by
  have he := glaze_test hj L r s f hf
  rw [glaze_words hl (fun y => f (y+3^j*r)),glaze_words hl (fun y => f (y+3^j*s)),
    ← sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2^L by positivity),div_le_iff₀ (by positivity)] at he
  exact he

end CollatzConjecture.Ceiling.TritWeightStability

namespace CollatzConjecture.Ceiling.TritWeightStability
open Finset Filter Topology InvariantDensity TaoDensity TruncatedFourier TritMixingPowers TritMixingLift
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ : ZMod (3^n)} {w : List ℕ+}

lemma glaze_sum_pow (t : ℕ) :
    ∑ i ∈ range (t+1), (2:ℝ)^i ≤ 2*2^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [sum_range_succ,pow_succ (2:ℝ) t]
    linarith

/-- Finite-word translation, including the total weight as an observed variable. -/
theorem glaze_finite (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ n j t : ℕ, 1 ≤ n → j ≤ n → B*(n-j) ≤ n →
      ∀ (r s : ZMod (3^n)) (f : ℕ → ZMod (3^n) → ℝ), (∀ L x, |f L x| ≤ 1) →
        |(∑ w ∈ shortWords t j, f (taoTupleWeight w) (taoSection7OffsetPrefix n j w+3^j*r)) -
          (∑ w ∈ shortWords t j, f (taoTupleWeight w) (taoSection7OffsetPrefix n j w+3^j*s))| ≤
          C/(n:ℝ)^A * 2^t := by
  obtain ⟨B,C,hB,hC,h⟩ := glaze_all A
  refine ⟨B,4*C,hB,by positivity,?_⟩
  intro n j t hn hj ht r s f hf
  rw [glaze_row_sum,glaze_row_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hsum : ∑ i ∈ range (t+1), 2*(C/(n:ℝ)^A)*2^i ≤ 4*C/(n:ℝ)^A*2^t := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (glaze_sum_pow t) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  refine le_trans ?_ hsum
  apply sum_le_sum
  intro L hL
  have hl := Nat.le_of_lt_succ (mem_range.mp hL)
  have he (r : ZMod (3^n)) :
      ∑ w ∈ liftRow j t L, f (taoTupleWeight w) (taoSection7OffsetPrefix n j w+3^j*r) =
        ∑ w ∈ liftRow j t L, f L (taoSection7OffsetPrefix n j w+3^j*r) := by
    refine sum_congr rfl fun w hw => ?_
    rw [((mem_liftRow hl).mp hw).2]
  rw [he r,he s]
  exact (glaze_row hj hl r s (f L) (hf L)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h n j L hn hj ht) (by norm_num))
      (by positivity))

end CollatzConjecture.Ceiling.TritWeightStability
