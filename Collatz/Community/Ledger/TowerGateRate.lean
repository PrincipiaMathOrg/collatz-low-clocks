import Collatz.Community.Ledger.PairMergeRate
import Collatz.Community.Ledger.PairChainGate

/-!
# Full-measure tower certificates and the quadratic time scale at the corner

This addresses the rate and tower application in joshuaalsalihi's
n-57bea631bd. Inputs include jtsonis's folded pair chain, the tower
files (see n-af31bd663d), and the finite form of Anton Shakov's W (7)
proved in PairMergeRate. See TowerCorner for the obstruction at a
single 2-adic point and TowerCarries for why that area matters.

* two_sided_uncovered: the p-bit uncovered share from index j, on
  a full block or on odd inputs, is of order min(1,j/sqrt(p+1)).
* uncovered_rate: even after any r prescribed bits the share after n
  additional bits is at most C (1+j+r)/sqrt(n+1).
* tower_gate_ae: simultaneously for all h >= 230 and 3 <= j <= h+1,
  Haar-almost every 2-adic parameter belongs to a cell certified
  at that index. GateCell retains the community's strict Below.
* tower_gate_rate, density_gate: the corresponding finite estimate
  and natural-density statement on actual integer progressions.
* all_success, all_early, all_late: even using every admissible
  index and every earlier certificate, for each fixed h it takes
  order r^2 more bits to certify half of a deep corner cell.
* deep_example: 307185 prescribed bits at h=230 and 20 million
  additional bits give at most 229/501 coverage by these tests.

The lower bound is on the depth of these certificates. It is not
an obstruction to the gate itself. No open Collatz step is proved.
-/

open CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## A full fair block after any fixed bit prefix

This strengthens the passage from a single tower member to its
whole cell. Both inputs vary in an arithmetic progression and
we retain the exact average on the remaining bits.
-/

lemma aff_prefix (r : ℕ) (s : St) {a c : ℤ} (u : Odd a) (v : Odd c) :
    ∃ a' c' : ℤ, Odd a' ∧ Odd c' ∧
      ∀ i, adv^[r] (affState s a c (2^r*i)) = affState (adv^[r] s) a' c' i := by
  induction r generalizing s a c with
  | zero => exact ⟨a,c,u,v,fun i => by simp⟩
  | succ r ih =>
    obtain ⟨b,e,g,t,z⟩ := ih (adv s) (aff_odd u s.X) (aff_odd v s.Y)
    refine ⟨b,e,g,t,fun i => ?_⟩
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply,aff_next,z,Function.iterate_succ_apply]

lemma shifted_start (j U d i : ℕ) :
    start j (U + d*i) = affState (start j U) d ((3:ℤ)^j*d) i := by
  simp [start,affState,mul_add,mul_assoc]

lemma prefix_realization (j U r : ℕ) (o : Odd d) :
    ∃ a' c' : ℤ, Odd a' ∧ Odd c' ∧ ∀ i, adv^[r] (start j (U + d*(2^r*i))) =
      affState (adv^[r] (start j U)) a' c' i := by
  have g : Odd (d:ℤ) := by exact_mod_cast o
  have t : Odd ((3:ℤ)^j*(d:ℤ)) := Odd.mul (Odd.pow (by decide : Odd (3:ℤ))) g
  simp_rw [shifted_start]
  exact aff_prefix r (start j U) g t

noncomputable def pairAt (j U r : ℕ) := proj (adv^[r] (start j U))

lemma prefix_period (j U r : ℕ) : pairAt j U r = pairAt j (U%2^r) r := by
  obtain ⟨a,c,_,_,f⟩ := prefix_realization j (U%2^r) r (by decide : Odd 1)
  have h := f (U/2^r)
  rw [one_mul,Nat.mod_add_div] at h
  have z := congrArg proj h
  exact z

theorem prefix_average (j U r n : ℕ) (o : Odd d) (f : PairTest) :
    ∑ i ∈ range (2^n), f (pairAt j (U + d*(2^r*i)) (r+n)) =
      (2:ℝ)^n * afterBits n f (pairAt j U r) := by
  obtain ⟨a,c,g,t,v⟩ := prefix_realization j U r o
  refine Eq.trans ?_ (affine_average n (adv^[r] (start j U)) g t f)
  refine sum_congr rfl fun i _ => ?_
  rw [pairAt,Nat.add_comm r,Function.iterate_add_apply,v]

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## A quantitative bound valid even for a worst-case prefix

The prefix need not be random or short. Only its length r
enters the estimate. The suffix uses n independently varying
binary digits after the prescription.
-/

lemma prefix_growth {s : PairSite} (f : s.1 ≤ k) (v : s.2.natAbs ≤ 3^k) (c : Bool) :
    (step s c).1 ≤ k+1 ∧ (step s c).2.natAbs ≤ 3^(k+1) := by
  refine ⟨(child_le s c).trans (Nat.succ_le_succ f),?_⟩
  obtain ⟨m,b⟩ := s
  change m ≤ k at f
  change b.natAbs ≤ 3^k at v
  have t : (3:ℤ)^m ≤ (3:ℕ)^k := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) f
  have l : (0:ℤ) < 3^m := by positivity
  rw [pow_succ]
  simp only [step]
  split_ifs <;> simp only <;> omega

theorem prefix_size (j U r : ℕ) :
    (pairAt j U r).1 ≤ j+r ∧ (pairAt j U r).2.natAbs ≤ 3^(j+r) := by
  induction r with
  | zero => simp [pairAt,proj,start]
  | succ r ih =>
    rw [pairAt,Function.iterate_succ_apply',proj_adv,← Nat.add_assoc]
    exact prefix_growth ih.1 ih.2 _

theorem conditional_pair_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j U r n : ℕ,
      Real.sqrt ((n:ℝ)+1) * afterBits n pairLive (pairAt j U r) ≤ C*(1+j+r) := by
  obtain ⟨C,c,h⟩ := uniform_pair_rate
  refine ⟨2*C,by linarith,fun j U r n => ?_⟩
  obtain ⟨f,v⟩ := prefix_size j U r
  have g : (pairAt j U r).2.natAbs ≤ 3^(pairAt j U r).1*2^(2*(j+r)) := by
    refine v.trans (le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity)))
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _
  have z : Real.sqrt ((2*(j+r):ℕ):ℝ) ≤ 1+(j:ℝ)+r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    push_cast
    linarith only [sq_nonneg ((j:ℝ)+r)]
  refine (h _ _ n g).trans ?_
  rw [mul_comm 2 C,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  unfold bitSize gapSize
  linarith only [z,show ((pairAt j U r).1:ℝ) ≤ j+r by exact_mod_cast f]

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## Count the actual community certificates

Fix the depth and the clock to the same value p. The zero
residue is automatically excluded for j>0. Every other residue
is certified exactly when the corresponding pair is absorbed.
-/

open TowerMersenneGate

def coveredBit (j p U : ℕ) := certOk j (U%2^p) p p

lemma zero_start (j n : ℕ) : pairAt j 0 n = (j,0) := by
  have t : adv^[n] (start j 0) = ⟨j,0,false,0,0,n,n⟩ := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      simp [adv,step,S]
  rw [pairAt,t]
  rfl

lemma cert_residue (l : 0 < j) (p U : ℕ) :
    coveredBit j p U = true ↔ pairAt j U p = (0,0) := by
  rw [coveredBit,prefix_period]
  have z := Nat.mod_lt U (show 0 < 2^p by positivity)
  rcases Nat.eq_zero_or_pos (U%2^p) with a|a
  · rw [a,zero_start]
    simp [certOk,l.ne']
  rw [pairAt,merge_iff j _ p a]
  simp [certOk,a,z]

def holes (j U d r n : ℕ) : Finset ℕ :=
  (range (2^n)).filter fun i => coveredBit j (r+n) (U + d*(2^r*i)) ≠ true

theorem holes_exact (l : 0 < j) (o : Odd d) (U r n : ℕ) :
    ((holes j U d r n).card:ℝ) = 2^n * afterBits n pairLive (pairAt j U r) := by
  rw [holes,← marked_card,← prefix_average j U r n o pairLive]
  refine sum_congr rfl fun i _ => ?_
  simp only [pairLive,ne_eq,cert_residue l]

noncomputable def uncovered (j U d r n : ℕ) : ℝ := ((holes j U d r n).card:ℝ) / 2^n

lemma uncovered_exact (l : 0 < j) (o : Odd d) (U r n : ℕ) :
    uncovered j U d r n = afterBits n pairLive (pairAt j U r) := by
  rw [uncovered,holes_exact l o]
  field_simp

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## A quantitative upgrade of dense_merge for the explicit gate

See jtsonis n-40799f2529 and joshuaalsalihi n-57bea631bd.
The lower bound concerns failure of this certificate at this
date, not failure of the gate.
-/

theorem uncovered_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j U d r n : ℕ, 0 < j → Odd d →
      Real.sqrt ((n:ℝ)+1) * uncovered j U d r n ≤ C*(1+j+r) := by
  obtain ⟨C,c,h⟩ := conditional_pair_rate
  refine ⟨C,c,fun j U d r n l o => ?_⟩
  rw [uncovered_exact l o]
  exact h ..

theorem uncovered_lower (l : 0 < j) (o : Odd d) (U n : ℕ) (g : r ≤ 1) (t : n ≤ k^2)
    (p : j ≤ k) :
    (j:ℝ) ≤ 2*k*uncovered j U d r n := by
  have a : (pairAt j U r).1 = j := by
    interval_cases r
    · rfl
    simp [pairAt,proj,adv,start,step]
    split <;> rfl
  rw [uncovered_exact l o]
  have z := lower_gap (s:=pairAt j U r) (l.trans_le p) t (a.le.trans p)
  simpa only [gapSize,a] using z

theorem two_sided_uncovered :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j U d r n : ℕ, 0 < j → Odd d → r ≤ 1 →
      (j:ℝ) ≤ 2*(j+(n.sqrt:ℝ)+1)*uncovered j U d r n ∧
        Real.sqrt ((n:ℝ)+1) * uncovered j U d r n ≤ C*j := by
  obtain ⟨C,c,f⟩ := uncovered_rate
  refine ⟨3*C,by linarith,fun j U d r n l o g => ⟨?_,?_⟩⟩
  · have t : n ≤ (j+n.sqrt+1)^2 :=
      (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left (by omega) _)
    simpa using uncovered_lower l o U n g t (by omega)
  have v : 1 + (j:ℝ) + r ≤ 3*j := by exact_mod_cast (show 1+j+r ≤ 3*j by omega)
  linarith only [f j U d r n l o,mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ C by linarith)]

theorem uniform_cover (j r : ℕ) (l : 0 < j) (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ U d : ℕ, Odd d → uncovered j U d r n < ε := by
  obtain ⟨C,_,f⟩ := uncovered_rate
  have t : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
      (g:=fun n : ℕ => (n:ℝ)+1) (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually (eventually_gt_atTop (C*(1+j+r)/ε))] with n a U d o
  have b : C*(1+j+r) < Real.sqrt ((n:ℝ)+1)*ε := (div_lt_iff₀ e).mp a
  exact lt_of_mul_lt_mul_left ((f j U d r n l o).trans_lt b) (Real.sqrt_nonneg _)

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## Count binary cylinders with additive Haar measure

Use any finite translation-invariant measure, keeping the total
mass visible. In particular compactness makes this apply to
Mathlib's additive Haar measure with its own normalization.
-/

open MeasureTheory

noncomputable def wordAt (p : ℕ) (z : ℤ_[2]) : ℕ := (PadicInt.toZModPow p z).val

def dyadic (p i : ℕ) : Set ℤ_[2] := {z | wordAt p z = i}

lemma word_lt (p : ℕ) (z : ℤ_[2]) : wordAt p z < 2^p := ZMod.val_lt _

lemma open_dyadic (p i : ℕ) : IsOpen (dyadic p i) := by
  refine Metric.isOpen_iff.mpr fun x h =>
    ⟨((2:ℕ):ℝ)^(-(p:ℤ)),by positivity,?_⟩
  intro y f
  rw [Metric.mem_ball,dist_eq_norm] at f
  have t := (PadicInt.norm_le_pow_iff_mem_span_pow (y-x) p).mp f.le
  rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero] at t
  change wordAt p x = i at h
  change wordAt p y = i
  rwa [wordAt,t]

lemma translated_dyadic (p : ℕ) (h : i < 2^p) :
    (fun z : ℤ_[2] => (i:ℤ_[2]) + z) ⁻¹' dyadic p i = dyadic p 0 := by
  ext x
  change (PadicInt.toZModPow p ((i:ℤ_[2])+x)).val = i ↔ (PadicInt.toZModPow p x).val = 0
  have t : ((i:ZMod (2^p))).val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt h]
  rw [map_add,map_natCast]
  constructor
  · intro l
    have e := ZMod.val_injective _ (l.trans t.symm)
    have z := add_left_cancel (e.trans (add_zero _).symm)
    rw [z,ZMod.val_zero]
  intro l
  have z := ZMod.val_injective (2^p) (l.trans ZMod.val_zero.symm)
  rw [z,add_zero,t]

noncomputable section

scoped instance binaryMeasurable : MeasurableSpace ℤ_[2] := borel ℤ_[2]
scoped instance binaryBorel : BorelSpace ℤ_[2] := ⟨rfl⟩

variable (μ : Measure ℤ_[2]) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]

lemma dyadic_count (p : ℕ) (A : Finset ℕ) (h : A ⊆ range (2^p)) :
    μ.real (⋃ i ∈ A, dyadic p i) = (A.card:ℝ) * μ.real (dyadic p 0) := by
  have d : (A : Set ℕ).PairwiseDisjoint (dyadic p) := by
    refine Set.pairwiseDisjoint_iff.mpr ?_
    rintro i _ j _ ⟨x,hi,hj⟩
    exact (show wordAt p x = i from hi).symm.trans hj
  rw [measureReal_biUnion_finset d (fun i _ => (open_dyadic p i).measurableSet)]
  have t (i : ℕ) (m : i ∈ A) : μ.real (dyadic p i) = μ.real (dyadic p 0) := by
    rw [measureReal_def,measureReal_def,← measure_preimage_add μ (i:ℤ_[2]),
      translated_dyadic p (mem_range.mp (h m))]
  rw [sum_congr rfl t,sum_const,nsmul_eq_mul]

lemma dyadic_mass (p : ℕ) (A : Finset ℕ) (h : A ⊆ range (2^p)) :
    μ.real (⋃ i ∈ A, dyadic p i) = (A.card:ℝ) / 2^p * μ.real Set.univ := by
  have u : (⋃ i ∈ range (2^p), dyadic p i) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion₂.mpr ?_
    exact ⟨wordAt p x,mem_range.mpr (word_lt p x),rfl⟩
  have a := dyadic_count μ p _ (Subset.refl (range (2^p)))
  rw [u,card_range] at a
  push_cast at a
  rw [dyadic_count μ p A h,a]
  field_simp

end

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## Simultaneous full measure for every prescribed progression

Apply each finite estimate to its union of residue classes.
The event of never finding a certificate lies in every such
union. There is no independence hypothesis across depths.
-/

open MeasureTheory

def PrefixPaid (j U d r : ℕ) (z : ℤ_[2]) : Prop :=
  ∃ n : ℕ, coveredBit j (r+n) (U + d*(2^r*wordAt n z)) = true

variable (μ : Measure ℤ_[2]) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]

lemma unpaid_mass (j U d r n : ℕ) :
    μ.real {z | ¬ PrefixPaid j U d r z} ≤ uncovered j U d r n * μ.real Set.univ := by
  rw [uncovered,← dyadic_mass μ n _ (show holes j U d r n ⊆ range (2^n) from filter_subset ..)]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro z hz
  change ¬ PrefixPaid j U d r z at hz
  refine Set.mem_iUnion₂.mpr ⟨wordAt n z,mem_filter.mpr ⟨mem_range.mpr (word_lt n z),?_⟩,rfl⟩
  exact fun g => hz ⟨n,g⟩

theorem certificate_ae (l : 0 < j) (o : Odd d) (U r : ℕ) :
    ∀ᵐ z : ℤ_[2] ∂μ, PrefixPaid j U d r z := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  by_contra! h
  have t := measureReal_nonneg (μ:=μ) (s:=Set.univ)
  have f := (uniform_cover j r l _ (div_pos h (by positivity : 0 < μ.real Set.univ+1))).exists
  obtain ⟨n,p⟩ := f
  have v := (lt_div_iff₀ (by positivity : 0 < μ.real Set.univ+1)).mp (p U d o)
  have w : 0 ≤ uncovered j U d r n := by unfold uncovered;positivity
  linarith only [v,w,unpaid_mass μ j U d r n]

theorem simultaneous_ae :
    ∀ᵐ z : ℤ_[2] ∂μ, ∀ j U d r : ℕ, 0 < j → Odd d → PrefixPaid j U d r z := by
  simp only [ae_all_iff]
  intro j U d r l o
  exact certificate_ae μ l o U r

theorem haar_certificates :
    ∀ᵐ z : ℤ_[2] ∂Measure.addHaar, ∀ j U d r : ℕ, 0 < j → Odd d → PrefixPaid j U d r z :=
  simultaneous_ae Measure.addHaar

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## A common full-measure set for the community gate

The conclusion is uniform over all natural tower members in
the certified binary cell and all predicates P subject to the
same strict Below hypothesis as in TowerMersenneGate.gate_of_cert.
-/

open TowerMersenneGate MeasureTheory

def GateCell (h p u : ℕ) : Prop :=
  ∀ w k : ℕ, w % 2^p = u % 2^p → 0 < w → 2^h*w = 17 + 243*k →
    ∀ P : ℕ → Prop, (∀ a, P a ↔ P (shortcutStep a)) →
      (∀ y, 0 < y → y < 10 + 144*k → (P y ↔ P 1)) →
      (P (10 + 144*k) ↔ P (9*(10 + 144*k) - 1))

lemma covered_gate (hh : 230 ≤ h) (hj : 3 ≤ j) (u : j ≤ h+1)
    (g : coveredBit j p (3^(h+2-j)*w) = true) :
    GateCell h p w := by
  intro x k c l hx P hp t
  have v := Nat.ModEq.mul_left (3^(h+2-j)) (show x ≡ w [MOD 2^p] from c)
  exact gate_of_cert hh hj u l hx g v hp t

theorem tower_gate_ae :
    ∀ᵐ z : ℤ_[2] ∂Measure.addHaar, ∀ h j : ℕ, 230 ≤ h → 3 ≤ j → j ≤ h+1 →
      ∃ p : ℕ, coveredBit j p (3^(h+2-j)*wordAt p z) = true ∧ GateCell h p (wordAt p z) := by
  filter_upwards [haar_certificates] with z t h j hh hj u
  obtain ⟨p,v⟩ := t j 0 (3^(h+2-j)) 0 (by omega) (Odd.pow (by decide : Odd 3))
  rw [zero_add,pow_zero,one_mul,zero_add] at v
  exact ⟨p,v,covered_gate hh hj u v⟩

noncomputable def gateHoles (h w r n : ℕ) : Finset ℕ :=
  (range (2^n)).filter fun i => ¬ GateCell h (r+n) (w + 243*(2^r*i))

lemma gate_subset (hh : 230 ≤ h) (hj : 3 ≤ j) (u : j ≤ h+1) (w r n : ℕ) :
    gateHoles h w r n ⊆ holes j (3^(h+2-j)*w) (3^(h+2-j)*243) r n := by
  intro i f
  obtain ⟨a,g⟩ := mem_filter.mp f
  refine mem_filter.mpr ⟨a,fun e => g (covered_gate hh hj u ?_)⟩
  rw [mul_add,← mul_assoc]
  exact e

theorem tower_gate_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h w r n : ℕ, 230 ≤ h →
      Real.sqrt ((n:ℝ)+1) * ((gateHoles h w r n).card:ℝ) ≤ C*(4+r)*2^n := by
  obtain ⟨C,c,f⟩ := uncovered_rate
  refine ⟨C,c,fun h w r n hh => ?_⟩
  have q := gate_subset hh (by decide : 3 ≤ 3) (by omega) w r n
  have o : Odd (3^(h+2-3)*243) := Odd.mul (Odd.pow (by decide : Odd 3)) (by decide)
  have t := f 3 (3^(h+2-3)*w) _ r n (by decide) o
  rw [uncovered,← mul_div_assoc,div_le_iff₀ (by positivity)] at t
  norm_num at t
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card q)) (by positivity)).trans t

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## The actual prefix gap at the index-three corner

The second arm takes only even steps. The first uses three
odd steps in the first five and then has the parity prefix of
the usual shortcut cycle. Thus the gap grows at half speed.
See jtsonis, TowerCorner.lean, for the no-certificate argument
at every index j ≥ 2.
-/

lemma odd_shift (k x t : ℕ) :
    shortcutOddCount k (x+2^k*t) = shortcutOddCount k x := by
  have e : x + 2^k*(t+1) = x+2^k*t+2^k*1 := by rw [mul_add,add_assoc]
  have v := congrArg (shortcutStep^[k]) e
  rw [shortcutIterate_add_two_pow_mul,shortcutIterate_add_two_pow_mul k (x+2^k*t),
    shortcutIterate_add_two_pow_mul,mul_add,mul_one,mul_one,← add_assoc] at v
  exact Nat.pow_right_injective (by decide : 2 ≤ 3) (Nat.add_left_cancel v.symm)

lemma ones_count (n : ℕ) : shortcutOddCount n 1 = (n+1)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h _ =>
    rw [add_comm,shortcutOddCount_iterate_add,
      show shortcutOddCount 2 1 = 1 by decide,show shortcutStep^[2] 1 = 1 by decide,h]
    omega

lemma corner_start (a : 27*U = 2^(5+r)*m+1) :
    shortcutOddCount 5 (U-1) = 3 ∧ shortcutStep^[5] (U-1) = 1+2^r*m := by
  rw [pow_add,mul_assoc,show (2:ℕ)^5=32 by decide] at a
  have l : U-1 = 18+2^5*(U/32) := by omega
  rw [l,odd_shift,shortcutIterate_add_two_pow_mul,show shortcutOddCount 5 18 = 3 by decide,
    show shortcutStep^[5] 18 = 17 by decide]
  omega

lemma corner_counts (a : 27*U = 2^(5+r)*m+1) :
    shortcutOddCount (5+r) (U-1) = 3+(r+1)/2 ∧
    shortcutOddCount (5+r) (3^3*U-1) = 0 := by
  obtain ⟨u,v⟩ := corner_start a
  rw [shortcutOddCount_iterate_add,u,v,odd_shift,ones_count,
    show (3:ℕ)^3=27 by decide,a,Nat.add_sub_cancel,shortcutOddCount_two_pow_mul]
  exact ⟨rfl,rfl⟩

theorem corner_gap (a : 27*U = 2^(5+r)*m+1) :
    (pairAt 3 U (5+r)).1 = (r+1)/2 := by
  obtain ⟨f,t⟩ := corner_counts a
  obtain ⟨_,_,p,q⟩ := orbit_eq 3 U (by omega) (5+r)
  have g := iter_inv (start_inv 3 U) (5+r)
  rw [pairAt,proj]
  rw [f] at p
  rw [t] at q
  cases v : (adv^[5+r] (start 3 U)).σ with
  | false =>
    have e := (g.1 v).2
    omega
  | true =>
    have e := (g.2 v).2
    omega

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## Survival close to one before the square of the gap

The quadratic lower estimate retains the numerator and the
clock. Use it when the prefix gap is large.
-/

lemma live_square (A b : ℝ) (s : PairSite) :
    (2*A*b)*gapSize s - b^2 * gapSquare s ≤ A^2 * pairLive s := by
  by_cases a : s = (0,0)
  · subst s; simp [gapSquare,gapSize,pairLive,bitMark]
  rw [pairLive,bitMark,ite_eq_left a,gapSquare]
  linarith only [sq_nonneg (A-b*gapSize s)]

theorem square_lower (s : PairSite) (n : ℕ) :
    gapSize s ^ 2 ≤ (gapSize s ^ 2 + n)*afterBits n pairLive s := by
  have t : 0 ≤ occupation n (jumpAt 0) s :=
    occ_pos (fun _ => (bit_bounds _).1) n s
  let A := gapSize s ^ 2 + n
  have h : 0 ≤ gapSize s := Nat.cast_nonneg _
  have g : 0 ≤ A := by unfold A;positivity
  rcases g.eq_or_lt with a|a
  · rw [show gapSize s ^ 2 + n = 0 from a.symm,zero_mul]
    exact (le_add_of_nonneg_right (Nat.cast_nonneg n)).trans_eq a.symm
  have f := pair_compare (live_square A (gapSize s)) n s
  rw [after_diff,after_scale,after_scale,after_scale,expected_gap] at f
  have q : afterBits n gapSquare s ≤ A := after_square n s
  apply le_of_mul_le_mul_left _ a
  change A * gapSize s ^ 2 ≤ A * (A * afterBits n pairLive s)
  linarith only [f,mul_le_mul_of_nonneg_left q (sq_nonneg (gapSize s)),
    mul_nonneg (mul_nonneg a.le h) t]

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## A quadratic threshold inside the corner cells

Take index j=3. Prescribe 5+2m bits of the corner and allow n
more. The uncovered fraction concerns the one certificate with
depth and time both 5+2m+n. The lower estimate is not a lower
bound on failure of the gate or of a family of certificates.
-/

def CornerMember (h w m : ℕ) : Prop :=
  w % 2 = 1 ∧ (2^h*w)%243 = 17 ∧
  (3^(h+2)*w) % 2^(5+2*m) = 1

noncomputable def cornerShare (h w m n : ℕ) :=
  uncovered 3 (3^(h-1)*w) (3^(h-1)*243) (5+2*m) n

theorem corner_members (h m : ℕ) : ∃ w, CornerMember h w m := by
  obtain ⟨w,_,v,t,u,_⟩ := TowerCarries.exists_tower h (5+2*m) 1 (by decide)
  have f : 1 < 2^(5+2*m) := one_lt_pow₀ (by decide) (by omega)
  exact ⟨w,v,t,u.trans (Nat.mod_eq_of_lt f)⟩

lemma corner_width (l : 1 ≤ h) (g : CornerMember h w m) :
    (pairAt 3 (3^(h-1)*w) (5+2*m)).1 = m := by
  have a : 27*(3^(h-1)*w) = 3^(h+2)*w := by
    rw [← mul_assoc,show (27:ℕ) = 3^3 by decide,← pow_add,show 3+(h-1)=h+2 by omega]
  have t := Nat.mod_add_div (3^(h+2)*w) (2^(5+2*m))
  rw [g.2.2,add_comm,← a] at t
  rw [corner_gap t.symm]
  omega

lemma corner_block (h w m n : ℕ) :
    cornerShare h w m n =
      afterBits n pairLive (pairAt 3 (3^(h-1)*w) (5+2*m)) :=
  uncovered_exact (by decide) (Odd.mul (Odd.pow (by decide : Odd 3)) (by decide)) _ _ _

theorem corner_lower (l : 1 ≤ h) (g : CornerMember h w m) (n : ℕ) :
    (m:ℝ)^2 ≤ ((m:ℝ)^2+n)*cornerShare h w m n ∧
      (m:ℝ) ≤ 2*(m+(n.sqrt:ℝ)+1)*cornerShare h w m n := by
  have a := corner_width l g
  rw [corner_block]
  constructor
  · simpa only [gapSize,a] using square_lower (pairAt 3 (3^(h-1)*w) (5+2*m)) n
  have v : n ≤ (m+n.sqrt+1)^2 :=
    (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left (by omega) _)
  have q := lower_gap (s:=pairAt 3 (3^(h-1)*w) (5+2*m)) (by omega : 0 < m+n.sqrt+1) v
    (by omega)
  simpa [gapSize,a] using q

theorem corner_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h w m n : ℕ, 1 ≤ m →
      Real.sqrt ((n:ℝ)+1)*cornerShare h w m n ≤ C*m := by
  obtain ⟨C,c,f⟩ := uncovered_rate
  refine ⟨11*C,by linarith,fun h w m n l => ?_⟩
  have t := f 3 (3^(h-1)*w) (3^(h-1)*243) (5+2*m) n (by decide)
    (Odd.mul (Odd.pow (by decide : Odd 3)) (by decide))
  push_cast at t
  have a : 1 ≤ (m:ℝ) := by exact_mod_cast l
  unfold cornerShare
  linarith only [t,mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ C by linarith)]

theorem corner_half :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ h w m n : ℕ, 1 ≤ h → 1 ≤ m → CornerMember h w m →
      (n < m^2 → 1/2 < cornerShare h w m n) ∧
      (D*(m:ℝ)^2 ≤ n → cornerShare h w m n ≤ 1/2) := by
  obtain ⟨C,c,f⟩ := corner_rate
  refine ⟨(2*C)^2,by nlinarith,fun h w m n l a g => ⟨?_,?_⟩⟩
  · intro s
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ (m:ℝ)^2+n by positivity)
    linarith only [(corner_lower l g n).1,show (n:ℝ) < (m:ℝ)^2 by exact_mod_cast s]
  intro s
  have v : 2*C*m ≤ Real.sqrt ((n:ℝ)+1) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    linarith only [s]
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt ((n:ℝ)+1) by positivity)
  linarith only [v,f h w m n a]

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## A lower bound on the gap at all admissible indices

For a prefix on the corner, the second unshifted arm y=3^j U-1
takes only even steps. We use an integer difference with the
denominator 2^i retained. At an even step the difference stands
still. At an odd step it receives a strictly positive correction.
-/

def lowCount (U i : ℕ) := shortcutOddCount i (U-1)
def lowParity (U i : ℕ) := shortcutStep^[i] (U-1) % 2

def driftNum (j U i : ℕ) : ℤ :=
  2^i * (3:ℤ)^j * (shortcutStep^[i] (U-1):ℤ) -
    3^lowCount U i * ((3^j * U - 1:ℕ):ℤ)

lemma low_count_succ (U i : ℕ) :
    lowCount U (i+1) = lowCount U i + lowParity U i :=
  shortcutOddCount_succ_last i (U-1)

lemma low_bits (U i : ℕ) : lowParity U i = 0 ∨ lowParity U i = 1 :=
  Nat.mod_two_eq_zero_or_one _

lemma num_even (a : lowParity U i = 0) : driftNum j U (i+1) = driftNum j U i := by
  let X := shortcutStep^[i] (U-1)
  have f : 2*shortcutStep X = X := two_mul_shortcutStep_of_mod_two_eq_zero a
  have t : 2*(shortcutStep X:ℤ) = X := by exact_mod_cast f
  rw [driftNum,driftNum,low_count_succ,a,Nat.add_zero,Function.iterate_succ_apply',pow_succ]
  linear_combination (2:ℤ)^i*3^j * t

lemma num_odd (a : lowParity U i = 1) :
    driftNum j U (i+1) = 3*driftNum j U i + 2^i*3^j := by
  let X := shortcutStep^[i] (U-1)
  have f : 2*shortcutStep X = 3*X+1 := two_mul_shortcutStep_of_mod_two_eq_one a
  have t : 2*(shortcutStep X:ℤ) = 3*X+1 := by exact_mod_cast f
  rw [driftNum,driftNum,low_count_succ,a,Function.iterate_succ_apply',pow_succ,pow_succ]
  linear_combination (2:ℤ)^i*3^j * t

lemma initial_num (j : ℕ) (u : 0 < U) : driftNum j U 0 = 1-3^j := by
  have t : 1 ≤ 3^j*U := Nat.succ_le_of_lt (by positivity)
  simp only [driftNum,lowCount,Function.iterate_zero_apply,show shortcutOddCount 0 (U-1) = 0 by rfl,
    pow_zero,one_mul,Nat.cast_sub t,Nat.cast_sub u]
  push_cast
  ring

lemma first_low_even (a : 3^j*U = 2^(r+1)*m+1) : lowParity U 0 = 0 := by
  have o : Odd (3^j:ℕ) := Odd.pow (by decide : Odd 3)
  have p := Nat.odd_iff.mp o
  have b : (3^j*U)%2=1 := by rw [a,pow_succ',mul_assoc];omega
  rw [Nat.mul_mod,p,one_mul,Nat.mod_mod] at b
  rw [lowParity,Function.iterate_zero_apply]
  omega

lemma no_vanishing (l : 2 ≤ j) (u : 0 < U) (q : lowParity U 0 = 0) (i : ℕ) :
    1-3^j ≤ driftNum j U i ∧ driftNum j U i ≠ 0 := by
  have t : (9:ℤ) ≤ 3^j := (show (9:ℤ) = 3^2 by decide).le.trans
    (pow_le_pow_right₀ (by decide) l)
  induction i with
  | zero => rw [initial_num j u];omega
  | succ i ih =>
    rcases low_bits U i with e|e
    · rwa [num_even e]
    rw [num_odd e]
    rcases lt_or_ge i 2 with s|s
    · interval_cases i
      · omega
      rw [show driftNum j U 1 = driftNum j U 0 from num_even q,initial_num j u]
      norm_num
      omega
    have g : (4:ℤ) ≤ 2^i := (show (4:ℤ) = 2^2 by decide).le.trans
      (pow_le_pow_right₀ (by decide) s)
    have w := mul_le_mul_of_nonneg_right g (show (0:ℤ) ≤ 3^j by positivity)
    omega

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## Prefix time versus the number of odd steps

The prefix supplies 2^i as a divisor of the nonzero numerator.
After j odd steps one has the additional divisor 3^j. The next
odd step then increases its absolute value by at most a factor
of four, independently of j.
-/

lemma divisor_size (a : 3^j*U - 1 = 2^r*m) (z : driftNum j U i ≠ 0) (l : i ≤ r)
    (x : k ≤ j) (y : k ≤ lowCount U i) :
    (2:ℤ)^i*3^k ≤ |driftNum j U i| := by
  apply Int.le_of_dvd (abs_pos.mpr z)
  rw [dvd_abs,driftNum,a]
  push_cast
  apply dvd_sub
  · exact dvd_mul_of_dvd_left (mul_dvd_mul dvd_rfl (pow_dvd_pow _ x)) _
  rw [mul_comm (3^lowCount U i)]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow _ l) _) (pow_dvd_pow _ y)

lemma budget_factor (l : 2 ≤ j) : (3:ℤ)+3^j ≤ 4^j := by
  induction j, l using Nat.le_induction with
  | base => decide
  | succ j _ ih =>
    rw [pow_succ,pow_succ]
    linarith only [ih,show (0:ℤ) ≤ 4^j by positivity]

lemma odd_num_bound (t : lowParity U i = 1) :
    |driftNum j U (i+1)| ≤ 3*|driftNum j U i|+2^i*3^j := by
  rw [num_odd t]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3),
    abs_of_pos (by positivity : (0:ℤ)<2^i*3^j)]

def countBudget (j k : ℕ) := j + j*min j k + (k-j)

lemma count_capped (j k : ℕ) : countBudget j k ≤ j+j*j+(k-j) :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left j (min_le_left _ _)) _) _

theorem num_budget (l : 2 ≤ j) (u : 0 < U) (q : lowParity U 0 = 0)
    (a : 3^j*U - 1 = 2^r*m) (f : i ≤ r) :
    |driftNum j U i| ≤ (4:ℤ)^countBudget j (lowCount U i) := by
  induction i with
  | zero =>
    rw [initial_num j u,show lowCount U 0 = 0 by rfl]
    have g : (1:ℤ) ≤ 3^j := one_le_pow₀ (by decide)
    simp only [countBudget,_root_.min_zero,Nat.mul_zero,add_zero,Nat.zero_sub,abs_of_nonpos
      (sub_nonpos.mpr g)]
    linarith only [budget_factor l]
  | succ i ih =>
    have t := ih (by omega)
    rw [low_count_succ]
    rcases low_bits U i with e|e
    · rwa [e,Nat.add_zero,num_even e]
    rw [e]
    have d (k : ℕ) := divisor_size (k:=k) a (no_vanishing l u q i).2 (by omega : i ≤ r)
    refine (odd_num_bound e).trans ?_
    by_cases small : lowCount U i < j
    · have h : countBudget j (lowCount U i+1) = j+countBudget j (lowCount U i) := by
        simp only [countBudget,min_eq_right (show lowCount U i+1 ≤ j from small),min_eq_right small.le,
          Nat.sub_eq_zero_of_le (show lowCount U i+1 ≤ j from small),Nat.sub_eq_zero_of_le small.le,Nat.mul_succ]
        omega
      rw [h,pow_add]
      have v := d 0 (by omega) (by omega)
      rw [pow_zero,mul_one] at v
      refine le_trans ?_ (mul_le_mul (budget_factor l) t (abs_nonneg _) (by positivity))
      linarith only [mul_le_mul_of_nonneg_right v (show (0:ℤ) ≤ 3^j by positivity)]
    push Not at small
    have h : countBudget j (lowCount U i+1) = countBudget j (lowCount U i)+1 := by
      simp only [countBudget,min_eq_left small,min_eq_left (show j ≤ lowCount U i+1 by omega)]
      omega
    rw [h,pow_succ]
    linarith only [t,d j le_rfl small]

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## Simultaneous lower bounds through all tower indices
-/

theorem clock_cost (l : 2 ≤ j) (a : 3^j*U = 2^r*m+1) :
    r ≤ 2*(j + j*j + (lowCount U r-j)) := by
  rcases Nat.eq_zero_or_pos r with rfl|s
  · exact Nat.zero_le _
  have u : 0 < U := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at a;omega)
  have f : 3^j*U-1 = 2^r*m := by omega
  have q : lowParity U 0 = 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero s.ne'
    exact first_low_even a
  have d := divisor_size f (no_vanishing l u q r).2 le_rfl (k:=0) (by omega) (by omega)
  rw [pow_zero,mul_one] at d
  have g := num_budget l u q f (i:=r) le_rfl
  have c := (d.trans g).trans (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 4)
    (count_capped j (lowCount U r)))
  rw [show (4:ℤ) = 2^2 by decide,← pow_mul] at c
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp c

lemma gap_from_count (a : 3^j*U = 2^r*m+1) :
    lowCount U r - j ≤ (pairAt j U r).1 := by
  have u : 1 ≤ U := by
    by_contra! p
    have q : U=0 := by omega
    rw [q,mul_zero] at a
    omega
  obtain ⟨_,_,p,q⟩ := orbit_eq j U u r
  have g := iter_inv (start_inv j U) r
  rw [pairAt,proj,lowCount]
  rw [a,Nat.add_sub_cancel,shortcutOddCount_two_pow_mul] at q
  cases v : (adv^[r] (start j U)).σ with
  | false =>
    have e := (g.1 v).2
    omega
  | true =>
    have e := (g.2 v).2
    omega

def prefixPrice (h : ℕ) := 2*((h+1)+(h+1)*(h+1))

theorem all_gaps (l : 3 ≤ j) (u : j ≤ h+1) (c : (3^(h+2)*w)%2^r = 1)
    (m : ℕ) (b : prefixPrice h + 2*m ≤ r) :
    m ≤ (pairAt j (3^(h+2-j)*w) r).1 := by
  let A := 3^(h+2)*w/2^r
  have a : 3^j*(3^(h+2-j)*w) = 2^r*A+1 := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : j ≤ h+2)]
    have f := Nat.mod_add_div (3^(h+2)*w) (2^r)
    rw [c,add_comm] at f
    exact f.symm
  have f := clock_cost (by omega : 2 ≤ j) a
  have t := gap_from_count a
  have v := Nat.mul_le_mul u u
  unfold prefixPrice at b
  omega

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## A certificate at any earlier depth

Taking the depth and the clock equal to the full budget loses
no certificate. Once the two components of the pair state both
vanish, they remain zero.
-/

open TowerMersenneGate

lemma absorbed_pair (a : pairAt j U k = (0,0)) (p : k ≤ n) : pairAt j U n = (0,0) := by
  induction n, p using Nat.le_induction with
  | base => exact a
  | succ n _ ih =>
    rw [pairAt,Function.iterate_succ_apply',proj_adv]
    unfold pairAt at ih
    rw [ih]
    cases coin (adv^[n] (start j U)) <;> decide

def PaidBy (j p U : ℕ) :=
  ∃ c n k, n ≤ p ∧ U % 2^n = c ∧ certOk j c n k = true

theorem paid_iff (l : 0 < j) : PaidBy j p U ↔ coveredBit j p U = true := by
  refine ⟨?_,fun a => ⟨_,p,p,le_rfl,rfl,a⟩⟩
  rintro ⟨c,n,k,v,f,g⟩
  simp only [certOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at g
  obtain ⟨⟨⟨⟨u,_⟩,s⟩,e⟩,y⟩ := g
  apply (cert_residue l ..).mpr
  apply absorbed_pair _ v
  rw [prefix_period,f]
  apply absorbed_pair _ s
  exact (merge_iff j c k u).mpr ⟨e,y⟩

def towerMult (h j : ℕ) := 3^(h+2-j)
def towerArg (w r i : ℕ) := w+243*(2^r*i)

def indices (h : ℕ) := Icc 3 (h+1)

def HasHit (h w r n i : ℕ) :=
  ∃ j ∈ indices h, PaidBy j (r+n) (towerMult h j*towerArg w r i)

noncomputable def hitRate (h w r n : ℕ) : ℝ :=
  (∑ i ∈ range (2^n), bitMark (HasHit h w r n i)) / 2^n

noncomputable def indexHoles (h w r n j : ℕ) :=
  uncovered j (towerMult h j*w) (towerMult h j*243) r n

lemma index_failure (l : 0 < j) (h w r n : ℕ) :
    (∑ i ∈ range (2^n), bitMark (¬ PaidBy j (r+n) (towerMult h j*towerArg w r i))) / 2^n =
      indexHoles h w r n j := by
  rw [indexHoles,uncovered,holes,← marked_card]
  refine congrArg (· / (2:ℝ)^n) (sum_congr rfl fun i _ => ?_)
  rw [towerArg,mul_add,← mul_assoc,paid_iff l]

theorem hit_gate {h w : ℕ} (hh : 230 ≤ h) (a : HasHit h w r n i) :
    GateCell h (r+n) (towerArg w r i) := by
  obtain ⟨j,l,g⟩ := a
  obtain ⟨b,e⟩ := mem_Icc.mp l
  exact covered_gate hh b e ((paid_iff (by omega : 0 < j)).mp g)

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## A natural-density version for the integer parameters

A fixed binary prefix of a tower progression is allowed.
The bound is uniform over its initial representative, and
over the level h. A failure at every time contributes at
most once per sample.
-/

def EverPaid (h w : ℕ) := ∃ p, GateCell h p w

noncomputable def unpaidCount (h w r N : ℕ) :=
  ∑ i ∈ range N, bitMark (¬EverPaid h (towerArg w r i))

lemma unpaid_block (h w r n s : ℕ) :
    (∑ i ∈ range (2^n), bitMark (¬EverPaid h (towerArg w r (s+i)))) ≤
      ((gateHoles h (towerArg w r s) r n).card:ℝ) := by
  rw [gateHoles,← marked_card]
  refine sum_le_sum fun i _ => ?_
  have e : towerArg w r (s+i) = towerArg w r s + 243*(2^r*i) := by
    unfold towerArg
    ring
  by_cases a : EverPaid h (towerArg w r (s+i))
  · simpa [bitMark,a] using
      (bit_bounds (¬ GateCell h (r+n) (towerArg w r s+243*(2^r*i)))).1
  have v : ¬ GateCell h (r+n) (towerArg w r s + 243*(2^r*i)) :=
    fun t => a ⟨r+n,e.symm ▸ t⟩
  simp [bitMark,a,v]

theorem unpaid_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h w r n N : ℕ, 230 ≤ h →
      Real.sqrt ((n:ℝ)+1)*unpaidCount h w r N ≤ C*(4+r)*(N+2^n) := by
  obtain ⟨C,c,f⟩ := tower_gate_rate
  have p : 0 < C := by linarith
  refine ⟨C,c,fun h w r n N l => ?_⟩
  refine finite_chunks (k:=n) (f:=fun i => bitMark (¬EverPaid h (towerArg w r i)))
    (by positivity) (by positivity) (fun _ => (bit_bounds _).1) (fun s => ?_) N
  exact (mul_le_mul_of_nonneg_left (unpaid_block h w r n s)
    (Real.sqrt_nonneg _)).trans (f h _ r n l)

theorem eventual_gates (r : ℕ) (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h w : ℕ, 230 ≤ h → unpaidCount h w r N / N < ε := by
  obtain ⟨C,c,f⟩ := unpaid_rate
  have p : 0 < C := by linarith
  have t : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
      (g:=fun n : ℕ => (n:ℝ)+1) (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  obtain ⟨n,a⟩ := (t.eventually (eventually_gt_atTop (2*C*(4+r)/ε))).exists
  have q : 2*C*(4+r) < Real.sqrt ((n:ℝ)+1)*ε := (div_lt_iff₀ e).mp a
  filter_upwards [eventually_ge_atTop (2^n)] with N l h w hh
  have b : 0 < N := lt_of_lt_of_le (by positivity) l
  have v : (2:ℝ)^n ≤ N := by exact_mod_cast l
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg ((n:ℝ)+1))
  linarith only [f h w r n N hh,mul_lt_mul_of_pos_right q (by positivity : (0:ℝ) < N),
    mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ C*(4+r) by positivity)]

theorem density_gate (h w r : ℕ) (l : 230 ≤ h) :
    Tendsto (fun N => unpaidCount h w r N / N) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [eventual_gates r ε e] with N f
  have t : 0 ≤ unpaidCount h w r N := sum_nonneg fun _ _ => (bit_bounds _).1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact f h w l

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## Keep the dependence between certificates

Each index is read on the same initial w. There is no assumption
of independent trajectories. We use a union bound in one direction
and a single index in the other.
-/

noncomputable def hitAt (h w r n i j : ℕ) :=
  bitMark (PaidBy j (r+n) (towerMult h j*towerArg w r i))

lemma hits_index (l : 0 < j) (h w r n : ℕ) :
    (∑ i ∈ range (2^n), hitAt h w r n i j) / 2^n = 1-indexHoles h w r n j := by
  rw [← index_failure l,eq_sub_iff_add_eq,← add_div,← sum_add_distrib]
  have e (i : ℕ) : hitAt h w r n i j +
      bitMark (¬ PaidBy j (r+n) (towerMult h j*towerArg w r i)) = 1 := by
    unfold hitAt bitMark
    split <;> simp_all
  simp_rw [e]
  rw [sum_const,card_range,nsmul_eq_mul,mul_one]
  push_cast
  exact div_self (by positivity)

lemma one_index (a : j ∈ indices h) (w r n i : ℕ) :
    hitAt h w r n i j ≤ bitMark (HasHit h w r n i) := by
  unfold hitAt
  by_cases t : PaidBy j (r+n) (towerMult h j*towerArg w r i)
  · simp [bitMark,t,show HasHit h w r n i from ⟨j,a,t⟩]
  simpa [bitMark,t] using (bit_bounds (HasHit h w r n i)).1

lemma hit_union (h w r n i : ℕ) :
    bitMark (HasHit h w r n i) ≤ ∑ j ∈ indices h, hitAt h w r n i j := by
  have t (j : ℕ) (_ : j ∈ indices h) : 0 ≤ hitAt h w r n i j := (bit_bounds _).1
  by_cases e : HasHit h w r n i
  · obtain ⟨j,a,g⟩ := e
    refine le_trans ?_ (single_le_sum t a)
    simpa [hitAt,bitMark,g] using (bit_bounds (HasHit h w r n i)).2
  simpa [bitMark,e] using sum_nonneg t

theorem hit_upper (h w r n : ℕ) :
    hitRate h w r n ≤ ∑ j ∈ indices h, (1-indexHoles h w r n j) := by
  have v := sum_le_sum (s:=range (2^n)) fun i _ => hit_union h w r n i
  rw [sum_comm (s:=range (2^n)) (t:=indices h)] at v
  refine (div_le_div_of_nonneg_right v (show (0:ℝ) ≤ 2^n by positivity)).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun j t => hits_index ?_ h w r n
  have := mem_Icc.mp t
  omega

theorem hit_lower (a : j ∈ indices h) (w r n : ℕ) :
    1-indexHoles h w r n j ≤ hitRate h w r n := by
  have l := mem_Icc.mp a
  rw [← hits_index (by omega : 0 < j)]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => one_index a w r n i)) (by positivity)

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## A lower time scale for simultaneous coverage

At any fixed tower height, allowing every admissible index and
all earlier clocks still requires a quadratic number of extra bits
to cover half of a deep corner cell.
-/

theorem single_success (a : j ∈ indices h) (c : (3^(h+2)*w)%2^r = 1)
    (b : prefixPrice h + 2*m ≤ r) (n : ℕ) :
    ((m:ℝ)^2+n)*(1-indexHoles h w r n j) ≤ n := by
  obtain ⟨l,u⟩ := mem_Icc.mp a
  let s := pairAt j (towerMult h j*w) r
  have g : (m:ℝ) ≤ gapSize s :=
    Nat.cast_le.mpr (all_gaps l u c m b)
  have f := square_lower s n
  have r' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) g 2)
    (sub_nonneg.mpr (live_le n s))
  have o : Odd (towerMult h j*243) :=
    Odd.mul (Odd.pow (by decide : Odd 3)) (by decide)
  rw [indexHoles,uncovered_exact (by omega : 0 < j) o]
  change ((m:ℝ)^2+n)*(1-afterBits n pairLive s) ≤ n
  linarith only [f,r']

theorem all_success (c : (3^(h+2)*w)%2^r = 1)
    (b : prefixPrice h + 2*m ≤ r) (n : ℕ) :
    ((m:ℝ)^2+n)*hitRate h w r n ≤ ((h-1:ℕ):ℝ)*n := by
  have t := mul_le_mul_of_nonneg_left (hit_upper h w r n)
    (show (0:ℝ) ≤ (m:ℝ)^2+n by positivity)
  rw [mul_sum] at t
  refine t.trans ((sum_le_sum (fun j a => single_success a c b n)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,indices,Nat.card_Icc,show h+1+1-3=h-1 by omega]

theorem all_early (c : (3^(h+2)*w)%2^r = 1)
    (b : prefixPrice h + 2*m ≤ r) (q : 2*(h-1)*n < m^2+n) :
    hitRate h w r n < 1/2 := by
  have t : 2*((h-1:ℕ):ℝ)*n < (m:ℝ)^2+n := by exact_mod_cast q
  exact lt_of_mul_lt_mul_left
    (lt_of_le_of_lt (all_success c b n) (by linarith only [t])) (by positivity)

theorem all_late :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h w r n : ℕ, 230 ≤ h → C*(4+(r:ℝ))^2 ≤ n →
      1/2 ≤ hitRate h w r n := by
  obtain ⟨C,c,f⟩ := uncovered_rate
  refine ⟨(2*C)^2,by nlinarith,fun h w r n l a => ?_⟩
  have p : 3 ∈ indices h := mem_Icc.mpr ⟨le_rfl,by omega⟩
  refine le_trans ?_ (hit_lower p w r n)
  have v : 2*C*(4+r) ≤ Real.sqrt ((n:ℝ)+1) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    linarith only [a]
  have o : Odd (towerMult h 3*243) :=
    Odd.mul (Odd.pow (by decide : Odd 3)) (by decide)
  have u := f 3 (towerMult h 3*w) _ r n (by decide) o
  norm_num at u
  unfold indexHoles
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt ((n:ℝ)+1) by positivity)
  linarith only [u,v]

end CollatzConjecture.Ceiling.TowerGateRate

namespace CollatzConjecture.Ceiling.TowerGateRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N U h r w d a c : ℕ} {b : ℤ}

/-!
## A genuine progression in the tower

Every displayed member keeps the prescribed prefix and the
modulus 243 condition. The concrete instance illustrates why
one cannot replace the quadratic depth by a linear one.
-/

theorem in_corner (u : CornerMember h w m) (i : ℕ) :
    CornerMember h (towerArg w (5+2*m) i) m := by
  obtain ⟨o,g,c⟩ := u
  unfold CornerMember towerArg
  have t : 2^(5+2*m) = 2*2^(4+2*m) := by
    rw [← pow_succ',show 4+2*m+1=5+2*m by omega]
  constructor
  · rw [t,mul_assoc,mul_left_comm 243,Nat.add_mul_mod_self_left,o]
  constructor
  · rw [mul_add,mul_left_comm,Nat.add_mul_mod_self_left,g]
  rw [mul_add,← mul_assoc (3^(h+2)),mul_left_comm,Nat.add_mul_mod_self_left,c]

theorem genuine_corner (h r : ℕ) : ∃ w, CornerMember h w r ∧
    ∀ i, ∃ k, Odd (towerArg w (5+2*r) i) ∧ 2^h*towerArg w (5+2*r) i = 17 + 243*k := by
  obtain ⟨w,c⟩ := corner_members h r
  refine ⟨w,c,fun i => ?_⟩
  have u := in_corner c i
  exact ⟨_,Nat.odd_iff.mpr u.1,by
    rw [← u.2.1]
    exact (Nat.mod_add_div _ 243).symm⟩

theorem deep_example :
    ∃ w, CornerMember 230 w 153590 ∧
      hitRate 230 w 307185 20000000 ≤ 229/501 := by
  obtain ⟨w,g⟩ := corner_members 230 153590
  have f := g.2.2
  rw [show (5+2*153590:ℕ) = 307185 by decide] at f
  have u := all_success (r:=307185) (h:=230) (w:=w) f
    (by decide : prefixPrice 230 + 2*100000 ≤ 307185) 20000000
  refine ⟨w,g,?_⟩
  norm_num only [Nat.cast_ofNat,Nat.cast_sub (by decide : 1 ≤ 230),Nat.cast_one] at u
  linarith only [u]

end CollatzConjecture.Ceiling.TowerGateRate
