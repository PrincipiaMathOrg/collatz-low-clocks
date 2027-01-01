import Collatz.Community.Ledger.LateHighTrace
import Collatz.Community.Ledger.SquareRootHighLists
import Collatz.Community.Ledger.FiniteMarkerHistograms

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
Delayed high labels on the full two-residue window.
For equal ceiling and sample size K, compare with a short list constructed
at a finite horizon. The observation start may vary by path from an arbitrarily
slowly growing date to four times the integer binary logarithm.
The sum of squared high frequencies and twice the squared nonreference
entrance frequencies tends to the obstruction in the common-set law.
There is no bound here showing that this limit is zero.
-/

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


/-- The first listed site at an absolute date from 100*n through t, with zero for none. -/
noncomputable def orleansRead (A : Finset ℕ) (n t x : ℕ) :=
  if h : ∃ j ≤ t, 100*n ≤ j ∧ collatzStep^[j] x ∈ A
  then collatzStep^[Nat.find h] x else 0

/-- At most one site per low starting point. The search stops at a finite clock. -/
noncomputable def orleansKeep (A : Finset ℕ) (H L : ℕ) :=
  ((Icc 1 H).image (velluteRead A L)).filter (· ∈ A)

lemma orleans_size (A : Finset ℕ) (H L : ℕ) :
    (orleansKeep A H L).card ≤ H := by
  refine (card_filter_le ..).trans (card_image_le.trans ?_)
  rw [Nat.card_Icc]
  omega

lemma orleans_sub (A : Finset ℕ) (H L : ℕ) : orleansKeep A H L ⊆ A :=
  fun _ h => (mem_filter.mp h).2

lemma orleans_mark (p : VelluteFirst A x i z) (v : i ≤ L) (u : x ∈ Icc 1 H) :
    z ∈ orleansKeep A H L :=
  mem_filter.mpr ⟨mem_image.mpr ⟨x,u,vellute_eq p v⟩,p.2.1⟩

lemma orleans_transfer (p : BaracanTrace K n H x i) (a : ∀ z ∈ A, K < z)
    (u : j ≤ L) (d : 100*n ≤ j) (r : collatzStep^[j] x ∈ A)
    (q : ∀ s < j, 100*n ≤ s → collatzStep^[s] x ∉ A)
    (h : 1 ≤ x) : collatzStep^[j] x ∈ orleansKeep A H L := by
  have v := (p.2.2 j (by have := a _ r;omega)).mp d
  refine orleans_mark (x:=collatzStep^[i] x) (i:=j-i) ?_ (by omega)
    (mem_Icc.mpr ⟨iterate_collatzStep_pos h i,p.1⟩)
  refine ⟨by rw [← Function.iterate_add_apply,Nat.sub_add_cancel v],r,?_⟩
  intro s l f
  rw [← Function.iterate_add_apply] at f
  exact q (s+i) (by omega) ((p.2.2 _ (by have := a _ f;omega)).mpr (Nat.le_add_left ..)) f

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


def OrleansEarly (H : ℕ) (B : Finset ℕ) (x : ℕ) :=
  ∃ z ∈ B, CalamancoHit H z x

lemma orleans_no_early {B : Finset ℕ} (p : BaracanTrace K n H x i) (a : ∀ z ∈ B, K < z)
    (b : ¬OrleansEarly H B x) (q : s < 100*n) : collatzStep^[s] x ∉ B := by
  intro r
  have v : s < i := lt_of_not_ge fun f => q.not_ge
    ((p.2.2 _ (by have := a _ r;omega)).mpr f)
  exact b ⟨_,r,s,rfl,fun _ e => p.2.1 _ (e.trans_lt v)⟩

lemma orleans_read {B : Finset ℕ} (p : BaracanTrace K n H x i) (a : ∀ z ∈ A, K < z)
    (b : ¬OrleansEarly H B x) (l : t ≤ L) (u : 1 ≤ x)
    (g : orleansKeep A H L ⊆ B) (h : B ⊆ A) :
    orleansRead A n t x = velluteRead B t x := by
  have f (j : ℕ) (w : collatzStep^[j] x ∈ B) : 100*n ≤ j :=
    le_of_not_gt fun q => orleans_no_early p (fun z hz => a z (h hz)) b q w
  unfold orleansRead
  split_ifs with r
  · obtain ⟨v,d,e⟩ := Nat.find_spec r
    have q (s) (k : s < Nat.find r) (z : 100*n ≤ s) : collatzStep^[s] x ∉ A :=
      fun w => Nat.find_min r k ⟨k.le.trans v,z,w⟩
    exact (vellute_eq (A:=B) (x:=x) (i:=Nat.find r) ⟨rfl,
      g (orleans_transfer p a (v.trans l) d e q u),
      fun s k w => q s k (f s w) (h w)⟩ v).symm
  · have m : ¬∃ j ≤ t, collatzStep^[j] x ∈ B := by
      rintro ⟨j,q,w⟩
      exact r ⟨j,q,f j w,h w⟩
    rw [velluteRead,dite_eq_right m]

noncomputable def orleansExtra (K H : ℕ) (B : Finset ℕ) :=
  (carbasineGood K H).filter (OrleansEarly H B)

lemma orleans_extra :
    ∃ B : ℝ, 0 < B ∧ ∀ {K H n : ℕ} {A : Finset ℕ},
      2^(50*n) ≤ K → A.card ≤ 2^(20*n) → (∀ z ∈ A, K < z) →
      ((orleansExtra K H A).card:ℝ) ≤ B*K/2^(15*n) := by
  obtain ⟨B,b,v⟩ := calamanco_scores
  refine ⟨B,b,?_⟩
  intro K H n A h g a
  have k : 0 < K := lt_of_lt_of_le (by positivity) h
  have d (x) (hx : x ∈ orleansExtra K H A) : ∃ z ∈ A, CalamancoHit H z x :=
    (mem_filter.mp hx).2
  have f := verel_union (a:=fun _ => (1:ℝ)) (fun _ => by norm_num) d
  simp only [sum_const,nsmul_eq_mul,mul_one] at f
  refine f.trans (le_trans ?_ (le_trans (v (N:=K) (H:=H) k a) ?_))
  · exact sum_le_sum fun z _ => Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (filter_subset ..)))
  have w : Real.sqrt (A.card/(K:ℝ)) ≤ 1/2^(15*n) := by
    rw [Real.sqrt_le_iff,div_pow,one_pow,← pow_mul,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine ⟨by positivity,?_⟩
    have m := (Nat.mul_le_mul_right (2^(15*n*2)) g).trans_eq
      (by rw [← pow_add,show 20*n+15*n*2=50*n by omega] : 2^(20*n)*2^(15*n*2)=2^(50*n))
    exact_mod_cast m.trans h
  exact (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ B*K)).trans_eq (by ring)

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


noncomputable def orleansLoss (K n L : ℕ) (A : Finset ℕ) :=
  valoisLoss K (2^(20*n)) n ∪
    orleansExtra K (2^(20*n)) (orleansKeep A (2^(20*n)) L)

lemma orleans_box (p : 6 ≤ n) (k : 2^(50*n) ≤ K) (h : ∀ z ∈ A, K < z)
    (u : x ∈ Icc 1 K) (r : x ∉ orleansLoss K n L A) (v : t ≤ L) :
    orleansRead A n t x = velluteRead (orleansKeep A (2^(20*n)) L) t x := by
  have a : 2000000 ≤ 2^(20*n) := (show 2000000 ≤ 2^21 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨b,e⟩ := not_or.mp (mt mem_union.mpr r)
  have f := valois_good u b
  obtain ⟨i,_,j⟩ := baracan_trace p k a f le_rfl le_rfl
  refine orleans_read j h ?_ v (mem_Icc.mp u).1 (Subset.refl _) (orleans_sub ..)
  intro w
  exact e (mem_filter.mpr ⟨mem_sdiff.mpr ⟨u,fun l => f.2.1 (mem_filter.mp l).2⟩,w⟩)

theorem orleans_loss :
    ∃ B : ℝ, 0 < B ∧ ∀ {K n L : ℕ} {A : Finset ℕ}, 2^(50*n) ≤ K →
      (∀ z ∈ A, K < z) → ((orleansLoss K n L A).card:ℝ) ≤ B*K/2^n := by
  obtain ⟨D,a,h⟩ := valois_loss
  obtain ⟨F,b,v⟩ := orleans_extra
  refine ⟨D+F,by positivity,?_⟩
  intro K n L A k p
  have u := h (H:=2^(20*n)) ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 30*n ≤ 50*n)).trans k) le_rfl le_rfl
  have r := v (H:=2^(20*n)) k (orleans_size A _ L) (fun z hz => p z (orleans_sub _ _ _ hz))
  have g : (F:ℝ)*K/2^(15*n) ≤ F*K/2^n :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  unfold orleansLoss
  refine le_trans ?_ ((add_le_add u (r.trans g)).trans_eq (by ring))
  exact_mod_cast card_union_le _ _

/-- Arbitrary finite high sets. A single time-independent exclusion for all clocks up to L. -/
theorem orleans_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ {K n L : ℕ} {A : Finset ℕ}, 6 ≤ n → 2^(50*n) ≤ K →
      (∀ z ∈ A, K < z) → ∃ E : Finset ℕ, (E.card:ℝ) ≤ B*K/2^n ∧
        ∀ x ∈ Icc 1 K, x ∉ E → ∀ t ≤ L, orleansRead A n t x =
          velluteRead (orleansKeep A (2^(20*n)) L) t x := by
  obtain ⟨B,b,r⟩ := orleans_loss
  exact ⟨B,b,fun p k h => ⟨_,r k h,fun _ u e _ v => orleans_box p k h u e v⟩⟩

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


def orleansIndex (K : ℕ) := Nat.log 2 K / 50
def orleansHeight (K : ℕ) := 2^(20*orleansIndex K)

lemma orleans_index (g : 0 < K) : 2^(50*orleansIndex K) ≤ K :=
  le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 50*orleansIndex K ≤ Nat.log 2 K by unfold orleansIndex;omega))
    (Nat.pow_log_le_self _ g.ne')

lemma orleans_grow : Tendsto orleansIndex atTop atTop := by
  refine tendsto_atTop.2 fun D => ?_
  refine (eventually_ge_atTop (2^(50*D))).mono fun K h => ?_
  have p := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (show K ≠ 0 from (lt_of_lt_of_le (by positivity) h).ne')).mpr h
  unfold orleansIndex
  omega

lemma orleans_seeds : VelluteSeeds orleansHeight := by
  have t : Tendsto orleansHeight atTop atTop := by
    refine tendsto_atTop.2 fun D =>
      (orleans_grow.eventually (eventually_ge_atTop D)).mono fun K h => ?_
    exact (Nat.lt_two_pow_self (n:=D)).le.trans (Nat.pow_le_pow_right
      (by decide) (by omega : D ≤ 20*orleansIndex K))
  refine ⟨t,fun D => ?_⟩
  filter_upwards [t.eventually (eventually_ge_atTop D),eventually_ge_atTop 1] with K h g
  refine le_trans (Nat.mul_le_mul_left _ h) ?_
  unfold orleansHeight
  rw [← pow_add]
  exact le_trans (Nat.pow_le_pow_right (by decide)
    (by omega : 20*orleansIndex K+20*orleansIndex K ≤ 50*orleansIndex K)) (orleans_index g)

def OrleansDense (A : ℕ → Finset ℕ) :=
  (∀ᶠ K : ℕ in atTop, ∀ z ∈ A K, K < z) ∧
  ∀ x, ¬Bounded x → ∀ᶠ K : ℕ in atTop, ∃ i ≤ 2*K, collatzStep^[i] x ∈ A K

lemma orleans_lists {U : ℕ → Finset ℕ} (a : OrleansDense U)
    {f : ℕ → ℕ} (v : ∀ᶠ K : ℕ in atTop, 2*K ≤ f K) :
    VelluteLists (fun K => orleansKeep (U K) (orleansHeight K) (f K)) := by
  refine ⟨⟨a.1.mono fun K h z hz => h z (orleans_sub _ _ _ hz),?_⟩,?_⟩
  · intro D
    exact (orleans_seeds.2 D).mono fun K h =>
      (Nat.mul_le_mul_right _ (orleans_size ..)).trans h
  intro x r
  filter_upwards [a.2 x r,orleans_seeds.1.eventually (eventually_ge_atTop x),v] with K h q p
  obtain ⟨i,u,z,w⟩ := vellute_first h
  exact ⟨i,u,w.1.symm ▸ orleans_mark w (u.trans p) (mem_Icc.mpr ⟨vellute_pos r,q⟩)⟩

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


noncomputable def orleansWindow (K : ℕ) :=
  (Ioc K (flanneletteTop K)).filter FinetteClass

lemma orleans_member : z ∈ orleansWindow K ↔
    K < z ∧ z ≤ flanneletteTop K ∧ FinetteClass z := by
  simp only [orleansWindow,mem_filter,mem_Ioc]
  tauto

lemma orleans_dense : OrleansDense orleansWindow := by
  refine ⟨Eventually.of_forall fun _ _ h => (orleans_member.mp h).1,?_⟩
  intro x v
  refine ((vellute_lists vellute_sqrt).2 x v).mono fun K h => ?_
  obtain ⟨i,p,q⟩ := h
  exact ⟨i,p,orleans_member.mpr (vellute_site q)⟩

lemma OrleansDense.widen {U V : ℕ → Finset ℕ} (a : OrleansDense U)
    (b : ∀ᶠ K : ℕ in atTop, ∀ z ∈ V K, K < z)
    (h : ∀ᶠ K : ℕ in atTop, U K ⊆ V K) : OrleansDense V := by
  refine ⟨b,fun x v => ?_⟩
  filter_upwards [a.2 x v,h] with K g f
  obtain ⟨i,m,e⟩ := g
  exact ⟨i,m,f e⟩

lemma orleans_distance (C : ℝ) :
    Tendsto (fun K => C/(2:ℝ)^orleansIndex K) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp orleans_grow)

/-- The finite list for comparison is computed only to the same observation horizon. -/
theorem orleans_event {U : ℕ → Finset ℕ} (a : OrleansDense U) (v : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ L : ℕ, ∃ E : Finset ℕ, (E.card:ℝ) ≤ ε*K ∧
      ∀ x ∈ Icc 1 K, x ∉ E → ∀ t ≤ L, orleansRead (U K) (orleansIndex K) t x =
        velluteRead (orleansKeep (U K) (orleansHeight K) L) t x := by
  obtain ⟨B,_,h⟩ := orleans_uniform
  filter_upwards [a.1,(orleans_distance B).eventually (gt_mem_nhds v),
    orleans_grow.eventually (eventually_ge_atTop 6),eventually_ge_atTop 1] with K g q p t
  intro L
  obtain ⟨E,r,w⟩ := h (L:=L) p (orleans_index t) g
  refine ⟨E,r.trans ?_,w⟩
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt q) (by positivity)

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


noncomputable def orleansRepeat (A : Finset ℕ) (n t x : ℕ) :=
  if h : orleansRead A n t x = 0 ∧ ∃ z, TobineTag t x z
  then Nat.find h.2 else 0

noncomputable def orleansScore (A : Finset ℕ) (n K : ℕ) (f : ℕ → ℕ) :=
  tobineSquares K (fun x => orleansRead A n (f x) x) +
  2*tobineSquares K (fun x => orleansRepeat A n (f x) x)

lemma orleans_repeat (p : orleansRead A n t x = velluteRead G t x) :
    orleansRepeat A n t x = tobineCode G t x := by
  unfold orleansRepeat tobineCode
  simp only [p]

lemma orleans_flag {P Q : Prop} (d : x ∉ S → y ∉ S → (P ↔ Q)) :
    |flag P - flag Q| ≤ flag (x ∈ S) + flag (y ∈ S) := by
  by_cases a : x ∈ S
  · rw [flag_yes a]
    unfold flag
    split_ifs <;> norm_num
  rw [flag_no a,zero_add]
  by_cases b : y ∈ S
  · rw [flag_yes b]
    unfold flag
    split_ifs <;> norm_num
  simp [d a b,flag_no b]

lemma orleans_count (S : Finset ℕ) (K : ℕ) :
    (∑ x ∈ Icc 1 K, flag (x ∈ S)) ≤ S.card := by
  have p (x : ℕ) : flag (x ∈ S) = (if x ∈ S then (1:ℝ) else 0) := by
    by_cases h : x ∈ S
    · rw [flag_yes h,ite_eq_left h]
    rw [flag_no h,ite_eq_right h]
  simp only [p,sum_boole]
  exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)

lemma orleans_squares (p : 0 < K) {f g : ℕ → ℕ}
    (h : ∀ x ∈ Icc 1 K, x ∉ S → f x = g x) :
    |tobineSquares K f - tobineSquares K g| ≤ 2*S.card/K := by
  have k : 0 < (K:ℝ) := by exact_mod_cast p
  rw [← tobine_squares,← tobine_squares,lawnMean,lawnMean,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (K:ℝ)*K),div_le_div_iff₀ (by positivity) (by positivity),
    ← sum_sub_distrib]
  have z : (∑ x ∈ Icc 1 K, ∑ y ∈ Icc 1 K,
      (flag (x ∈ S)+flag (y ∈ S))) ≤ 2*S.card*K := by
    simp only [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,← mul_sum]
    have q := mul_le_mul_of_nonneg_left (orleans_count S K) k.le
    linarith only [q]
  refine le_trans (b:=(2:ℝ)*S.card*K*K) (mul_le_mul_of_nonneg_right ?_ k.le) (by rw [mul_assoc (2*(S.card:ℝ))])
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ z)
  refine sum_le_sum fun x hx => ?_
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y hy => orleans_flag ?_)
  intro r v
  rw [h x hx r,h y hy v]

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


lemma orleans_score (k : 0 < K) (f : ℕ → ℕ)
    (h : ∀ x ∈ Icc 1 K, x ∉ S → orleansRead A n (f x) x = velluteRead G (f x) x) :
    |orleansScore A n K f - tobineHistogram G K f| ≤ 6*S.card/K := by
  have v := orleans_squares (S:=S) k (f:=fun x => orleansRead A n (f x) x)
    (g:=fun x => velluteRead G (f x) x) h
  have u := orleans_squares (S:=S) k (f:=fun x => orleansRepeat A n (f x) x)
    (g:=fun x => tobineCode G (f x) x) (fun x hx d => orleans_repeat (h x hx d))
  unfold orleansScore tobineHistogram
  rw [add_sub_add_comm,← mul_sub]
  refine le_trans (abs_add_le ..) ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add v (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    (by ring)

theorem orleans_power :
    ∃ B : ℝ, 0 < B ∧ ∀ {K n L : ℕ} {A : Finset ℕ}, 6 ≤ n → 2^(50*n) ≤ K →
      (∀ z ∈ A, K < z) → ∀ f : ℕ → ℕ, (∀ x ∈ Icc 1 K, f x ≤ L) →
      |orleansScore A n K f - tobineHistogram (orleansKeep A (2^(20*n)) L) K f| ≤ B/2^n := by
  obtain ⟨B,b,r⟩ := orleans_uniform
  refine ⟨6*B,by positivity,?_⟩
  intro K n L A p k u f l
  obtain ⟨S,h,v⟩ := r (L:=L) p k u
  have g : 0 < K := lt_of_lt_of_le (by positivity) k
  refine le_trans (orleans_score (S:=S) g f (fun x hx d => v x hx d _ (l x hx))) ?_
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 6)) (by positivity : 0 ≤ (K:ℝ))).trans_eq
    (by field_simp)

variable {μ : (Set ℕ → Prop) → ℝ}

/-- The list may have full density, and each path can have its own finite end date. -/
theorem orleans_limit (h : CommonLaw μ) {U : ℕ → Finset ℕ} (a : OrleansDense U)
    (t : ℕ → ℕ → ℕ) (u : ∀ᶠ K : ℕ in atTop, ∀ x, VelluteClock K K ≤ t K x) :
    Tendsto (fun K => orleansScore (U K) (orleansIndex K) K (t K)) atTop (𝓝 (obstruction μ)) := by
  let L K := 2*K + (Icc 1 K).sup (t K)
  have f (K x : ℕ) (hx : x ∈ Icc 1 K) : t K x ≤ L K :=
    (le_sup (f:=t K) hx).trans (Nat.le_add_left ..)
  have p := orleans_lists (f:=L) a (Eventually.of_forall fun _ => Nat.le_add_right ..)
  have v := tobine_histogram h p tendsto_id t u
  obtain ⟨B,_,g⟩ := orleans_power
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  have w := Metric.tendsto_nhds.mp v (ε/2) (half_pos e)
  filter_upwards [w,a.1,(orleans_distance B).eventually (gt_mem_nhds (half_pos e)),
    orleans_grow.eventually (eventually_ge_atTop 6),eventually_ge_atTop 1] with K r b j n k
  have z := g n (orleans_index k) b (t K) (f K)
  rw [Real.dist_eq] at r ⊢
  exact lt_of_le_of_lt (abs_sub_le _ _ _) ((add_lt_add (z.trans_lt j) r).trans_eq (by ring))

theorem orleans_test (h : CommonLaw μ) :
    Tendsto (fun K => orleansScore (orleansWindow K) (orleansIndex K) K
      (fun _ => VelluteClock K K)) atTop (𝓝 (obstruction μ)) :=
  orleans_limit h orleans_dense (fun K _ => VelluteClock K K) (Eventually.of_forall fun _ _ => le_rfl)

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


/-- Bound all ordinary dates through 2*m from a small landing. -/
lemma cassimere_growth (p : 18*(3/2:ℝ)^m*2^(20*n) ≤ K) (h : x ≤ 2^(20*n))
    (d : t ≤ 2*m) : 2*collatzStep^[t] x ≤ K := by
  have u := baracan_double d x
  have e : (x:ℝ)+2 ≤ 3*(2:ℝ)^(20*n) := by
    have q : (x:ℝ) ≤ 2^(20*n) := by exact_mod_cast h
    linarith only [q,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=20*n)]
  have w := mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ (3/2:ℝ)^m)
  have g : (2:ℝ)*collatzStep^[t] x ≤ K := by linarith only [u,w,p]
  exact_mod_cast g

lemma cassimere_log (p : 6 ≤ n) (k : 2^(50*n) ≤ K) :
    18*(3/2:ℝ)^(Nat.log 2 K)*2^(20*n) ≤ K := by
  have u : 0 < K := lt_of_lt_of_le (by positivity) k
  have f := (Nat.le_log_iff_pow_le (by decide : 1 < 2) u.ne').mpr k
  have h : (2:ℝ)^(Nat.log 2 K) ≤ K := by exact_mod_cast Nat.pow_log_le_self 2 u.ne'
  refine le_trans ?_ h
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le f
  rw [e,pow_add,pow_add]
  have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num : (3/2:ℝ) ≤ 2) j
  exact le_trans (le_of_eq (by ring)) (mul_le_mul (baracan_degree p) v (by positivity) (by positivity))

/-- One exclusion controls the complete interval, including both endpoints. -/
lemma cassimere_gap (h : BaracanTrace K n H x i) (r : H ≤ 2^(20*n))
    (p : 18*(3/2:ℝ)^m*2^(20*n) ≤ K) (u : 100*n ≤ t)
    (v : t ≤ i + 2*m) : 2*collatzStep^[t] x ≤ K := by
  by_contra! e
  have a := (h.2.2 t e).mp u
  have z := cassimere_growth p (h.1.trans r) (by omega : t-i ≤ 2*m)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel a] at z
  exact e.not_ge z

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


/-- The start date and end date are absolute ordinary times, both inclusive. -/
noncomputable def cassimereRead (A : Finset ℕ) (d t x : ℕ) :=
  if h : ∃ j ≤ t, d ≤ j ∧ collatzStep^[j] x ∈ A
  then collatzStep^[Nat.find h] x else 0

lemma cassimere_eq (a : ∀ z ∈ A, K < 2*z) (g : ∀ j, 100*n ≤ j → j ≤ M → 2*collatzStep^[j] x ≤ K)
    (u : 100*n ≤ d) (v : d ≤ M) (l : n ≤ k) (p : 100*k ≤ M) (t : ℕ) :
    cassimereRead A d t x = orleansRead A k t x := by
  have b (j) (q : 100*n ≤ j) (r : collatzStep^[j] x ∈ A) : M < j :=
    lt_of_not_ge fun f => (a _ r).not_ge (g _ q f)
  have f (j : ℕ) : (j ≤ t ∧ d ≤ j ∧ collatzStep^[j] x ∈ A) ↔
      (j ≤ t ∧ 100*k ≤ j ∧ collatzStep^[j] x ∈ A) := by
    constructor
    · rintro ⟨h,s,e⟩
      exact ⟨h,p.trans (b j (u.trans s) e).le,e⟩
    · rintro ⟨h,s,e⟩
      exact ⟨h,v.trans (b j (by omega) e).le,e⟩
  have h := exists_congr f
  unfold cassimereRead orleansRead
  split_ifs with c w e
  · have z : Nat.find c = Nat.find w :=
      le_antisymm (Nat.find_min' c ((f _).mpr (Nat.find_spec w)))
        (Nat.find_min' w ((f _).mp (Nat.find_spec c)))
    rw [z]
  · exact (w (h.mp c)).elim
  · exact (c (h.mpr e)).elim
  · rfl

lemma cassimere_read (p : 6 ≤ n) (k : 2^(50*n) ≤ K) (u : 100*n ≤ d)
    (v : d ≤ 2*Nat.log 2 K) (a : ∀ z ∈ A, K < 2*z)
    (h : x ∈ Icc 1 K) (e : x ∉ valoisLoss K (2^(20*n)) n) (t : ℕ) :
    cassimereRead A d t x = orleansRead A (orleansIndex K) t x := by
  have q : 2000000 ≤ 2^(20*n) := (show 2000000 ≤ 2^21 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨i,_,r⟩ := baracan_trace p k q (valois_good h e) le_rfl le_rfl
  refine cassimere_eq a (fun j b l => cassimere_gap r le_rfl (cassimere_log p k) b
    (l.trans (Nat.le_add_left ..))) u v ?_ ?_ t <;> unfold orleansIndex <;> omega

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


noncomputable def cassimereRepeat (A : Finset ℕ) (d t x : ℕ) :=
  if h : cassimereRead A d t x = 0 ∧ ∃ z, TobineTag t x z
  then Nat.find h.2 else 0

noncomputable def cassimereScore (A : Finset ℕ) (K : ℕ) (d f : ℕ → ℕ) :=
  tobineSquares K (fun x => cassimereRead A (d x) (f x) x) +
  2*tobineSquares K (fun x => cassimereRepeat A (d x) (f x) x)

lemma cassimere_repeat (p : cassimereRead A d t x = orleansRead A n t x) :
    cassimereRepeat A d t x = orleansRepeat A n t x := by
  unfold cassimereRepeat orleansRepeat
  simp only [p]

lemma cassimere_score (k : 0 < K) (d f : ℕ → ℕ)
    (h : ∀ x ∈ Icc 1 K, x ∉ S → cassimereRead A (d x) (f x) x = orleansRead A n (f x) x) :
    |cassimereScore A K d f - orleansScore A n K f| ≤ 6*S.card/K := by
  have v := orleans_squares (S:=S) k (f:=fun x => cassimereRead A (d x) (f x) x)
    (g:=fun x => orleansRead A n (f x) x) h
  have u := orleans_squares (S:=S) k (f:=fun x => cassimereRepeat A (d x) (f x) x)
    (g:=fun x => orleansRepeat A n (f x) x) (fun x hx z => cassimere_repeat (h x hx z))
  unfold cassimereScore orleansScore
  rw [add_sub_add_comm,← mul_sub]
  refine le_trans (abs_add_le ..) ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add v (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    (by ring)

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


/-- A longer delay may use the time to the first small visit on this very path. -/
def CassimereDelay (n m d x : ℕ) :=
  100*n ≤ d ∧ ∀ j, j+2*m < d → 2^(20*n) < collatzStep^[j] x

lemma cassimere_delay (p : 6 ≤ n) (k : 2^(50*n) ≤ K) (l : Nat.log 2 K ≤ m)
    (g : 18*(3/2:ℝ)^m*2^(20*n) ≤ K) (b : CassimereDelay n m d x)
    (a : ∀ z ∈ A, K < 2*z) (h : x ∈ Icc 1 K) (e : x ∉ valoisLoss K (2^(20*n)) n)
    (t : ℕ) : cassimereRead A d t x = orleansRead A (orleansIndex K) t x := by
  have q : 2000000 ≤ 2^(20*n) := (show 2000000 ≤ 2^21 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨i,_,r⟩ := baracan_trace p k q (valois_good h e) le_rfl le_rfl
  have u : d ≤ i+2*m := le_of_not_gt fun f => (b.2 i f).not_ge r.1
  have v := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (show K ≠ 0 from (lt_of_lt_of_le (by positivity) k).ne')).mpr k
  refine cassimere_eq a (fun j s w => cassimere_gap r le_rfl g s w) b.1 u ?_ ?_ t <;>
    unfold orleansIndex <;> omega

theorem cassimere_error :
    ∃ B : ℝ, 0 < B ∧ ∀ {K n m : ℕ} {A S : Finset ℕ}, 6 ≤ n → 2^(50*n) ≤ K →
      Nat.log 2 K ≤ m → 18*(3/2:ℝ)^m*2^(20*n) ≤ K → (∀ z ∈ A, K < 2*z) →
      ∀ d f : ℕ → ℕ, (∀ x ∈ Icc 1 K, x ∉ S → CassimereDelay n m (d x) x) →
      |cassimereScore A K d f - orleansScore A (orleansIndex K) K f| ≤ B/2^n + 6*S.card/K := by
  obtain ⟨B,b,r⟩ := valois_loss
  refine ⟨6*B,by positivity,?_⟩
  intro K n m A S p k l g a d f h
  have j : 0 < K := lt_of_lt_of_le (by positivity) k
  have t := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 30*n ≤ 50*n)).trans k
  have z := r (H:=2^(20*n)) t le_rfl le_rfl
  let E := valoisLoss K (2^(20*n)) n
  refine le_trans (cassimere_score (S:=E ∪ S) j d f ?_) ?_
  · intro x hx c
    obtain ⟨u,v⟩ := not_or.mp (mt mem_union.mpr c)
    exact cassimere_delay p k l g (h x hx v) a hx u _
  · have w : ((E ∪ S).card:ℝ) ≤ B*K/2^n + S.card :=
      (show ((E ∪ S).card:ℝ) ≤ E.card + (S.card:ℝ) by exact_mod_cast card_union_le E S).trans
        (add_le_add_left z _)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 6)) (by positivity : 0 ≤ (K:ℝ))).trans_eq
      (by field_simp)

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


def CassimereRule (d : ℕ → ℕ → ℕ) :=
  ∀ n : ℕ, 6 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ K : ℕ in atTop, ∃ (m : ℕ) (S : Finset ℕ), Nat.log 2 K ≤ m ∧
      18*(3/2:ℝ)^m*2^(20*n) ≤ K ∧ (S.card:ℝ) ≤ ε*K ∧
      ∀ x ∈ Icc 1 K, x ∉ S → CassimereDelay n m (d K x) x

variable {μ : (Set ℕ → Prop) → ℝ}

/-- The clock may be chosen separately on each path. The observation end can also vary. -/
theorem cassimere_limit (h : CommonLaw μ) {U : ℕ → Finset ℕ} (a : OrleansDense U)
    {d : ℕ → ℕ → ℕ} (r : CassimereRule d)
    (t : ℕ → ℕ → ℕ) (u : ∀ᶠ K : ℕ in atTop, ∀ x, VelluteClock K K ≤ t K x) :
    Tendsto (fun K => cassimereScore (U K) K (d K) (t K)) atTop (𝓝 (obstruction μ)) := by
  obtain ⟨B,_,g⟩ := cassimere_error
  have v := orleans_limit h a t u
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  have w := Metric.tendsto_nhds.mp v (ε/3) (by positivity)
  have f : Tendsto (fun n : ℕ => B/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  obtain ⟨n,b,q⟩ := ((eventually_ge_atTop 6).and
    (f.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)))).exists
  change B/2^n < ε/3 at q
  filter_upwards [w,a.1,r n b (ε/18) (by positivity),eventually_ge_atTop (2^(50*n))]
    with K j l c k
  obtain ⟨m,S,p,z,y,o⟩ := c
  have i := g (A:=U K) b k p z (fun x hx => by have := l x hx;omega) (d K) (t K) o
  have s : 0 < K := lt_of_lt_of_le (by positivity) k
  have t' : 6*(S.card:ℝ)/K ≤ ε/3 := by
    rw [div_le_iff₀ (by positivity : 0 < (K:ℝ))]
    linarith only [y]
  rw [Real.dist_eq] at j ⊢
  refine lt_of_le_of_lt (abs_sub_le _ (orleansScore (U K) (orleansIndex K) K (t K)) _) ?_
  linarith only [i,t',j,q]

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


lemma cassimere_half (x i : ℕ) : x ≤ 2^i*collatzStep^[i] x := by
  induction i generalizing x with
  | zero => simp
  | succ i e =>
    have a : x ≤ 2*collatzStep x := by
      rw [collatzStep]
      split
      · rename_i f
        have := Nat.even_iff.mp f
        omega
      omega
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply]
    exact a.trans (Nat.mul_le_mul_left _ (e _))

set_option exponentiation.threshold 800 in
lemma cassimere_block (a : 1 ≤ n) (b : 80*n ≤ q) :
    18*(3/2:ℝ)^(8*q)*2^(20*n) ≤ 2^(5*q) := by
  have p := pow_le_pow_left₀ (by norm_num)
    (show (18:ℝ)*(3/2)^(8*80)*2^20 ≤ 2^(5*80) by norm_num) n
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_assoc 8,Nat.mul_assoc 5] at p
  have r : 18*(3/2:ℝ)^(8*(80*n))*2^(20*n) ≤ 2^(5*(80*n)) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) (by omega : n ≠ 0)) (by positivity)) (by positivity)) p
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [Nat.mul_add,Nat.mul_add,pow_add,pow_add]
  have v := pow_le_pow_left₀ (by norm_num) (by norm_num : (3/2:ℝ)^8 ≤ 2^5) j
  rw [← pow_mul,← pow_mul] at v
  exact le_trans (le_of_eq (by ring)) (mul_le_mul r v (by positivity) (by positivity))

lemma cassimere_four (p : 6 ≤ n) (l : 400*n ≤ Nat.log 2 K) (u : 100*n ≤ d)
    (v : d ≤ 4*Nat.log 2 K) (b : K/2^n < x) :
    CassimereDelay n (8*(Nat.log 2 K/5)) d x := by
  refine ⟨u,?_⟩
  intro j w
  by_contra! h
  have z : x ≤ K/2^n := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    refine le_trans (Nat.mul_le_mul_right _ ((cassimere_half x j).trans
      (Nat.mul_le_mul_left _ h))) ?_
    rw [← pow_add,← pow_add]
    have k : K ≠ 0 := by intro e;rw [e,Nat.log_zero_right] at l;omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : j+20*n+n ≤ Nat.log 2 K)).trans (Nat.pow_log_le_self _ k)
  exact b.not_ge z

end CollatzConjecture.Ceiling.DelayedWindowLabels

namespace CollatzConjecture.Ceiling.DelayedWindowLabels
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes LateHighTrace SquareRootHighLists ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow RayAccounting BulkComponentLaw TwoClassSampleMarkers FiniteMarkerHistograms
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


/-- The lower end may grow arbitrarily slowly. The upper end is four binary lengths. -/
theorem cassimere_rule {d : ℕ → ℕ → ℕ}
    (h : ∀ r : ℕ, ∀ᶠ K : ℕ in atTop, ∀ x ∈ Icc 1 K, r ≤ d K x ∧ d K x ≤ 4*Nat.log 2 K) :
    CassimereRule d := by
  intro n p ε e
  have f : Tendsto (fun j : ℕ => 1/(2:ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  obtain ⟨j,o,q⟩ := ((eventually_ge_atTop n).and (f.eventually (gt_mem_nhds e))).exists
  change 1/2^j < ε at q
  filter_upwards [h (100*j),eventually_ge_atTop (2^(400*j))] with K v k
  have u : 0 < K := lt_of_lt_of_le (by positivity) k
  have l := (Nat.le_log_iff_pow_le (by decide : 1 < 2) u.ne').mpr k
  refine ⟨8*(Nat.log 2 K/5),Icc 1 (K/2^j),by omega,?_,?_,?_⟩
  · have g := cassimere_block (by omega : 1 ≤ n) (by omega : 80*n ≤ Nat.log 2 K/5)
    refine g.trans ?_
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 5*(Nat.log 2 K/5) ≤ Nat.log 2 K)).trans (Nat.pow_log_le_self _ u.ne')
  · rw [Nat.card_Icc,Nat.add_sub_cancel]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right q.le (Nat.cast_nonneg K))
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity : 0 < (2:ℝ)^j)]
    exact_mod_cast Nat.div_mul_le_self K (2^j)
  · intro x hx b
    have r := lt_of_not_ge fun z => b (mem_Icc.mpr ⟨(mem_Icc.mp hx).1,z⟩)
    have a := cassimere_four (p.trans o) l (v x hx).1 (v x hx).2 r
    exact ⟨by have := a.1;omega,fun i w => lt_of_le_of_lt (Nat.pow_le_pow_right
      (by decide : 0 < 2) (by omega : 20*n ≤ 20*j)) (a.2 i w)⟩

variable {μ : (Set ℕ → Prop) → ℝ}

theorem cassimere_test (h : CommonLaw μ) :
    Tendsto (fun K => cassimereScore (orleansWindow K) K (fun _ => 2*Nat.log 2 K)
      (fun _ => VelluteClock K K)) atTop (𝓝 (obstruction μ)) := by
  refine cassimere_limit h orleans_dense (cassimere_rule ?_) (fun K _ => VelluteClock K K)
    (Eventually.of_forall fun _ _ => le_rfl)
  intro r
  filter_upwards [orleans_grow.eventually (eventually_ge_atTop r)] with K k
  intro x _
  unfold orleansIndex at k
  omega

end CollatzConjecture.Ceiling.DelayedWindowLabels
