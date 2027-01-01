import Collatz.Community.Ledger.CrestSampleTransfer
import Collatz.Community.Ledger.OnePartnerCounts
import Collatz.Community.Ledger.TernaryAgreementLimit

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
# Hart's unit endpoint comparison at high ceilings

Apply the selector and common-ceiling comparison to the endpoints
of Hart's nested truncation test, general post 835954f8. Sample
x in [1,3^i] prime to 3, with partner x modulo 3^floor(sqrt i).
The endpoint pair shares a single graph ceiling N(i), where
N(i)/3^i tends to infinity.

* lycra_finite. Separate the selection error and the error on
  deleting the multiples of 3 in the partner sample.
* lycra_endpoints. Exterior and interior-away-from-4 match
  frequencies recover the two common-path charges directly.
  Neither arm pays a visibility factor.
* lycra_weighted. One match, scored 1 outside and 2 inside away
  from 4, recovers the obstruction.

This concerns the endpoints. The binary construction of those
endpoints, varying the ceiling within a block and showing that the
limit vanishes are separate questions.
-/

namespace CollatzConjecture.Ceiling.UnitEndpointLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def lycraFreq (N R z : ℕ) := ginghamBill R N z / R

lemma lycra_budget (n : R ≤ N) (v : G ⊆ ginghamRange N) :
    (∑ z ∈ G, lycraFreq N R z) ≤ 1 := by
  simp only [lycraFreq,← sum_div]
  refine div_le_of_le_mul₀ (by positivity) zero_le_one ?_
  rw [one_mul]
  exact (sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => gingham_nonneg ..)).trans
    (gingham_budget n)

lemma lycra_pos (N R z : ℕ) : 0 ≤ lycraFreq N R z :=
  div_nonneg (gingham_nonneg ..) (by positivity)

lemma lycra_expand (N R H : ℕ) (G : Finset ℕ) :
    rayonCross N R H G = ∑ z ∈ G, lycraFreq N H z*lycraFreq N R z := by
  rw [rayonCross,sum_div]
  exact sum_congr rfl fun z _ => by rw [lycraFreq,lycraFreq,div_mul_div_comm]

lemma lycra_dot (m : R ≤ N) (v : G ⊆ ginghamRange N) (e : 0 < ε)
    (u : ∀ z ∈ ginghamRange N, |cuproV N N*lycraFreq N H z -
        cuproV N H*lycraFreq N N z| ≤ ε) :
    |cuproV N N*rayonCross N R H G - cuproV N H*rayonCross N R N G| ≤ ε := by
  rw [lycra_expand,lycra_expand,mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b:=∑ z ∈ G, ε*lycraFreq N R z) (sum_le_sum ?_) ?_
  · intro z g
    rw [← mul_assoc,← mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (lycra_pos N R z)]
    exact mul_le_mul_of_nonneg_right (u z (v g)) (lycra_pos ..)
  rw [← mul_sum]
  exact mul_le_of_le_one_right e.le (lycra_budget m v)

end CollatzConjecture.Ceiling.UnitEndpointLimits

namespace CollatzConjecture.Ceiling.UnitEndpointLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

variable {W₀ : ℕ → ℕ → Prop}

/-- The ceiling dominates any fixed multiple of this growing sample. -/
def LycraSmall (N R : ℕ → ℕ) :=
  Tendsto R atTop atTop ∧ ∀ B : ℕ, ∀ᶠ i in atTop, B*R i ≤ N i

variable {N₁ R₁ H₁ : ℕ → ℕ} {S₀ : ℕ → Finset ℕ}

lemma lycra_below (h : LycraSmall N₁ R₁) : ∀ᶠ i in atTop, R₁ i ≤ N₁ i := by
  simpa only [one_mul] using h.2 1

lemma lycra_height (h : LycraSmall N₁ R₁) : Tendsto N₁ atTop atTop :=
  tendsto_atTop_mono' atTop (lycra_below h) h.1

lemma lycra_clear (h : LycraSmall N₁ R₁) :
    Tendsto (fun i => cuproV (N₁ i) (R₁ i)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨k,g⟩ := (cupro_tail_zero.eventually (gt_mem_nhds e)).exists
  filter_upwards [h.1.eventually (eventually_ge_atTop (2^k)),h.2 (4^(2*k)),lycra_below h]
    with i p w n
  have b : 0 < R₁ i := (Nat.two_pow_pos k).trans_le p
  rw [Real.dist_eq,abs_sub_comm,← cupro_clear b w]
  exact (cupro_short n p).trans_lt g

lemma lycra_arm (h : LycraSmall N₁ H₁) (m : ∀ᶠ i in atTop, R₁ i ≤ N₁ i)
    (v : ∀ N, S₀ N ⊆ ginghamRange N)
    (b : Tendsto (fun i => rayonCross (N₁ i) (R₁ i) (N₁ i) (S₀ (N₁ i)))
      atTop (𝓝 (crestConstant*X))) :
    Tendsto (fun i => rayonCross (N₁ i) (R₁ i) (H₁ i) (S₀ (N₁ i))) atTop (𝓝 X) := by
  let W := fun i => cuproV (N₁ i) (N₁ i) * rayonCross (N₁ i) (R₁ i) (H₁ i) (S₀ (N₁ i))
  let Z := fun i => cuproV (N₁ i) (H₁ i) * rayonCross (N₁ i) (R₁ i) (N₁ i) (S₀ (N₁ i))
  have a := lycra_height h
  have f : Tendsto (fun i => W i - Z i) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    obtain ⟨B,g⟩ := modal_one (half_pos e)
    filter_upwards [a.eventually (eventually_ge_atTop B),
      h.1.eventually (eventually_ge_atTop B),lycra_below h,m] with i u t c d
    rw [Real.dist_eq,sub_zero]
    exact (lycra_dot d (v _) (half_pos e) (g _ _ _ t u c le_rfl)).trans_lt (half_lt_self e)
  have g : Tendsto W atTop (𝓝 (crestConstant*X)) := by
    have d := f.add (show Tendsto Z atTop (𝓝 (1*(crestConstant*X))) from (lycra_clear h).mul b)
    rw [zero_add,one_mul] at d
    exact d.congr fun i => sub_add_cancel _ _
  have u : 0 < crestConstant := lt_of_lt_of_le (by norm_num) crest_constant_bounds.1
  have y : Tendsto (fun i => cuproV (N₁ i) (N₁ i)) atTop (𝓝 crestConstant) :=
    cupro_diagonal.comp a
  have c := g.div y u.ne'
  rw [mul_div_cancel_left₀ _ u.ne'] at c
  refine c.congr' ?_
  filter_upwards [y.eventually (lt_mem_nhds u)] with i q
  exact mul_div_cancel_left₀ _ (ne_of_gt q)

end CollatzConjecture.Ceiling.UnitEndpointLimits

namespace CollatzConjecture.Ceiling.UnitEndpointLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

variable {W₀ : ℕ → ℕ → Prop}

variable {N₁ R₁ H₁ : ℕ → ℕ} {S₀ : ℕ → Finset ℕ}

lemma lycra_symm (N R H : ℕ) (G : Finset ℕ) : rayonCross N R H G = rayonCross N H R G := by
  rw [lycra_expand,lycra_expand]
  exact sum_congr rfl fun _ _ => mul_comm ..

lemma lycra_diagonal (N : ℕ) (G : Finset ℕ) :
    rayonCross N N N G = ginghamSum N N G/(N:ℝ)^2 := by
  simp only [rayonCross,ginghamSum,pow_two]

/-- At a common high ceiling both visibility factors disappear. -/
theorem lycra_double (h : LycraSmall N₁ H₁) (m : LycraSmall N₁ R₁)
    (v : ∀ N, S₀ N ⊆ ginghamRange N)
    (b : Tendsto (fun N => ginghamSum N N (S₀ N)/(N:ℝ)^2) atTop (𝓝 (crestConstant^2 * X))) :
    Tendsto (fun i => rayonCross (N₁ i) (R₁ i) (H₁ i) (S₀ (N₁ i))) atTop (𝓝 X) := by
  have t : Tendsto (fun i => rayonCross (N₁ i) (N₁ i) (N₁ i) (S₀ (N₁ i))) atTop
      (𝓝 (crestConstant*(crestConstant*X))) := by
    simp_rw [lycra_diagonal,← mul_assoc,← pow_two]
    exact b.comp (lycra_height h)
  refine lycra_arm h (lycra_below m) v ?_
  exact (lycra_arm m (Eventually.of_forall fun _ => le_rfl) v t).congr fun i => lycra_symm ..

end CollatzConjecture.Ceiling.UnitEndpointLimits

namespace CollatzConjecture.Ceiling.UnitEndpointLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

variable {W₀ : ℕ → ℕ → Prop}

/-- Skip every multiple of 3 by predicting a label outside the graph. -/
noncomputable def lycraPartner (N a : ℕ) :=
  if a%3=0 then 3*N+2 else kashaLabel N a

noncomputable def lycraPair (N R q : ℕ) (G : Finset ℕ) : ℝ :=
  (3/2)*(((population (fun x => x%3 ≠ 0 ∧ kashaLabel N (x%q) ∈ G ∧
    kashaLabel N x = kashaLabel N (x%q)) R).card:ℝ)/R)

lemma lycra_skip (v : z ∈ ginghamRange N) :
    lycraPartner N a = z ↔ a%3 ≠ 0 ∧ kashaLabel N a = z := by
  by_cases t : a%3=0
  · have l : z < 3*N+2 := mem_range.mp v
    simp [lycraPartner,t,l.ne']
  simp [lycraPartner,t]

lemma lycra_freq (h : 0 < p) (v : G ⊆ ginghamRange N) (R : ℕ) :
    lycraPair N R (3^p) G = (3/2)*rayonFreq N R p (lycraPartner N) G := by
  have a : 3*N+2 ∉ G := fun g => (lt_irrefl _ (mem_range.mp (v g)))
  unfold lycraPair rayonFreq
  congr 4
  ext x
  rw [crest_pop,crest_pop]
  have b : x%3^p%3 = x%3 := Nat.mod_mod_of_dvd _ (dvd_pow_self _ h.ne')
  by_cases t : x%3=0 <;> simp [lycraPartner,b,t,a]

lemma lycra_mass (h : 0 < p) (n : 3^p ≤ N) (v : z ∈ ginghamRange N) :
    3*rayonMass p (lycraPartner N) z - 2*ginghamBill (3^p) N z =
      -shantungDifference (bengalineBox N (3^p) z) 1 0 := by
  let A := bengalineBox N (3^p) z
  have b : rayonPool p (lycraPartner N) z = A.filter fun x => x%3 ≠ 0 := by
    ext x
    have d : 3^p%3=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ h.ne')
    simp only [A,rayonPool,mem_filter,mem_range,bengaline_mem,mem_Icc,lycra_skip v,kasha_label v]
    constructor
    · rintro ⟨e,q,l,w⟩
      exact ⟨⟨⟨by omega,e.le⟩,w⟩,q⟩
    rintro ⟨⟨⟨_,e⟩,w⟩,q⟩
    exact ⟨by omega,q,e.trans n,w⟩
  have t := card_filter_add_card_filter_not (s:=A) (fun x => x%3=0)
  rw [rayonMass,b,bengaline_count n,shantungDifference,ninonSlice,pow_one,pow_one]
  change 3*((A.filter fun x => x%3 ≠ 0).card:ℝ) - 2*A.card =
    -(3*((A.filter fun x => x%3=0).card:ℝ) - A.card)
  have f : ((A.filter fun x => x%3=0).card:ℝ) +
    ((A.filter fun x => x%3 ≠ 0).card:ℝ) = A.card := by exact_mod_cast t
  linarith

end CollatzConjecture.Ceiling.UnitEndpointLimits

namespace CollatzConjecture.Ceiling.UnitEndpointLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

variable {W₀ : ℕ → ℕ → Prop}

lemma lycra_cost (a : SarcenetLaw D Y) (l : 0 < d)
    (s : 2^(D*d) ≤ q) (n : q ≤ N) (v : z ∈ ginghamRange N) :
    (d:ℝ)^2*|shantungDifference (bengalineBox N q z) 1 0| ≤ (1+Y)*(q:ℝ) := by
  have t := a.estimate N q d (fun _ => 1) (fun _ => 0) {z} n l s
    (fun _ => l) (fun _ => by decide) (singleton_subset_iff.mpr v)
  rw [sum_singleton] at t
  have b := a.cost
  have f : Y ≤ (1+Y)^2 := by nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,← pow_mul,mul_pow]
  exact t.trans (mul_le_mul_of_nonneg_right f (by positivity))

lemma lycra_gap (a : SarcenetLaw D Y) (l : 0 < d)
    (s : 2^(D*d) ≤ 3^p) (n : 3^p ≤ N) (v : z ∈ ginghamRange N)
    (h : 0 < p) :
    |(3/2)*(rayonMass p (lycraPartner N) z / ((3^p:ℕ):ℝ)) -
      lycraFreq N (3^p) z| ≤ (1+Y)/(d:ℝ)^2 := by
  let q := ((3^p:ℕ):ℝ)
  let m := rayonMass p (lycraPartner N) z
  let C := ginghamBill (3^p) N z
  have b : 0 < q := by unfold q;positivity
  have f : 3/2*(m/q) - C/q =
      -shantungDifference (bengalineBox N (3^p) z) 1 0/(2*q) := by
    rw [← lycra_mass h n v]
    change 3/2*(m/q) - C/q = (3*m - 2*C)/(2*q)
    ring
  change |3/2*(m/q) - C/q| ≤ _
  rw [f,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*q),
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((d:ℝ)^2)]
  have g : 0 < Y := a.cost
  refine (lycra_cost a l s n v).trans ?_
  exact mul_le_mul_of_nonneg_left (show q ≤ 2*q by linarith) (by positivity)

end CollatzConjecture.Ceiling.UnitEndpointLimits

namespace CollatzConjecture.Ceiling.UnitEndpointLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

variable {W₀ : ℕ → ℕ → Prop}

lemma lycra_mixed (a : SarcenetLaw D Y) (l : 0 < d)
    (s : 2^(D*d) ≤ 3^p) (n : 3^p ≤ N) (v : G ⊆ ginghamRange N)
    (h : 0 < p) (m : R ≤ N) :
    |(3/2)*rayonMix N R p (lycraPartner N) G - rayonCross N R (3^p) G| ≤
      (1+Y)/(d:ℝ)^2 := by
  let f := fun z => (3/2)*(rayonMass p (lycraPartner N) z / ((3^p:ℕ):ℝ))
  have b : (3/2)*rayonMix N R p (lycraPartner N) G =
      ∑ z ∈ G, f z * lycraFreq N R z := by
    rw [rayonMix,sum_div,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold f lycraFreq
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_assoc (3/2:ℝ)]
    congr 1
    exact (div_mul_div_comm ..).symm
  rw [b,lycra_expand,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b:=∑ z ∈ G, ((1+Y)/(d:ℝ)^2)*lycraFreq N R z) (sum_le_sum ?_) ?_
  · intro z g
    rw [← sub_mul,abs_mul,abs_of_nonneg (lycra_pos N R z)]
    exact mul_le_mul_of_nonneg_right (lycra_gap a l s n (v g) h) (lycra_pos ..)
  have := a.cost
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (lycra_budget m v)

theorem lycra_finite (a : SarcenetLaw D Y) (l : 0 < d)
    (s : 2^(D*d) ≤ 3^p) (r : 2^(D*p) ≤ R)
    (n : 3^p ≤ N) (v : G ⊆ ginghamRange N) (h : 0 < p) (m : R ≤ N) :
    |lycraPair N R (3^p) G - rayonCross N R (3^p) G| ≤
      (3/2)*((1+Y)/(p:ℝ)^2) + (1+Y)/(d:ℝ)^2 := by
  rw [lycra_freq h v]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (lycra_mixed a l s n v h m))
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
  exact mul_le_mul_of_nonneg_left (rayon_predict a m h r v le_rfl _) (by norm_num)

end CollatzConjecture.Ceiling.UnitEndpointLimits

namespace CollatzConjecture.Ceiling.UnitEndpointLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

variable {W₀ : ℕ → ℕ → Prop}

variable {N₁ R₁ P₁ : ℕ → ℕ} {S₀ : ℕ → Finset ℕ}

lemma lycra_sqrt : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.mpr fun b => (eventually_ge_atTop (b*b)).mono fun _ q => Nat.le_sqrt.mpr q

lemma lycra_pow (v : D ≤ Nat.sqrt i) : 2^(D*Nat.sqrt i) ≤ 3^i :=
  (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.mul_le_mul_right _ v).trans (Nat.sqrt_le i))).trans
      (Nat.pow_le_pow_left (by decide) _)

lemma lycra_zero (a : Tendsto P₁ atTop atTop) (Y : ℝ) :
    Tendsto (fun i => (1+Y)/(P₁ i:ℝ)^2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.comp a))

theorem lycra_limit (a : SarcenetLaw D Y)
    (m : LycraSmall N₁ R₁) (h : LycraSmall N₁ (fun i => 3^(P₁ i)))
    (d : Tendsto P₁ atTop atTop) (l : ∀ᶠ i in atTop, 2^(D*P₁ i) ≤ R₁ i)
    (v : ∀ N, S₀ N ⊆ ginghamRange N)
    (b : Tendsto (fun N => ginghamSum N N (S₀ N)/(N:ℝ)^2) atTop (𝓝 (crestConstant^2 * X))) :
    Tendsto (fun i => lycraPair (N₁ i) (R₁ i) (3^(P₁ i)) (S₀ (N₁ i))) atTop (𝓝 X) := by
  let G := fun i => rayonCross (N₁ i) (R₁ i) (3^(P₁ i)) (S₀ (N₁ i))
  have g : Tendsto (fun i => lycraPair (N₁ i) (R₁ i) (3^(P₁ i)) (S₀ (N₁ i)) - G i)
      atTop (𝓝 0) := by
    have r := lycra_sqrt.comp d
    have t := ((lycra_zero d Y).const_mul (3/2)).add (lycra_zero r Y)
    rw [mul_zero,add_zero] at t
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [lycra_below h,lycra_below m,l,d.eventually (eventually_gt_atTop 0),
      r.eventually (eventually_ge_atTop D),t.eventually (gt_mem_nhds e)] with i n u f o p w
    have q : D ≤ Nat.sqrt (P₁ i) := p
    rw [Real.dist_eq,sub_zero]
    exact (lycra_finite a (a.scale.trans_le q) (lycra_pow q) f n (v _) o u).trans_lt w
  have t := g.add (lycra_double h m v b)
  rw [zero_add] at t
  exact t.congr fun i => sub_add_cancel _ _

end CollatzConjecture.Ceiling.UnitEndpointLimits

namespace CollatzConjecture.Ceiling.UnitEndpointLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

variable {W₀ : ℕ → ℕ → Prop}

variable {N₁ : ℕ → ℕ} {S₀ : ℕ → Finset ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma lycra_second (h : LycraSmall N₁ (fun i => 3^i)) :
    LycraSmall N₁ (fun i => 3^(Nat.sqrt i)) := by
  refine ⟨(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3)).comp lycra_sqrt,
    fun B => ?_⟩
  filter_upwards [h.2 B] with i t
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.sqrt_le_self i))).trans t

/-- This frequency tests just x prime to 3 in [1,3^i], paired with
the least residue mod 3^sqrt(i), at a single graph ceiling N i. -/
noncomputable def lycraHart (N : ℕ → ℕ) (S : ℕ → Finset ℕ) (i : ℕ) :=
  lycraPair (N i) (3^i) (3^(Nat.sqrt i)) (S (N i))

theorem lycra_hart (h : LycraSmall N₁ (fun i => 3^i))
    (v : ∀ N, S₀ N ⊆ ginghamRange N)
    (b : Tendsto (fun N => ginghamSum N N (S₀ N)/(N:ℝ)^2) atTop (𝓝 (crestConstant^2 * X))) :
    Tendsto (lycraHart N₁ S₀) atTop (𝓝 X) := by
  obtain ⟨D,Y,a⟩ := sarcenet_law
  exact lycra_limit a h (lycra_second h) lycra_sqrt
    ((lycra_sqrt.eventually (eventually_ge_atTop D)).mono fun _ q => lycra_pow q) v b

theorem lycra_endpoints (g : CommonLaw μ) (h : LycraSmall N₁ (fun i => 3^i)) :
    Tendsto (lycraHart N₁ ginghamOuter) atTop (𝓝 (μ Set.Infinite)) ∧
    Tendsto (lycraHart N₁ ginghamInner) atTop (𝓝 (μ OtherFork)) :=
  ⟨lycra_hart h alpaca_outer (gingham_escape g),lycra_hart h alpaca_inner (gingham_foreign g)⟩

theorem lycra_weighted (g : CommonLaw μ) (h : LycraSmall N₁ (fun i => 3^i)) :
    Tendsto (fun i => lycraHart N₁ ginghamOuter i + 2*lycraHart N₁ ginghamInner i)
      atTop (𝓝 (obstruction μ)) :=
  (lycra_endpoints g h).1.add ((lycra_endpoints g h).2.const_mul 2)

end CollatzConjecture.Ceiling.UnitEndpointLimits
