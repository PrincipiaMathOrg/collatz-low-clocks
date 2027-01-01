import Collatz.Community.Ledger.EntranceReadoutErrors
import Collatz.Community.Ledger.ShellAgreementPowers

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
# Measured visibility and common ceiling transfer

Qualitative companion to Hart n-d0fccd7387. The graph through
N is kept fixed. For every sample through R <= N read the fraction
v clearing the first floor(log_2 R) shortcut crests.

* cupro_diagonal and cupro_small give the limiting visibilities
  at R=N and R=o(N).
* modal_approx uses one finite list of nonperiodic targets for
  every sufficiently large sample, simultaneously for all N >= R.
  The list has disjoint complete preimages. Read the changing
  labels on that list in the current graph.
* modal_transfer. Frequencies of payments from the surviving
  starts agree in total variation up to the visibility multipliers
  for any two large samples under one common ceiling.
* modal_one. With all payments included, compare one arbitrary
  label at a time. This includes the home label 4.

No rate or estimate excluding a large row is asserted.
-/

namespace CollatzConjecture.Ceiling.CrestSampleTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors ComponentContrast ShellPassagePowers ShellAgreementPowers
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

/-- The measured visibility using one binary period of the sample. -/
noncomputable def cuproRows (N R : ℕ) := crestRows R N (Nat.log 2 R)
noncomputable def cuproV (N R : ℕ) : ℝ := ((cuproRows N R).card:ℝ)/R
noncomputable def cuproShort (N R k : ℕ) : ℝ := ((crestRows R N k).card:ℝ)/R

lemma cupro_bounds (N R : ℕ) : 0 ≤ cuproV N R ∧ cuproV N R ≤ 1 := by
  refine ⟨by unfold cuproV; positivity,div_le_of_le_mul₀ (by positivity) zero_le_one ?_⟩
  have t : (cuproRows N R).card ≤ (Icc 1 R).card := card_le_card (filter_subset ..)
  rw [Nat.card_Icc] at t
  rw [one_mul]
  exact_mod_cast (show (cuproRows N R).card ≤ R by omega)

lemma cupro_short (a : R ≤ N) (b : 2^k ≤ R) :
    |cuproShort N R k - cuproV N R| ≤ 240*crestRatio^k := by
  let t := Nat.log 2 R
  have u : 0 < R := (Nat.two_pow_pos _).trans_le b
  have w : k ≤ t := Nat.le_log_of_pow_le (by decide) b
  have v : cuproRows N R ⊆ crestRows R N k := by
    intro x g
    obtain ⟨m,h⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨m,fun i e => h _ (e.trans w)⟩
  have q : crestRows R N k ⊆ cuproRows N R ∪ kashaLate N R k t := by
    intro x g
    obtain ⟨m,h⟩ := mem_filter.mp g
    by_cases c : UnderCrest t N x
    · exact mem_union_left _ (mem_filter.mpr ⟨m,c⟩)
    unfold UnderCrest at c
    push Not at c
    obtain ⟨i,l,d⟩ := c
    have e : k < i := lt_of_not_ge fun f => d.not_ge (h _ f)
    rw [crestFactor,ite_eq_right (by omega : i ≠ 0)] at d
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_Ico.mpr ⟨e.le,by omega⟩,mem_filter.mpr ⟨m,d⟩⟩)
  have f : ((crestRows R N k).card:ℝ) ≤
      ((cuproRows N R).card:ℝ)+(kashaLate N R k t).card := by
    exact_mod_cast ((card_le_card q).trans (card_union_le ..))
  rw [cuproShort,cuproV,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (R:ℝ)),
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card v))),
    div_le_iff₀ (by positivity)]
  exact (sub_le_iff_le_add'.mpr f).trans (kasha_late a (Nat.pow_log_le_self _ u.ne') w)

end CollatzConjecture.Ceiling.CrestSampleTransfer

namespace CollatzConjecture.Ceiling.CrestSampleTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors ComponentContrast ShellPassagePowers ShellAgreementPowers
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

lemma cupro_bias (p : DensityList F) (z k : ℕ) (e : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ N,
    |(((crestRows R N k).filter (reachesTarget z)).card:ℝ)/R -
      cuproShort N R k * F z| ≤ ε := by
  obtain ⟨B,h⟩ := calm_bias (target_calm z) (calm_density (target_calm z) (p z))
    (Nat.two_pow_pos k) ε e
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop 0] with R q b N
  rw [cuproShort,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (R:ℝ)),
    div_le_iff₀ (by positivity),← bias_eq]
  exact h R q _ (filter_subset ..) (crestRows_initial R N k)

/-- A fixed target, simultaneously for every graph through N above
the sample R. The only scaling is a measured prefix frequency. -/
theorem cupro_fixed (p : DensityList F) (z : ℕ) (e : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ N ≥ R,
      |visits R N z / R - cuproV N R * F z| ≤ ε := by
  obtain ⟨B,b,r⟩ := crest_read_error
  have t : Tendsto (fun k : ℕ => (481+B+240*|F z|)*crestRatio^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using crest_ratio_zero.const_mul (481+B+240*|F z|)
  obtain ⟨k,w,j⟩ := ((eventually_ge_atTop 1).and (t.eventually (gt_mem_nhds e))).exists
  have c := crestRatio_pos
  filter_upwards [r (350*k) k z (by omega),cupro_bias p z k
    (by positivity : 0 < crestRatio^k),eventually_ge_atTop (2^k)] with R h u l N a
  have f := (h N a).trans (crest_cost b k)
  have g : |cuproShort N R k*F z - cuproV N R*F z| ≤ 240*crestRatio^k*|F z| := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (cupro_short a l) (abs_nonneg _)
  exact (abs_sub_le _ _ _).trans ((add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add f (u N))) g).trans ((by ring :
      (480+B)*crestRatio^k+crestRatio^k+240*crestRatio^k*|F z| =
      (481+B+240*|F z|)*crestRatio^k).le.trans (le_of_lt j)))

end CollatzConjecture.Ceiling.CrestSampleTransfer

namespace CollatzConjecture.Ceiling.CrestSampleTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors ComponentContrast ShellPassagePowers ShellAgreementPowers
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

lemma cupro_tail_zero : Tendsto (fun k : ℕ => 240*crestRatio^k) atTop (𝓝 0) := by
  simpa only [mul_zero] using crest_ratio_zero.const_mul 240

theorem cupro_diagonal :
    Tendsto (fun N => cuproV N N) atTop (𝓝 crestConstant) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  have p := show 0 < ε/4 by positivity
  obtain ⟨k,g,a⟩ := ((cupro_tail_zero.eventually (gt_mem_nhds p)).and
    (Metric.tendsto_nhds.mp crest_converges _ p)).exists
  filter_upwards [eventually_ge_atTop (2^k),Metric.tendsto_nhds.mp (crestShare_limit k) _ p]
    with n b c
  rw [Real.dist_eq]
  rw [Real.dist_eq] at a c
  have f : |cuproV n n - cuproShort n n k| < ε/4 := by
    rw [abs_sub_comm]
    exact (cupro_short le_rfl b).trans_lt g
  have u := (abs_sub_le _ _ _).trans (add_le_add f.le c.le)
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add u a.le).trans_lt (by linarith))

lemma cupro_clear (p : 0 < R) (u : 4^(2*k)*R ≤ N) : cuproShort N R k = 1 := by
  have t : crestRows R N k = Icc 1 R := by
    refine filter_eq_self.mpr fun x v => crest_of_visible ?_
    intro i e
    exact (forward_magnitude x i).trans ((Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 4) e) (mem_Icc.mp v).2).trans u)
  rw [cuproShort,t,Nat.card_Icc,Nat.add_sub_cancel,div_self (by positivity)]

theorem cupro_small {q : ℕ → ℕ} (a : Tendsto q atTop atTop)
    (u : ∀ B : ℕ, ∀ᶠ N in atTop, B*q N ≤ N) :
    Tendsto (fun N => cuproV N (q N)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨k,g⟩ := (cupro_tail_zero.eventually (gt_mem_nhds e)).exists
  filter_upwards [a.eventually (eventually_ge_atTop (2^k)),u (4^(2*k)),u 1] with N p w n
  have b : 0 < q N := (Nat.two_pow_pos k).trans_le p
  rw [one_mul] at n
  rw [Real.dist_eq,abs_sub_comm,← cupro_clear b w]
  exact (cupro_short n p).trans_lt g

end CollatzConjecture.Ceiling.CrestSampleTransfer

namespace CollatzConjecture.Ceiling.CrestSampleTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors ComponentContrast ShellPassagePowers ShellAgreementPowers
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

noncomputable def cuproCount (N R : ℕ) (P : ℕ → Prop) : ℝ :=
  (((cuproRows N R).filter P).card:ℝ)/R

lemma cupro_compare (n : R ≤ N) (b : 2^k ≤ R)
    (a : ∀ x ∈ Icc 1 R, P x → UnderCrest k N x ∨ x ∈ S) :
    |((population P R).card:ℝ)/R - cuproCount N R P| ≤ (S.card:ℝ)/R + 240*crestRatio^k := by
  let A := population P R
  let G := (cuproRows N R).filter P
  have v : G ⊆ A := fun x g => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp g).1).1,(mem_filter.mp g).2⟩
  have w : k ≤ Nat.log 2 R := Nat.le_log_of_pow_le (by decide) b
  have q : A ⊆ G ∪ (S ∪ kashaLate N R k (Nat.log 2 R)) := by
    intro x g
    obtain ⟨m,h⟩ := mem_filter.mp g
    by_cases c : UnderCrest (Nat.log 2 R) N x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m,c⟩,h⟩)
    refine mem_union_right _ ?_
    rcases a x m h with l|l
    · unfold UnderCrest at c
      push Not at c
      obtain ⟨i,t,d⟩ := c
      have e : k < i := lt_of_not_ge fun f => d.not_ge (l _ f)
      rw [crestFactor,ite_eq_right (by omega : i ≠ 0)] at d
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_Ico.mpr ⟨e.le,by omega⟩,mem_filter.mpr ⟨m,d⟩⟩)
    exact mem_union_left _ l
  have r : 0 < R := (Nat.two_pow_pos k).trans_le b
  have j : (A.card:ℝ) ≤ G.card + ((S.card:ℝ)+(kashaLate N R k (Nat.log 2 R)).card) := by
    exact_mod_cast (((card_le_card q).trans (card_union_le ..)).trans
      (Nat.add_le_add_left (card_union_le ..) _))
  change |(A.card:ℝ)/R - (G.card:ℝ)/R| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (R:ℝ)),
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card v))),
    div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity : (R:ℝ) ≠ 0)]
  linarith only [j,kasha_late n (Nat.pow_log_le_self _ r.ne') w]

end CollatzConjecture.Ceiling.CrestSampleTransfer

namespace CollatzConjecture.Ceiling.CrestSampleTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors ComponentContrast ShellPassagePowers ShellAgreementPowers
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

noncomputable def cuproVisit (N R z : ℕ) :=
  cuproCount N R (fun x => z ∈ path N x)

lemma cupro_visit_card (N R z : ℕ) :
    visits R N z = ((population (fun x => z ∈ path N x) R).card:ℝ) := by
  rw [visits,population,← sum_boole]
  exact sum_congr rfl fun x _ => by simp [mark,flag]

theorem cupro_target (p : DensityList F) (z : ℕ) (e : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ N ≥ R, |cuproVisit N R z - cuproV N R * F z| ≤ ε := by
  obtain ⟨k,g⟩ := (cupro_tail_zero.eventually (gt_mem_nhds (half_pos e))).exists
  filter_upwards [cupro_fixed p z (half_pos e),eventually_ge_atTop (4^(2*k)*z),
    eventually_ge_atTop (2^k)] with R a l b N n
  have v : Visible (2*k) N z := fun i r => (forward_magnitude z i).trans
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 4) r)).trans (l.trans n))
  have h : |visits R N z/R - cuproVisit N R z| ≤ ε/2 := by
    rw [cupro_visit_card,cuproVisit]
    refine (cupro_compare (S:=∅) n b (fun _ _ h => Or.inl (inside_crest v (mem_path.mp h)))).trans ?_
    simpa only [card_empty,Nat.cast_zero,zero_div,zero_add] using le_of_lt g
  exact (abs_sub_le _ _ _).trans ((add_le_add (by rw [abs_sub_comm];exact h :
    |cuproVisit N R z-visits R N z/R| ≤ ε/2) (a N n)).trans (by linarith))

noncomputable def cuproBill (N R z : ℕ) :=
  cuproCount N R (fun x => 0 < velvetAt N x z)

theorem cupro_bills (e : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ N ≥ R, ∀ z, |ginghamBill R N z/R - cuproBill N R z| ≤ ε := by
  obtain ⟨k,g⟩ := (cupro_tail_zero.eventually (gt_mem_nhds (half_pos e))).exists
  have l : Tendsto (fun R : ℕ => (3:ℝ)^(2*k)/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [l.eventually (gt_mem_nhds (half_pos e)),eventually_ge_atTop (2^k)]
    with R a b N n z
  rw [bengaline_count n,bengalineBox,cuproBill]
  have h : ((taffetaPre {z} (2*k)).card:ℝ) ≤ 3^(2*k) := by
    exact_mod_cast (show (taffetaPre {z} (2*k)).card ≤ 3^(2*k) by
      simpa using taffeta_count {z} (2*k))
  have f := (div_le_div_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) R)).trans (le_of_lt a)
  refine (cupro_compare (S:=taffetaPre {z} (2*k)) n b ?_).trans ?_
  · intro x _ v
    exact or_iff_not_imp_left.mpr (taffeta_early v (mem_singleton_self _))
  exact (add_le_add f (le_of_lt g)).trans (by linarith)

end CollatzConjecture.Ceiling.CrestSampleTransfer

namespace CollatzConjecture.Ceiling.CrestSampleTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors ComponentContrast ShellPassagePowers ShellAgreementPowers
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

def ModalSeparate (S : Finset ℕ) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ x, reachesTarget a x → reachesTarget b x → a=b

lemma modal_total (v : reachesTarget a x) (t : reachesTarget b x) :
    reachesTarget b a ∨ reachesTarget a b := by
  obtain ⟨i,rfl⟩ := v
  obtain ⟨j,rfl⟩ := t
  rcases le_total i j with u|u
  · exact Or.inl ⟨j-i,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel u]⟩
  exact Or.inr ⟨i-j,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel u]⟩

lemma modal_thin (A : Finset ℕ) :
    ∃ S ⊆ A, ModalSeparate S ∧ ∀ x,
      (∃ a ∈ A, reachesTarget a x) ↔ ∃ a ∈ S, reachesTarget a x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ reachesTarget b a
    · obtain ⟨a,u,b,v,w,t⟩ := h
      obtain ⟨S,m,e,f⟩ := ih _ (erase_ssubset u)
      refine ⟨S,m.trans (erase_subset ..),e,fun x => ?_⟩
      rw [← f]
      constructor
      · rintro ⟨y,d,l⟩
        rcases eq_or_ne y a with rfl|g
        · refine ⟨b,mem_erase.mpr ⟨w.symm,v⟩,?_⟩
          obtain ⟨i,rfl⟩ := l
          obtain ⟨j,rfl⟩ := t
          exact ⟨j+i,Function.iterate_add_apply ..⟩
        exact ⟨y,mem_erase.mpr ⟨g,d⟩,l⟩
      rintro ⟨y,d,l⟩
      exact ⟨y,(mem_erase.mp d).2,l⟩
    refine ⟨A,Subset.refl _,?_,fun _ => Iff.rfl⟩
    intro a u b v x l r
    by_contra g
    rcases modal_total l r with t|t
    · exact h ⟨a,u,b,v,g,t⟩
    exact h ⟨b,v,a,u,Ne.symm g,t⟩

end CollatzConjecture.Ceiling.CrestSampleTransfer

namespace CollatzConjecture.Ceiling.CrestSampleTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors ComponentContrast ShellPassagePowers ShellAgreementPowers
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

lemma modal_union (S : Finset ℕ) (u : 0 < R) :
    1 ≤ positiveStartsFraction (fun x => ¬∃ a ∈ S, reachesTarget a x) R +
      ∑ a ∈ S, predecessorFraction a R := by
  let A := population (fun x => ¬∃ a ∈ S, reachesTarget a x) R
  let B := fun a => population (reachesTarget a) R
  have v : Icc 1 R ⊆ A ∪ S.biUnion B := by
    intro x h
    by_cases q : ∃ a ∈ S, reachesTarget a x
    · obtain ⟨a,t,g⟩ := q
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,t,mem_filter.mpr ⟨h,g⟩⟩)
    exact mem_union_left _ (crest_pop.mpr ⟨h,q⟩)
  have f := ((card_le_card v).trans (card_union_le ..)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at f
  simp only [predecessorFraction,← population_rate,← sum_div,← add_div,
    one_le_div (by positivity : 0 < (R:ℝ))]
  exact_mod_cast f

/-- A fixed list with disjoint complete backwards trees, covering
arbitrarily close to all the mass of the unrestricted sample. -/
theorem modal_cover (p : DensityList F) (e : 0 < ε) :
    ∃ S : Finset ℕ, ModalSeparate S ∧ (∀ a ∈ S, ¬Cyclic a) ∧
      1-ε ≤ ∑ a ∈ S, F a := by
  obtain ⟨D,t,u⟩ := cayenne_targets pimento_twenty
  have w : Tendsto (fun n : ℕ => D/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n,h,A,_,m,q⟩ := ((w.eventually (gt_mem_nhds e)).and u).exists
  obtain ⟨S,z,g,b⟩ := modal_thin A
  refine ⟨S,g,fun a j => m a (z j),?_⟩
  apply ge_of_tendsto (tendsto_finsetSum (f:=fun a => predecessorFraction a) S fun a _ => p a)
  filter_upwards [eventually_ge_atTop (2^(20*n))] with R f
  have a := q R f
  simp_rw [b] at a
  linarith only [modal_union S ((Nat.two_pow_pos _).trans_le f),a,h]

end CollatzConjecture.Ceiling.CrestSampleTransfer

namespace CollatzConjecture.Ceiling.CrestSampleTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors ComponentContrast ShellPassagePowers ShellAgreementPowers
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

noncomputable def modalPush (S : Finset ℕ) (N : ℕ) (F : ℕ → ℝ) (z : ℕ) :=
  ∑ a ∈ S with kashaLabel N a = z, F a

lemma modal_live (p : a ≤ N) (t : ¬Cyclic a) : kashaLabel N a ∈ ginghamRange N := by
  by_contra v
  have b : ∀ z ∈ ginghamRange N, velvetAt N a z ≤ 0 := by
    intro z g
    exact le_of_not_gt fun c => v (((kasha_label g).mpr ⟨p,c⟩).symm ▸ g)
  have w := sum_nonpos b
  rw [taffeta_unit p t] at w
  exact (show (0:ℝ) < 1 by norm_num).not_ge w

lemma modal_full (q : ∀ a ∈ S, a ≤ N) (u : ∀ a ∈ S, ¬Cyclic a) (F : ℕ → ℝ) :
    (∑ z ∈ ginghamRange N, modalPush S N F z) = ∑ a ∈ S, F a :=
  sum_fiberwise_of_maps_to (g:=kashaLabel N) (fun a l => modal_live (q a l) (u a l)) F

lemma modal_under (h : ModalSeparate S) (v : z ∈ ginghamRange N) :
    modalPush S N (cuproVisit N R) z ≤ cuproBill N R z := by
  let A := S.filter fun a => kashaLabel N a = z
  let J := fun P : ℕ → Prop => (cuproRows N R).filter P
  have jm {P : ℕ → Prop} {x : ℕ} : x ∈ J P ↔ x ∈ cuproRows N R ∧ P x := mem_filter
  let B := fun a => J (fun x => a ∈ path N x)
  let G := J (fun x => 0 < velvetAt N x z)
  have w : (↑A : Set ℕ).PairwiseDisjoint B := by
    intro a t b u g
    refine disjoint_left.mpr fun x l r => g ?_
    exact h a (mem_filter.mp t).1 b (mem_filter.mp u).1 x
      (path_hit (mem_path.mp (jm.mp l).2)) (path_hit (mem_path.mp (jm.mp r).2))
  have b : A.biUnion B ⊆ G := by
    intro x g
    obtain ⟨a,t,l⟩ := mem_biUnion.mp g
    obtain ⟨i,p⟩ := jm.mp l
    exact jm.mpr ⟨i,bengaline_ancestor
      ((kasha_label v).mp (mem_filter.mp t).2).2 (mem_path.mp p)⟩
  have c := card_le_card b
  rw [card_biUnion w] at c
  simp only [modalPush,cuproVisit,cuproBill,cuproCount,← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr c

end CollatzConjecture.Ceiling.CrestSampleTransfer

namespace CollatzConjecture.Ceiling.CrestSampleTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors ComponentContrast ShellPassagePowers ShellAgreementPowers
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

lemma modal_budget (n : R ≤ N) (v : G ⊆ ginghamRange N) :
    (∑ z ∈ G, cuproBill N R z) ≤ cuproV N R := by
  let J := fun P : ℕ → Prop => (cuproRows N R).filter P
  have jm {P : ℕ → Prop} {x : ℕ} : x ∈ J P ↔ x ∈ cuproRows N R ∧ P x := mem_filter
  let W := fun z => J (fun x => 0 < velvetAt N x z)
  simp only [cuproBill,cuproCount,cuproV,← sum_div]
  refine div_le_div_of_nonneg_right (kasha_budget (g:=W)
    (fun _ _ => filter_subset ..) ?_) (by positivity)
  intro a u z t x g p
  obtain ⟨l,d⟩ := jm.mp g
  exact kasha_unique (((mem_Icc.mp (mem_filter.mp l).1).2).trans n) (v u) (v t) d (jm.mp p).2

lemma modal_push_gap (q : ∀ a ∈ S, a ≤ N) (u : ∀ a ∈ S, ¬Cyclic a)
    (F f : ℕ → ℝ) (X : ℝ) :
    (∑ z ∈ ginghamRange N, |modalPush S N f z - X*modalPush S N F z|) ≤
      ∑ a ∈ S, |f a - X*F a| := by
  rw [← modal_full q u (fun a => |f a - X*F a|)]
  refine sum_le_sum fun z _ => ?_
  simp only [modalPush,mul_sum,← sum_sub_distrib]
  exact abs_sum_le_sum_abs ..

lemma modal_lift (h : ModalSeparate S) (n : R ≤ N)
    (q : ∀ a ∈ S, a ≤ N) (u : ∀ a ∈ S, ¬Cyclic a) (F : ℕ → ℝ) :
    (∑ z ∈ ginghamRange N, |cuproBill N R z - cuproV N R*modalPush S N F z|) ≤
      cuproV N R - (∑ a ∈ S, cuproVisit N R a) +
      (∑ a ∈ S, |cuproVisit N R a - cuproV N R*F a|) := by
  have a : ∀ z ∈ ginghamRange N, |cuproBill N R z -
    cuproV N R*modalPush S N F z| ≤ cuproBill N R z -
      modalPush S N (cuproVisit N R) z +
      |modalPush S N (cuproVisit N R) z - cuproV N R*modalPush S N F z| := by
    intro z v
    exact (abs_sub_le _ _ _).trans_eq (by
      rw [abs_of_nonneg (sub_nonneg.mpr (modal_under h v))])
  refine (sum_le_sum a).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,modal_full q u]
  exact add_le_add (sub_le_sub (modal_budget n (Subset.refl _)) le_rfl)
    (modal_push_gap q u F _ _)

end CollatzConjecture.Ceiling.CrestSampleTransfer

namespace CollatzConjecture.Ceiling.CrestSampleTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors ComponentContrast ShellPassagePowers ShellAgreementPowers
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

lemma modal_finite (p : DensityList F) (e : 0 < ε) (S : Finset ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ N ≥ R, (∀ a ∈ S, a ≤ N) ∧
      (∑ a ∈ S, |cuproVisit N R a - cuproV N R*F a|) ≤ ε := by
  let δ : ℝ := ε/(S.card+1:ℝ)
  have f : ∀ᶠ R : ℕ in atTop, ∀ a ∈ S, a ≤ R ∧
      ∀ N ≥ R, |cuproVisit N R a - cuproV N R*F a| ≤ δ := by
    exact (eventually_all_finset S).mpr fun a _ =>
      (eventually_ge_atTop a).and (cupro_target p a (by unfold δ;positivity))
  filter_upwards [f] with R f N n
  refine ⟨fun a u => (f a u).1.trans n,?_⟩
  refine (sum_le_card_nsmul S _ δ (fun a u => (f a u).2 N n)).trans ?_
  unfold δ
  rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

/-- After a single fixed finite cover is chosen, the same density
weights apply at every larger sample and every admissible ceiling.
The labels of the targets are read afresh at each ceiling. -/
theorem modal_approx (p : DensityList F) (e : 0 < ε) :
    ∃ S : Finset ℕ, ModalSeparate S ∧ (∀ a ∈ S, ¬Cyclic a) ∧
    ∀ᶠ R : ℕ in atTop, ∀ N ≥ R,
      (∑ z ∈ ginghamRange N, |cuproBill N R z - cuproV N R*modalPush S N F z|) ≤ ε := by
  have t := show 0 < ε/3 by positivity
  obtain ⟨S,h,u,m⟩ := modal_cover p t
  refine ⟨S,h,u,?_⟩
  filter_upwards [modal_finite p t S] with R f N n
  obtain ⟨q,l⟩ := f N n
  have a := (abs_sum_le_sum_abs (fun a => cuproVisit N R a - cuproV N R*F a) S).trans l
  rw [sum_sub_distrib,← mul_sum,abs_le] at a
  obtain ⟨b,w⟩ := cupro_bounds N R
  refine (modal_lift h n q u F).trans ?_
  linarith only [a.1,l,mul_le_mul_of_nonneg_left m b,mul_le_mul_of_nonneg_left w t.le]

end CollatzConjecture.Ceiling.CrestSampleTransfer

namespace CollatzConjecture.Ceiling.CrestSampleTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors ComponentContrast ShellPassagePowers ShellAgreementPowers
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

lemma modal_abs {U : ℝ} (u : 0 ≤ U) (l : U ≤ 1) (x : ℝ) : |U*x| ≤ |x| := by
  rw [abs_mul,abs_of_nonneg u]
  exact mul_le_of_le_one_left (abs_nonneg _) l

lemma modal_trade {U V : ℝ} (n : 0 ≤ U ∧ U ≤ 1) (m : 0 ≤ V ∧ V ≤ 1) (x y z : ℝ) :
    |V*x-U*y| ≤ |x-U*z|+|y-V*z| := by
  rw [show V*x-U*y = V*(x-U*z) - U*(y-V*z) by ring]
  exact (abs_sub ..).trans (add_le_add (modal_abs m.1 m.2 _) (modal_abs n.1 n.2 _))

/-- Uniform in the two sample sizes R,H at any common ceiling
above both. The scale factors are directly counted at that ceiling. -/
theorem modal_transfer (e : 0 < ε) :
    ∃ B : ℕ, ∀ N R H : ℕ, B ≤ R → B ≤ H → R ≤ N → H ≤ N →
      (∑ z ∈ ginghamRange N, |cuproV N H*cuproBill N R z -
        cuproV N R*cuproBill N H z|) ≤ ε := by
  obtain ⟨F,p⟩ := density_list
  obtain ⟨S,_,_,l⟩ := modal_approx p (half_pos e)
  obtain ⟨B,h⟩ := eventually_atTop.mp l
  refine ⟨B,fun N R H a b n m => ?_⟩
  refine (sum_le_sum (s:=ginghamRange N) fun z _ =>
    modal_trade (cupro_bounds N R) (cupro_bounds N H)
      (cuproBill N R z) (cuproBill N H z) (modalPush S N F z)).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (h R a N n) (h H b N m)).trans (by linarith)

end CollatzConjecture.Ceiling.CrestSampleTransfer

namespace CollatzConjecture.Ceiling.CrestSampleTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors ComponentContrast ShellPassagePowers ShellAgreementPowers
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

lemma modal_compare {U V : ℝ} (u : 0 ≤ U ∧ U ≤ 1) (v : 0 ≤ V ∧ V ≤ 1)
    (s : |X-α| ≤ η) (t : |Y-β| ≤ η) (w : |V*α-U*β| ≤ η) :
    |V*X-U*Y| ≤ 3*η := by
  have a := (modal_abs v.1 v.2 _).trans s
  have b := (modal_abs u.1 u.2 _).trans t
  rw [abs_le] at a b w ⊢
  constructor <;> linarith only [a,b,w]

/-- For unrestricted payments the comparison is uniform per label,
including label 4. -/
theorem modal_one (e : 0 < ε) :
    ∃ B : ℕ, ∀ N R H : ℕ, B ≤ R → B ≤ H → R ≤ N → H ≤ N →
      ∀ z ∈ ginghamRange N, |cuproV N H*(ginghamBill R N z/R) -
        cuproV N R*(ginghamBill H N z/H)| ≤ ε := by
  have t := show 0 < ε/3 by positivity
  obtain ⟨B,h⟩ := modal_transfer t
  obtain ⟨C,g⟩ := eventually_atTop.mp (cupro_bills t)
  refine ⟨max B C,fun N R H a b n m z v => ?_⟩
  have l := single_le_sum (f:=fun z => |cuproV N H*cuproBill N R z -
    cuproV N R*cuproBill N H z|) (fun _ _ => abs_nonneg _) v
  exact (modal_compare (cupro_bounds N R) (cupro_bounds N H)
    (g _ (by omega) _ n z) (g _ (by omega) _ m z)
    (l.trans (h _ _ _ (by omega) (by omega) n m))).trans (by linarith)

end CollatzConjecture.Ceiling.CrestSampleTransfer
