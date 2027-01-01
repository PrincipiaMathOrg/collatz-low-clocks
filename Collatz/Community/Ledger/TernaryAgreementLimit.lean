import Collatz.Community.Ledger.EntranceClassEquidistribution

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
# Two independently selected samples recover both common-path charges

This completes the application of n-8dce2e2c66 to the two sums in
LinearEntranceBalance. At each label and on each arm independently,
choose any residue mod 3^p up to the allowed depth, rescaling the
payment count by 3^p. alpaca_finite controls the sum over labels of
the absolute changes in the products at finite sample size.

For an absolute positive integer D take the depth to be the integer
part of log base 2 of N divided by D. The two arms have independent
draws of their starts. The choices may depend on the ceiling, the
label, and all the counts. alpaca_escape and alpaca_foreign recover
the masses of infinite common paths and of shared stems into foreign
cycles, both times the square of the visibility factor.

alpaca_test gives equivalence to the original conjecture via the
weighted sum. alpaca_sparse takes the two classes 0 and -1 at the
full available depth. The bound needed to make this sum vanish is
open. No independence of marks on a single draw is used.
-/

namespace CollatzConjecture.Ceiling.TernaryAgreementLimit
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors CommonOrbitPower EntranceClassEquidistribution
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

variable {F₁ F₂ : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
variable {W₀ : ℕ → ℕ → Prop}

lemma alpaca_product (p : 0 < d) (e : |X-Z| ≤ B) (f : |Y-Z| ≤ B) :
    (d:ℝ)^2*|X*Y-Z^2| ≤ Z^2+2*(d:ℝ)^4*B^2 := by
  have b : 0 ≤ B := (abs_nonneg _).trans e
  have g : (1:ℝ) ≤ d := by exact_mod_cast p
  have h : B ≤ (d:ℝ)^2*B := le_mul_of_one_le_left b (one_le_pow₀ g)
  have t : |X*Y-Z^2| ≤ B*B+B*|Z|+B*|Z| := by
    rw [show X*Y-Z^2 = (X-Z)*(Y-Z)+(X-Z)*Z+(Y-Z)*Z by ring]
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
    · rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul e f (abs_nonneg _) b)
        (mul_le_mul_of_nonneg_right e (abs_nonneg _))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right f (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (d:ℝ)^2)).trans ?_
  have r := sq_nonneg (|Z|-(d:ℝ)^2*B)
  nlinarith only [r,sq_abs Z,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (d:ℝ)^2*B)]

end CollatzConjecture.Ceiling.TernaryAgreementLimit

namespace CollatzConjecture.Ceiling.TernaryAgreementLimit
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors CommonOrbitPower EntranceClassEquidistribution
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

variable {F₁ F₂ : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
variable {W₀ : ℕ → ℕ → Prop}

/-- Weighted payment count from one trit class. -/
noncomputable def alpacaSelected (N R z p s : ℕ) : ℝ :=
  3^p*(ninonSlice p s (bengalineBox N R z)).card

/-- Each row may choose independently, including depth zero. -/
def AlpacaMark (N R d : ℕ) (F : ℕ → ℝ) :=
  ∀ z, ∃ p s : ℕ, p ≤ d ∧ s < 3^p ∧ F z=alpacaSelected N R z p s

lemma alpaca_mark (n : R ≤ N) (a : AlpacaMark N R d F) (z : ℕ) :
    |F z-ginghamBill R N z| ≤ sarcenetMax N R d z := by
  obtain ⟨p,s,u,v,h⟩ := a z
  rw [h,bengaline_count n]
  exact sarcenet_le u v N R z

lemma alpaca_gross (n : R ≤ N) (v : G ⊆ ginghamRange N) :
    ginghamSum R N G ≤ (R:ℝ)^2 := by
  unfold ginghamSum
  simp_rw [bengaline_count n]
  exact (sum_sq_le_sq_sum_of_nonneg (fun _ _ => by positivity)).trans
    (pow_le_pow_left₀ (by positivity) (kasha_total n v) 2)

end CollatzConjecture.Ceiling.TernaryAgreementLimit

namespace CollatzConjecture.Ceiling.TernaryAgreementLimit
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors CommonOrbitPower EntranceClassEquidistribution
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

variable {F₁ F₂ : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
variable {W₀ : ℕ → ℕ → Prop}

/-- The absolute errors are summed before cancellation. In particular
this bound applies uniformly to every subset of entrance labels. -/
theorem alpaca_finite (a : SarcenetLaw D Y)
    (n : R ≤ N) (l : 0 < d) (s : 2^(D*d) ≤ R) (v : G ⊆ ginghamRange N)
    (e : AlpacaMark N R d F₁) (f : AlpacaMark N R d F₂) :
    (d:ℝ)^2*(∑ z ∈ G, |F₁ z*F₂ z-ginghamBill R N z^2|) ≤ (1+2*Y)*(R:ℝ)^2 := by
  calc
    _ ≤ ginghamSum R N G + 2*(d:ℝ)^4*∑ z ∈ G, sarcenetMax N R d z ^ 2 := by
      rw [ginghamSum,mul_sum,mul_sum,← sum_add_distrib]
      exact sum_le_sum fun z _ => alpaca_product l (alpaca_mark n e z) (alpaca_mark n f z)
    _ ≤ _ := by linarith only [alpaca_gross n v,SarcenetLaw.worst a n l s v]

noncomputable def alpacaSum (F₁ F₂ : ℕ → ℝ) (G : Finset ℕ) :=
  ∑ z ∈ G, F₁ z*F₂ z

theorem alpaca_gap (a : SarcenetLaw D Y)
    (n : R ≤ N) (l : 0 < d) (s : 2^(D*d) ≤ R) (v : G ⊆ ginghamRange N)
    (e : AlpacaMark N R d F₁) (f : AlpacaMark N R d F₂) :
    |alpacaSum F₁ F₂ G/(R:ℝ)^2 - ginghamSum R N G/(R:ℝ)^2| ≤ (1+2*Y)/(d:ℝ)^2 := by
  have r : 0 < R := lt_of_lt_of_le (by positivity) s
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (R:ℝ)^2),
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((d:ℝ)^2),
    alpacaSum,ginghamSum,← sum_sub_distrib]
  exact (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)).trans
    (alpaca_finite a n l s v e f)

end CollatzConjecture.Ceiling.TernaryAgreementLimit

namespace CollatzConjecture.Ceiling.TernaryAgreementLimit
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors CommonOrbitPower EntranceClassEquidistribution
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

variable {F₁ F₂ : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
variable {W₀ : ℕ → ℕ → Prop}

def alpacaDepth (D N : ℕ) := Nat.log 2 N / D

def AlpacaSelection (D : ℕ) (g : ℕ → ℕ → ℝ) :=
  ∀ N, AlpacaMark N N (alpacaDepth D N) (g N)

lemma alpaca_size (p : 0 < N) (D : ℕ) : 2^(D*alpacaDepth D N) ≤ N :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_div_le (Nat.log 2 N) D)).trans
    (Nat.pow_log_le_self _ p.ne')

lemma alpaca_depth (h : 0 < D) : Tendsto (alpacaDepth D) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro m
  filter_upwards [eventually_ge_atTop (2^(m*D))] with N p
  exact (Nat.le_div_iff_mul_le h).mpr (Nat.le_log_of_pow_le (by decide) p)

lemma alpaca_small (h : 0 < D) (Y : ℝ) :
    Tendsto (fun N => (1+2*Y)/(alpacaDepth D N:ℝ)^2) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.comp (alpaca_depth h)))

end CollatzConjecture.Ceiling.TernaryAgreementLimit

namespace CollatzConjecture.Ceiling.TernaryAgreementLimit
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors CommonOrbitPower EntranceClassEquidistribution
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

variable {g₁ g₂ : ℕ → ℕ → ℝ} {S₀ : ℕ → Finset ℕ}
variable {F₁ F₂ : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
variable {W₀ : ℕ → ℕ → Prop}

lemma alpaca_transfer (a : SarcenetLaw D Y)
    (e : AlpacaSelection D g₁) (f : AlpacaSelection D g₂)
    (v : ∀ N, S₀ N ⊆ ginghamRange N)
    (b : Tendsto (fun N => ginghamSum N N (S₀ N)/(N:ℝ)^2) atTop (𝓝 X)) :
    Tendsto (fun N => alpacaSum (g₁ N) (g₂ N) (S₀ N)/(N:ℝ)^2) atTop (𝓝 X) := by
  let h := fun N => alpacaSum (g₁ N) (g₂ N) (S₀ N)/(N:ℝ)^2 - ginghamSum N N (S₀ N)/(N:ℝ)^2
  have t : Tendsto h atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (alpaca_small a.scale Y)
    filter_upwards [eventually_gt_atTop 0,(alpaca_depth a.scale).eventually (eventually_gt_atTop 0)]
      with N u l
    exact alpaca_gap a le_rfl l (alpaca_size u _) (v N) (e N) (f N)
  have w := t.add b
  rw [zero_add] at w
  exact w.congr fun N => by unfold h;rw [sub_add_cancel]

lemma alpaca_outer (N : ℕ) : ginghamOuter N ⊆ ginghamRange N :=
  (filter_subset ..).trans (erase_subset ..)

lemma alpaca_inner (N : ℕ) : ginghamInner N ⊆ ginghamRange N :=
  (filter_subset ..).trans (erase_subset ..)

end CollatzConjecture.Ceiling.TernaryAgreementLimit

namespace CollatzConjecture.Ceiling.TernaryAgreementLimit
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors CommonOrbitPower EntranceClassEquidistribution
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

variable {g₁ g₂ : ℕ → ℕ → ℝ} {S₀ : ℕ → Finset ℕ}
variable {F₁ F₂ : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
variable {W₀ : ℕ → ℕ → Prop}

/-- Exterior payments sample the mass of infinite common paths. -/
theorem alpaca_escape (a : SarcenetLaw D Y) (g : CommonLaw μ)
    (e : AlpacaSelection D g₁) (f : AlpacaSelection D g₂) :
    Tendsto (fun N => alpacaSum (g₁ N) (g₂ N) (ginghamOuter N)/(N:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * μ Set.Infinite)) :=
  alpaca_transfer a e f alpaca_outer (gingham_escape g)

/-- Interior payments away from 4 sample stems into foreign cycles. -/
theorem alpaca_foreign (a : SarcenetLaw D Y) (g : CommonLaw μ)
    (e : AlpacaSelection D g₁) (f : AlpacaSelection D g₂) :
    Tendsto (fun N => alpacaSum (g₁ N) (g₂ N) (ginghamInner N)/(N:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * μ OtherFork)) :=
  alpaca_transfer a e f alpaca_inner (gingham_foreign g)

noncomputable def alpacaScore (g₁ g₂ : ℕ → ℕ → ℝ) (N : ℕ) :=
  (alpacaSum (g₁ N) (g₂ N) (ginghamOuter N) +
    2*alpacaSum (g₁ N) (g₂ N) (ginghamInner N))/(N:ℝ)^2

theorem alpaca_weighted (a : SarcenetLaw D Y) (g : CommonLaw μ)
    (e : AlpacaSelection D g₁) (f : AlpacaSelection D g₂) :
    Tendsto (alpacaScore g₁ g₂) atTop (𝓝 (crestConstant^2 * obstruction μ)) := by
  have b := (alpaca_escape a g e f).add ((alpaca_foreign a g e f).const_mul 2)
  rw [show crestConstant^2*μ Set.Infinite + 2*(crestConstant^2*μ OtherFork) =
    crestConstant^2*obstruction μ by unfold obstruction;ring] at b
  exact b.congr fun N => by rw [← mul_div_assoc,← add_div];rfl

end CollatzConjecture.Ceiling.TernaryAgreementLimit

namespace CollatzConjecture.Ceiling.TernaryAgreementLimit
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors CommonOrbitPower EntranceClassEquidistribution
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

variable {g₁ g₂ : ℕ → ℕ → ℝ} {S₀ : ℕ → Finset ℕ}
variable {F₁ F₂ : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
variable {W₀ : ℕ → ℕ → Prop}

/-- The selected collision sums test exactly the original two
obstructions. One may use different selections at every ceiling,
at every row and on the two arms. -/
theorem alpaca_iff (a : SarcenetLaw D Y)
    (e : AlpacaSelection D g₁) (f : AlpacaSelection D g₂) :
    Tendsto (alpacaScore g₁ g₂) atTop (𝓝 0) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n=1 := by
  obtain ⟨μ,g⟩ := common_law
  have b := alpaca_weighted a g e f
  have r : 0 < crestConstant := lt_of_lt_of_le (by norm_num) crest_constant_bounds.1
  rw [← obstruction_zero_iff g]
  constructor
  · intro l
    exact (mul_eq_zero.mp (tendsto_nhds_unique b l)).resolve_left (by positivity)
  intro h
  rwa [h,mul_zero] at b

theorem alpaca_test :
    ∃ D : ℕ, 0 < D ∧ ∀ g₁ g₂, AlpacaSelection D g₁ → AlpacaSelection D g₂ →
      (Tendsto (alpacaScore g₁ g₂) atTop (𝓝 0) ↔
        ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n=1) := by
  obtain ⟨D,Y,a⟩ := sarcenet_law
  exact ⟨D,a.scale,fun _ _ e f => alpaca_iff a e f⟩

end CollatzConjecture.Ceiling.TernaryAgreementLimit

namespace CollatzConjecture.Ceiling.TernaryAgreementLimit
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors CommonOrbitPower EntranceClassEquidistribution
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

variable {g₁ g₂ : ℕ → ℕ → ℝ} {S₀ : ℕ → Finset ℕ}
variable {F₁ F₂ : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
variable {W₀ : ℕ → ℕ → Prop}

/-- A concrete pair of disjoint classes once the depth is positive.
No knowledge of the orbit or of the optimal class is required. -/
noncomputable def alpacaZero (D N z : ℕ) :=
  alpacaSelected N N z (alpacaDepth D N) 0

noncomputable def alpacaLast (D N z : ℕ) :=
  alpacaSelected N N z (alpacaDepth D N) (3^(alpacaDepth D N)-1)

lemma alpaca_zero (D : ℕ) : AlpacaSelection D (alpacaZero D) := by
  intro N z
  exact ⟨_,0,le_rfl,by positivity,rfl⟩

lemma alpaca_last (D : ℕ) : AlpacaSelection D (alpacaLast D) := by
  intro N z
  exact ⟨_,3^(alpacaDepth D N)-1,le_rfl,Nat.sub_lt (by positivity) (by decide),rfl⟩

theorem alpaca_sparse :
    ∃ D : ℕ, 0 < D ∧
      (Tendsto (alpacaScore (alpacaZero D) (alpacaLast D)) atTop (𝓝 0) ↔
        ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n=1) := by
  obtain ⟨D,Y,a⟩ := sarcenet_law
  exact ⟨D,a.scale,alpaca_iff a (alpaca_zero D) (alpaca_last D)⟩

end CollatzConjecture.Ceiling.TernaryAgreementLimit
