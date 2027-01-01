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
# One partner per launch, with arbitrary post-selection

First step of Matthew Hart's general post 20abf2aa. At a fixed
ordinary ceiling N use R <= N launches and q = 3^p trit classes.
Each residue predicts an arbitrary label.

* rayon_exact counts one match per launch when the prediction
  equals the actual payment in a specified set.
* rayon_weighted bounds the squared total error by the sum of
  squares of the prediction counts times Y R^2 / d^4 after
  clearing the factor q, for p <= d and 2^(D*d) <= R.
* rayon_pairs specializes to the labels of the q positive
  partners in arbitrary order. Their observed counts determine
  the comparison product.
* rayon_original uses Hart's partner 1 + ((x - 1) % q).

There is no estimate on the size of the comparison product here.
-/

namespace CollatzConjecture.Ceiling.OnePartnerCounts
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast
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

variable {τ : ℕ → ℕ}

/-- The residues which predict payment at z. -/
def rayonPool (p : ℕ) (τ : ℕ → ℕ) (z : ℕ) :=
  (range (3^p)).filter fun a => τ a = z

noncomputable def rayonMass (p : ℕ) (τ : ℕ → ℕ) (z : ℕ) : ℝ :=
  (rayonPool p τ z).card

/-- Count actual matches by the launch residue. There is no
rescaling and no sampling restriction on the launch x in [1,R]. -/
noncomputable def rayonMatch (N R p : ℕ) (τ : ℕ → ℕ) (z : ℕ) :=
  ∑ a ∈ rayonPool p τ z, ((ninonSlice p a (bengalineBox N R z)).card:ℝ)

noncomputable def rayonChange (N R p : ℕ) (τ : ℕ → ℕ) (z : ℕ) :=
  3^p*rayonMatch N R p τ z - rayonMass p τ z*ginghamBill R N z

lemma rayon_row (n : R ≤ N) (e : p ≤ d) (τ : ℕ → ℕ) (z : ℕ) :
    |rayonChange N R p τ z| ≤ rayonMass p τ z * sarcenetMax N R d z := by
  calc
    _ = |∑ a ∈ rayonPool p τ z, shantungDifference (bengalineBox N R z) p a| := by
      simp only [rayonChange,rayonMatch,rayonMass,shantungDifference,bengaline_count n,
        sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      refine (abs_sum_le_sum_abs ..).trans ?_
      simpa only [sum_const,nsmul_eq_mul,rayonMass] using
        (sum_le_sum (s:=rayonPool p τ z) fun a u =>
          sarcenet_le e (mem_range.mp (mem_filter.mp u).1) N R z)

end CollatzConjecture.Ceiling.OnePartnerCounts

namespace CollatzConjecture.Ceiling.OnePartnerCounts
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast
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

lemma rayon_mass (p : ℕ) (τ : ℕ → ℕ) (G : Finset ℕ) :
    (∑ z ∈ G, rayonMass p τ z) ≤ (3:ℝ)^p := by
  simp only [rayonMass,rayonPool,← sum_boole]
  rw [sum_comm]
  simp_rw [sum_ite_eq]
  have v := sum_le_sum (s:=range (3^p)) fun x _ =>
    (show (if τ x ∈ G then (1:ℝ) else 0) ≤ 1 by split <;> simp)
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat] using v

lemma rayon_match (N R p : ℕ) (τ : ℕ → ℕ) (z : ℕ) :
    rayonMatch N R p τ z =
      (((bengalineBox N R z).filter fun x => τ (x%3^p) = z).card:ℝ) := by
  simp only [rayonMatch,ninonSlice,← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq]
  simp only [rayonPool,mem_filter,mem_range,Nat.mod_lt _ (by positivity : 0 < 3^p),true_and]

/-- Every launch takes a single prediction, including at the class zero. -/
theorem rayon_exact (n : R ≤ N) (v : G ⊆ ginghamRange N) (p : ℕ) (τ : ℕ → ℕ) :
    (∑ z ∈ G, rayonMatch N R p τ z) =
    ((population (fun x => τ (x%3^p) ∈ G ∧ kashaLabel N x = τ (x%3^p)) R).card:ℝ) := by
  have t (z : ℕ) (e : z ∈ G) :
      rayonMatch N R p τ z =
      (((Icc 1 R).filter fun x => τ (x%3^p) = z ∧ kashaLabel N x = τ (x%3^p)).card:ℝ) := by
    rw [rayon_match]
    congr 2
    ext x
    simp only [mem_filter,bengaline_mem]
    obtain d|d := eq_or_ne (τ (x%3^p)) z
    · by_cases j : x ∈ Icc 1 R
      · simp only [d,kasha_label (v e),j,(mem_Icc.mp j).2.trans n,true_and,and_true]
      simp only [j,false_and]
    simp [d]
  rw [sum_congr rfl t]
  simp only [population,← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : kashaLabel N x = τ (x%3^p)
  · simp only [a,and_true,sum_ite_eq]
  simp [a]

end CollatzConjecture.Ceiling.OnePartnerCounts

namespace CollatzConjecture.Ceiling.OnePartnerCounts
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast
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

/-- The extra factor is the unnormalized collision mass of the
predictions. Only labels in G are charged in this factor. -/
theorem rayon_weighted (h : SarcenetLaw D Y)
    (n : R ≤ N) (l : 0 < d) (s : 2^(D*d) ≤ R) (v : G ⊆ ginghamRange N)
    (e : p ≤ d) (τ : ℕ → ℕ) :
    (d:ℝ)^4*(∑ z ∈ G, |rayonChange N R p τ z|)^2 ≤
      (∑ z ∈ G, rayonMass p τ z ^ 2) * (Y*(R:ℝ)^2) := by
  calc
    _ ≤ (d:ℝ)^4*((∑ z ∈ G, rayonMass p τ z ^ 2) *
        ∑ z ∈ G, sarcenetMax N R d z ^ 2) := by
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
        (sum_le_sum fun z (_ : z ∈ G) => rayon_row n e τ z) 2).trans
          (sum_mul_sq_le_sq_mul_sq ..)) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (SarcenetLaw.worst h n l s v) (by positivity)

lemma rayon_uniform (h : SarcenetLaw D Y)
    (n : R ≤ N) (l : 0 < d) (s : 2^(D*d) ≤ R) (v : G ⊆ ginghamRange N)
    (e : p ≤ d) (τ : ℕ → ℕ) :
    (d:ℝ)^2*(∑ z ∈ G, |rayonChange N R p τ z|) ≤
      3^p*(1+Y)*(R:ℝ) := by
  have b : 0 ≤ Y := h.cost.le
  have t := rayon_weighted h n l s v e τ
  have f : (∑ z ∈ G, rayonMass p τ z ^ 2) ≤ ((3:ℝ)^p)^2 := by
    refine (sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)).trans ?_
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _) (rayon_mass p τ G) 2
  have w : Y ≤ (1+Y)^2 := by nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul]
  exact ((t.trans (mul_le_mul_of_nonneg_right f (by positivity))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w (by positivity))
      (by positivity))).trans_eq (by ring)

end CollatzConjecture.Ceiling.OnePartnerCounts

namespace CollatzConjecture.Ceiling.OnePartnerCounts
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast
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

/-- The selected match frequency. A launch is tested once, against
the label predicted by its own trit class. -/
noncomputable def rayonFreq (N R p : ℕ) (τ : ℕ → ℕ) (G : Finset ℕ) :=
  ((population (fun x => τ (x%3^p) ∈ G ∧ kashaLabel N x = τ (x%3^p)) R).card:ℝ) / R

noncomputable def rayonMix (N R p : ℕ) (τ : ℕ → ℕ) (G : Finset ℕ) :=
  (∑ z ∈ G, rayonMass p τ z * ginghamBill R N z) / (3^p*(R:ℝ))

theorem rayon_predict (h : SarcenetLaw D Y)
    (n : R ≤ N) (l : 0 < d) (s : 2^(D*d) ≤ R) (v : G ⊆ ginghamRange N)
    (e : p ≤ d) (τ : ℕ → ℕ) :
    |rayonFreq N R p τ G - rayonMix N R p τ G| ≤ (1+Y)/(d:ℝ)^2 := by
  have r : 0 < R := lt_of_lt_of_le (by positivity) s
  rw [rayonFreq,← rayon_exact n v,rayonMix,← mul_div_mul_left _ _ (by positivity : 0 < (3:ℝ)^p).ne',
    ← sub_div,abs_div,abs_of_pos (by positivity : 0 < (3:ℝ)^p*R),
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((d:ℝ)^2),
    mul_sum,← sum_sub_distrib]
  exact ((mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)).trans
    (rayon_uniform h n l s v e τ)).trans_eq (by ring)

end CollatzConjecture.Ceiling.OnePartnerCounts

namespace CollatzConjecture.Ceiling.OnePartnerCounts
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast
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

/-- Arbitrary permutation of the q positive representatives, indexed
by the residues 0,...,q-1. -/
def RayonSchedule (q : ℕ) (σ : ℕ → ℕ) :=
  Set.BijOn σ (↑(range q)) (↑(Icc 1 q))

def rayonBase (q a : ℕ) := if a=0 then q else a

lemma rayon_base (v : 0 < q) : RayonSchedule q (rayonBase q) := by
  refine ⟨?_,?_,?_⟩
  · intro a t
    change a ∈ range q at t
    change rayonBase q a ∈ Icc 1 q
    simp only [mem_Icc,rayonBase,mem_range] at *
    split <;> omega
  · intro a t b u k
    change a ∈ range q at t
    change b ∈ range q at u
    simp only [rayonBase,mem_range] at *
    split_ifs at k <;> omega
  intro y t
  change y ∈ Icc 1 q at t
  rcases eq_or_lt_of_le (mem_Icc.mp t).2 with rfl|b
  · exact ⟨0,mem_range.mpr v,by simp [rayonBase]⟩
  exact ⟨y,mem_range.mpr b,ite_eq_right (by have := (mem_Icc.mp t).1;omega)⟩

lemma rayon_residue (v : 0 < q) (e : 0 < x) :
    rayonBase q (x%q) = 1+((x-1)%q) := by
  have a : x%q = ((x-1)%q+1)%q := by
    rw [Nat.mod_add_mod,Nat.sub_add_cancel e]
  have b := Nat.mod_lt (x-1) v
  rw [a,rayonBase]
  by_cases f : (x-1)%q+1=q
  · rw [f,Nat.mod_self,ite_eq_left rfl]
    omega
  rw [Nat.mod_eq_of_lt (by omega : (x-1)%q+1 < q),ite_eq_right (by omega)]
  omega

end CollatzConjecture.Ceiling.OnePartnerCounts

namespace CollatzConjecture.Ceiling.OnePartnerCounts
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast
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

variable {σ : ℕ → ℕ}

lemma rayon_column (b : RayonSchedule q σ) (u : q ≤ N) (v : z ∈ ginghamRange N) :
    (((range q).filter fun a => kashaLabel N (σ a) = z).card:ℝ) = ginghamBill q N z := by
  rw [bengaline_count u,bengalineBox,population,← sum_boole,← sum_boole]
  refine sum_bij (fun i _ => σ i) b.1 (fun _ f _ g => b.2.1 f g) ?_ ?_
  · intro j e
    obtain ⟨i,t,h⟩ := b.2.2 e
    exact ⟨i,t,h⟩
  intro i e
  have t : σ i ∈ Icc 1 q := b.1 e
  simp only [kasha_label v,(mem_Icc.mp t).2.trans u,true_and]

noncomputable def rayonCross (N R q : ℕ) (G : Finset ℕ) :=
  (∑ z ∈ G, ginghamBill q N z * ginghamBill R N z) / ((q:ℝ)*R)

/-- In particular one may permute the q partners after reading all
the counts. No randomness is used. -/
theorem rayon_pairs (h : SarcenetLaw D Y)
    (n : R ≤ N) (l : 0 < d) (s : 2^(D*d) ≤ R) (v : G ⊆ ginghamRange N)
    (e : p ≤ d) (u : 3^p ≤ N) (b : RayonSchedule (3^p) σ) :
    |rayonFreq N R p (kashaLabel N ∘ σ) G - rayonCross N R (3^p) G| ≤ (1+Y)/(d:ℝ)^2 := by
  have a : rayonMix N R p (kashaLabel N ∘ σ) G = rayonCross N R (3^p) G := by
    rw [rayonMix,rayonCross,Nat.cast_pow,Nat.cast_ofNat]
    congr 1
    exact sum_congr rfl fun z t => congrArg (· * ginghamBill R N z) (rayon_column b u (v t))
  rw [← a]
  exact rayon_predict h n l s v e _

end CollatzConjecture.Ceiling.OnePartnerCounts

namespace CollatzConjecture.Ceiling.OnePartnerCounts
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast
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

/-- Hart's literal representative, one per launch. -/
noncomputable def rayonHart (N R q : ℕ) (G : Finset ℕ) :=
  ((population (fun x => kashaLabel N (1+((x-1)%q)) ∈ G ∧
    kashaLabel N x = kashaLabel N (1+((x-1)%q))) R).card:ℝ) / R

lemma rayon_hart (N R p : ℕ) (G : Finset ℕ) :
    rayonHart N R (3^p) G =
      rayonFreq N R p (kashaLabel N ∘ rayonBase (3^p)) G := by
  unfold rayonHart rayonFreq population
  congr 3
  ext x
  simp only [mem_filter]
  by_cases t : x ∈ Icc 1 R
  · simp only [Function.comp_apply,rayon_residue (by positivity : 0 < 3^p)
      (show 0 < x from (mem_Icc.mp t).1)]
  simp [t]

theorem rayon_original :
    ∃ D : ℕ, ∃ Y : ℝ, 0 < D ∧ 0 < Y ∧ ∀ N R d p : ℕ,
    R ≤ N → 0 < d → 2^(D*d) ≤ R → p ≤ d → 3^p ≤ N →
    ∀ G ⊆ ginghamRange N,
    |rayonHart N R (3^p) G - rayonCross N R (3^p) G| ≤ (1+Y)/(d:ℝ)^2 := by
  obtain ⟨D,Y,h⟩ := sarcenet_law
  refine ⟨D,Y,h.scale,h.cost,fun N R d p n l s e u G v => ?_⟩
  rw [rayon_hart]
  exact rayon_pairs h n l s v e u (rayon_base (by positivity))

end CollatzConjecture.Ceiling.OnePartnerCounts
