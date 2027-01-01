import Collatz.Community.Ledger.OrientedHarmonicMass
import Collatz.Community.Ledger.HartSqrtSavingRoute
import Collatz.Community.Ledger.DiagonalVisibility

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
# A cumulative square-root obstruction in one orientation

This is a continuation of Anton Shakov n-221245c85d and Matthew Hart
n-68676185e9 Part IV and the project's #501 proof. Adapts the proofs
of AdjSqrtDilation (event_le and dilation_count), AdjSqrtChain
(step_le, chain_of_step and chain), AdjSqrtRate and AdjSqrtLabelBlind
of the community's lean-15b24a1b4fab, as noted below. Uses the finite
boundary density theorem in UniformPassagePower and DiagonalVisibility.

* chive_choose, chive_step. At each scale choose how many steps to
  take by averaging over a proportional window. For each fixed offset
  of the odd count, the selected scales have distinct binary logs.
* chive_exceed. For any finitely defective binary colouring with both
  colours of positive upper density, and every 0 <= p < 1/2, the sum
  of the first k adjacent octave rates is not O(k^p).
* chive_oriented. The same lower obstruction holds for the harmonic
  sum of true to false crossings below 2^k, for every pair with
  distinct normalizations, by OrientedHarmonicMass.
* chive_diverges. The sum still diverges with each term discounted
  by (1 + floor(log2 n))^p. chive_failure applies the lower bound
  under failure of either open step.

Neither an endpoint estimate nor an upper bound is asserted.
-/

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- The normalized cumulative adjacent count at 2^k, including x=0. -/
noncomputable def chiveAdj (g : ℕ → Bool) (k : ℕ) :=
  (adjCount g 0 (2^k):ℝ) / 2^k

lemma chive_pos (g : ℕ → Bool) (k : ℕ) : 0 ≤ chiveAdj g k := by
  unfold chiveAdj
  positivity

lemma chive_le (g : ℕ → Bool) (k : ℕ) : chiveAdj g k ≤ maceAll g k + (1/2:ℝ)^k := by
  unfold chiveAdj maceAll adjCount adjChanges
  rw [div_pow,one_pow,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have f : (Ico 0 (2^k)).filter (fun x => g x ≠ g (x+1)) ⊆
      (Icc 1 (2^k)).filter (fun x => g x ≠ g (x+1)) ∪ {0} := by
    intro x e
    simp only [mem_filter,mem_union,mem_singleton,mem_Icc,mem_Ico] at e ⊢
    by_cases h : x = 0
    · exact Or.inr h
    exact Or.inl ⟨⟨by omega,e.1.2.le⟩,e.2⟩
  have v := (card_le_card f).trans (card_union_le _ _)
  rw [card_singleton] at v
  exact_mod_cast v

lemma chive_sum (g : ℕ → Bool) (N : ℕ) :
    ∑ i ∈ range N, chiveAdj g i ≤ (∑ i ∈ range N, adjRate g i) + (2*maceAll g 0 + 4) := by
  have t := sum_le_sum (s:=range N) fun i _ => chive_le g i
  rw [sum_add_distrib] at t
  have a : ∑ i ∈ range N, (1/2:ℝ)^i ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    rw [div_le_iff_of_neg (by norm_num : 1/2-1 < (0:ℝ))]
    linarith only [show 0 ≤ (1/2:ℝ)^N by positivity]
  linarith only [t,a,mace_all_sum g N]

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- Upper endpoint of a level and an octave comfortably containing
all its tested adjacent changes. -/
def chivePoint (h ℓ Z : ℕ) := 3^ℓ * Z / 4^h
def chiveLog (h ℓ Z : ℕ) := Nat.log 2 (chivePoint h ℓ Z) + 3

lemma chive_point {Z : ℕ} (d : (D+1)*4^h ≤ Z) (ℓ : ℕ) : D+1 ≤ chivePoint h ℓ Z := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  exact d.trans (Nat.le_mul_of_pos_left _ (by positivity))

lemma chive_room {Z : ℕ} (d : (D+1)*4^h ≤ Z) (ℓ : ℕ) :
    4 * chivePoint h ℓ Z ≤ 2^chiveLog h ℓ Z ∧
    2^chiveLog h ℓ Z ≤ 8 * chivePoint h ℓ Z := by
  let a := chivePoint h ℓ Z
  have p : a ≠ 0 := by have t : D+1 ≤ a := chive_point d ℓ;omega
  have f := Nat.pow_log_le_self 2 p
  have g := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  rw [pow_succ] at g
  change 4*a ≤ 2^(Nat.log 2 a+3) ∧ 2^(Nat.log 2 a+3) ≤ 8*a
  rw [pow_add]
  omega

lemma chive_fib {Z : ℕ} (w : 3^ℓ ≤ 4^h) :
    (4^h / 3^ℓ + 2) * chivePoint h ℓ Z ≤ 3 * Z := by
  have p : 0 < 4^h := by positivity
  have a : chivePoint h ℓ Z * 4^h ≤ 3^ℓ * Z := Nat.div_mul_le_self _ _
  have f : chivePoint h ℓ Z ≤ Z := by
    apply Nat.le_of_mul_le_mul_right _ p
    rw [mul_comm Z]
    exact a.trans (Nat.mul_le_mul_right _ w)
  have g : (4^h / 3^ℓ) * chivePoint h ℓ Z ≤ Z := by
    apply Nat.le_of_mul_le_mul_right _ p
    rw [Nat.mul_assoc,mul_comm Z]
    refine le_trans (Nat.mul_le_mul_left _ a) ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  rw [Nat.add_mul]
  omega

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- Local version of AdjSqrtDilation.event_le (project lean-15b24a1b4fab).
Charge this level to the cumulative count at its actual image scale. -/
theorem chive_event {g : ℕ → Bool}
    (h ℓ c e Z Z₀ D : ℕ) (hc1 : 1 ≤ c) (hc3 : c ≤ 3) (he : e ≤ D) (hℓ : 3 ^ ℓ ≤ 4 ^ h)
    (hZ : (D + 1) * 4 ^ h ≤ Z) :
    ((((range Z).filter (fun x => Z₀ ≤ x)).filter
      (fun x => adj g (c * (3 ^ ℓ * x / 4 ^ h) + e))).card : ℝ) ≤
      24 * chiveAdj g (chiveLog h ℓ Z) * Z := by
  have hpos : 0 < 4 ^ h := by positivity
  have h3pos : 0 < 3 ^ ℓ := by positivity
  have hcount : (((range Z).filter (fun x => Z₀ ≤ x)).filter
      (fun x => adj g (c * (3 ^ ℓ * x / 4 ^ h) + e))).card
      ≤ (4 ^ h / 3 ^ ℓ + 2) * adjCount g 0 (2^chiveLog h ℓ Z) := by
    unfold adjCount
    apply card_le_mul_card_image_of_maps_to (f := fun x => c * (3 ^ ℓ * x / 4 ^ h) + e)
    · intro x hx
      simp only [mem_filter, mem_range, mem_Ico] at hx ⊢
      obtain ⟨⟨hxZ, _⟩, hadj⟩ := hx
      refine ⟨⟨?_, ?_⟩, hadj⟩
      · exact Nat.zero_le _
      · have : 3 ^ ℓ * x / 4 ^ h ≤ 3 ^ ℓ * Z / 4 ^ h :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hxZ.le)
        have uc := Nat.mul_le_mul hc3 this
        have v := chive_point hZ ℓ
        have r := (chive_room hZ ℓ).1
        change c * (3^ℓ * x / 4^h) ≤ 3 * chivePoint h ℓ Z at uc
        omega
    · intro y _
      calc ((((range Z).filter (fun x => Z₀ ≤ x)).filter
            (fun x => adj g (c * (3 ^ ℓ * x / 4 ^ h) + e))).filter
            (fun x => c * (3 ^ ℓ * x / 4 ^ h) + e = y)).card
          ≤ ((((range Z).filter (fun x => Z₀ ≤ x)).filter
            (fun x => adj g (c * (3 ^ ℓ * x / 4 ^ h) + e))).filter
            (fun x => 3 ^ ℓ * x / 4 ^ h = (y - e) / c)).card := by
            apply card_le_card
            intro x hx
            simp only [mem_filter] at hx ⊢
            refine ⟨hx.1, ?_⟩
            rw [← hx.2, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
        _ ≤ 4 ^ h / 3 ^ ℓ + 2 := card_fibre_le _ _ _ h3pos hpos _
  have hm := Nat.mul_le_mul_left (4^h / 3^ℓ + 2) (chive_room hZ ℓ).2
  have ht := chive_fib (Z:=Z) hℓ
  have hn : (4^h / 3^ℓ + 2) * 2^chiveLog h ℓ Z ≤ 24*Z := by
    rw [mul_left_comm _ 8] at hm
    omega
  have u := Nat.cast_le (α:=ℝ) |>.mpr hn
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat] at u
  refine (Nat.cast_le.mpr hcount).trans ?_
  rw [Nat.cast_mul]
  have t := mul_le_mul_of_nonneg_right u (chive_pos g (chiveLog h ℓ Z))
  rw [mul_right_comm _ (Z:ℝ)] at t
  refine le_trans (le_of_eq ?_) t
  unfold chiveAdj
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity)]

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

noncomputable def chiveBand (g : ℕ → Bool) (Z h T : ℕ) :=
  ∑ ℓ ∈ Icc (h-T) (h+T), chiveAdj g (chiveLog h ℓ Z)

lemma chive_band (g : ℕ → Bool) (Z h T : ℕ) : 0 ≤ chiveBand g Z h T :=
  sum_nonneg fun _ _ => chive_pos ..

set_option maxHeartbeats 1200000 in
/-- Adaptation of AdjSqrtDilation.dilation_count (lean-15b24a1b4fab).
Retain the sum of the actual image-scale adjacency rates across
levels, instead of using a uniform worst-case rate. -/
theorem chive_dilation {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀)
    (h T D Z : ℕ) (hT0 : 0 < T) (hT : T ≤ h) (h34 : 3 ^ (h + T) ≤ 4 ^ h)
    (hD : 0 < D) (hZ : (D + 1) * 4 ^ h ≤ Z) :
    (Dis g h Z : ℝ)
      ≤ (D₀ + 1) * 4 ^ h + Z * (4 * Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ))
          + 40 / Real.sqrt D + 24 * (D+4) * chiveBand g Z h T) := by
  have hpos : 0 < 4 ^ h := by positivity
  set Z₀ := (D₀ + 1) * 4 ^ h with hZ₀
  set S := (range Z).filter (fun x => Z₀ ≤ x) with hS
  set U0 := (range Z).filter (fun x => x < Z₀) with hU0
  set U1 := (range Z).filter
    (fun x => (T : ℝ) ≤ |(CollatzConjecture.FairLowBits.oddCount (2 * h) (x % 4 ^ h) : ℝ) - ((2 * h : ℕ) : ℝ) / 2|) with hU1
  set U2 := (range Z).filter (fun x => (D : ℝ) < R (2 * h) (x % 4 ^ h)) with hU2
  set U3 := (Ico (h - T) (h + T)).biUnion
    (fun ℓ => S.filter (fun x => Bad3 g (3 ^ ℓ * x / 4 ^ h))) with hU3
  set U4 := (Icc (h - T) (h + T)).biUnion (fun J => (range (D + 1)).biUnion
      (fun e => S.filter (fun x => adj g (1 * (3 ^ J * x / 4 ^ h) + e)))) with hU4
  have hsub : (range Z).filter (fun x => g x ≠ g (3 ^ h * x / 4 ^ h))
      ⊆ U0 ∪ U1 ∪ U2 ∪ U3 ∪ U4 := by
    intro x hx
    rw [mem_filter] at hx
    by_cases hxZ : x < Z₀
    · simp only [mem_union]
      left; left; left; left
      exact mem_filter.mpr ⟨hx.1, hxZ⟩
    · push Not at hxZ
      have hxd : D₀ ≤ x / 4 ^ h := by
        rw [Nat.le_div_iff_mul_le hpos]
        calc D₀ * 4 ^ h ≤ (D₀ + 1) * 4 ^ h := Nat.mul_le_mul_right _ (Nat.le_succ _)
          _ ≤ x := hxZ
      have hxS : x ∈ S := mem_filter.mpr ⟨hx.1, hxZ⟩
      simp only [mem_union]
      rcases bad_cases hg h T D x hT hxd hx.2 with h1 | h2 | ⟨ℓ, hℓ, hb⟩ | ⟨J, hJ, e, he, ha⟩
      · left; left; left; right; exact mem_filter.mpr ⟨hx.1, h1⟩
      · left; left; right; exact mem_filter.mpr ⟨hx.1, h2⟩
      · left; right; exact mem_biUnion.mpr ⟨ℓ, hℓ, mem_filter.mpr ⟨hxS, hb⟩⟩
      · right
        exact mem_biUnion.mpr ⟨J, hJ, mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hxS, ha⟩⟩⟩
  -- the pieces
  have hZ4 : 4 ^ h ≤ Z := le_trans (by nlinarith) hZ
  have hres : ((Z / 4 ^ h + 1 : ℕ) : ℝ) * (4 : ℝ) ^ h ≤ 2 * Z := by
    have : (Z / 4 ^ h + 1) * 4 ^ h ≤ 2 * Z := by
      have := Nat.div_mul_le_self Z (4 ^ h)
      nlinarith
    exact_mod_cast this
  have h4 := two_pow_two_mul h
  have h4r : (2 : ℝ) ^ (2 * h) = 4 ^ h := by rw [pow_mul]; norm_num
  have b0 : (U0.card : ℝ) ≤ Z₀ := by
    have : U0.card ≤ Z₀ := by
      calc U0.card ≤ (range Z₀).card := by
            apply card_le_card
            intro x hx
            simp only [hU0, mem_filter, mem_range] at hx ⊢
            exact hx.2
        _ = Z₀ := card_range _
    exact_mod_cast this
  have b1 : (U1.card : ℝ) ≤ Z * (4 * Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ))) := by
    have hc := card_filter_mod_le (4 ^ h) Z hpos
      (fun r => (T : ℝ) ≤ |(CollatzConjecture.FairLowBits.oddCount (2 * h) r : ℝ) - ((2 * h : ℕ) : ℝ) / 2|)
    have conc := concentration (2 * h) (T : ℝ) (by exact_mod_cast hT0)
    rw [h4, h4r] at conc
    have hexp : 0 ≤ Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ)) := (Real.exp_pos _).le
    calc (U1.card : ℝ) ≤ ((Z / 4 ^ h + 1 : ℕ) : ℝ) * ((range (4 ^ h)).filter
          (fun r => (T : ℝ) ≤ |(CollatzConjecture.FairLowBits.oddCount (2 * h) r : ℝ) - ((2 * h : ℕ) : ℝ) / 2|)).card := by
          exact_mod_cast hc
      _ ≤ ((Z / 4 ^ h + 1 : ℕ) : ℝ) * (2 * (4 : ℝ) ^ h *
            Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left conc (by positivity)
      _ = 2 * (((Z / 4 ^ h + 1 : ℕ) : ℝ) * (4 : ℝ) ^ h) *
            Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ)) := by ring
      _ ≤ 2 * (2 * Z) * Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ)) := by gcongr
      _ = Z * (4 * Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ))) := by ring
  have b2 : (U2.card : ℝ) ≤ Z * (40 / Real.sqrt D) := by
    have hc := card_filter_mod_le (4 ^ h) Z hpos (fun r => (D : ℝ) < R (2 * h) r)
    have mk := card_rem_gt_le (2 * h) (D := (D : ℝ)) (by exact_mod_cast hD)
    rw [h4, h4r] at mk
    have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    calc (U2.card : ℝ) ≤ ((Z / 4 ^ h + 1 : ℕ) : ℝ) *
          ((range (4 ^ h)).filter (fun r => (D : ℝ) < R (2 * h) r)).card := by
          exact_mod_cast hc
      _ ≤ ((Z / 4 ^ h + 1 : ℕ) : ℝ) * (20 * (4 : ℝ) ^ h / Real.sqrt D) :=
          mul_le_mul_of_nonneg_left mk (by positivity)
      _ = 20 * (((Z / 4 ^ h + 1 : ℕ) : ℝ) * (4 : ℝ) ^ h) / Real.sqrt D := by ring
      _ ≤ 20 * (2 * Z) / Real.sqrt D := by gcongr
      _ = Z * (40 / Real.sqrt D) := by ring
  have hℓ34 : ∀ ℓ, ℓ ≤ h + T → 3 ^ ℓ ≤ 4 ^ h := fun ℓ hℓ =>
    le_trans (Nat.pow_le_pow_right (by norm_num) hℓ) h34
  have b3 : (U3.card : ℝ) ≤ 3 * (24 * chiveBand g Z h T * Z) := by
    have hU : U3.card ≤ ∑ ℓ ∈ Ico (h - T) (h + T),
        (S.filter (fun x => Bad3 g (3 ^ ℓ * x / 4 ^ h))).card := card_biUnion_le
    have hterm : ∀ ℓ ∈ Ico (h - T) (h + T),
        ((S.filter (fun x => Bad3 g (3 ^ ℓ * x / 4 ^ h))).card : ℝ) ≤ 3 * (24 * chiveAdj g (chiveLog h ℓ Z) * Z) := by
      intro ℓ hℓ
      rw [mem_Ico] at hℓ
      have e1 := chive_event (g:=g) h ℓ 2 0 Z Z₀ D (by norm_num) (by norm_num) (Nat.zero_le _)
        (hℓ34 ℓ (by omega)) hZ
      have e2 := chive_event (g:=g) h ℓ 3 0 Z Z₀ D (by norm_num) (by norm_num) (Nat.zero_le _)
        (hℓ34 ℓ (by omega)) hZ
      have e3 := chive_event (g:=g) h ℓ 3 1 Z Z₀ D (by norm_num) (by norm_num) (by omega)
        (hℓ34 ℓ (by omega)) hZ
      have hsub3 : S.filter (fun x => Bad3 g (3 ^ ℓ * x / 4 ^ h))
          ⊆ (S.filter (fun x => adj g (2 * (3 ^ ℓ * x / 4 ^ h) + 0)) ∪
            S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 0))) ∪
            S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 1)) := by
        intro x hx
        simp only [mem_filter, mem_union, add_zero] at hx ⊢
        rcases hx.2 with h1 | h1 | h1
        · left; left; exact ⟨hx.1, h1⟩
        · left; right; exact ⟨hx.1, h1⟩
        · right; exact ⟨hx.1, h1⟩
      have := card_le_card hsub3
      have hu : ((S.filter (fun x => adj g (2 * (3 ^ ℓ * x / 4 ^ h) + 0)) ∪
            S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 0))) ∪
            S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 1))).card
          ≤ (S.filter (fun x => adj g (2 * (3 ^ ℓ * x / 4 ^ h) + 0))).card +
            (S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 0))).card +
            (S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 1))).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      have : ((S.filter (fun x => Bad3 g (3 ^ ℓ * x / 4 ^ h))).card : ℝ)
          ≤ (S.filter (fun x => adj g (2 * (3 ^ ℓ * x / 4 ^ h) + 0))).card +
            (S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 0))).card +
            (S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 1))).card := by
        exact_mod_cast this.trans hu
      linarith
    calc (U3.card : ℝ) ≤ ∑ ℓ ∈ Ico (h - T) (h + T),
          ((S.filter (fun x => Bad3 g (3 ^ ℓ * x / 4 ^ h))).card : ℝ) := by exact_mod_cast hU
      _ ≤ ∑ ℓ ∈ Ico (h - T) (h + T),
          3 * (24 * chiveAdj g (chiveLog h ℓ Z) * Z) := sum_le_sum hterm
      _ ≤ ∑ ℓ ∈ Icc (h - T) (h + T),
          3 * (24 * chiveAdj g (chiveLog h ℓ Z) * Z) := by
          refine sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self (fun i _ _ => ?_)
          have := chive_pos g (chiveLog h i Z)
          positivity
      _ = 3 * (24 * chiveBand g Z h T * Z) := by
          rw [← mul_sum,← sum_mul,← mul_sum]
          rfl
  have b4 : (U4.card : ℝ) ≤ (D+1) * (24 * chiveBand g Z h T * Z) := by
    have hU : U4.card ≤ ∑ J ∈ Icc (h - T) (h + T), ∑ e ∈ range (D + 1),
        (S.filter (fun x => adj g (1 * (3 ^ J * x / 4 ^ h) + e))).card :=
      card_biUnion_le.trans (sum_le_sum (fun J _ => card_biUnion_le))
    have hterm : ∀ J ∈ Icc (h - T) (h + T), ∀ e ∈ range (D + 1),
        ((S.filter (fun x => adj g (1 * (3 ^ J * x / 4 ^ h) + e))).card : ℝ) ≤ 24 * chiveAdj g (chiveLog h J Z) * Z := by
      intro J hJ e he
      rw [mem_Icc] at hJ
      rw [mem_range] at he
      exact chive_event (g:=g) h J 1 e Z Z₀ D le_rfl (by norm_num) (by omega)
        (hℓ34 J hJ.2) hZ
    calc (U4.card : ℝ) ≤ ∑ J ∈ Icc (h - T) (h + T), ∑ e ∈ range (D + 1),
          ((S.filter (fun x => adj g (1 * (3 ^ J * x / 4 ^ h) + e))).card : ℝ) := by
          exact_mod_cast hU
      _ ≤ ∑ J ∈ Icc (h - T) (h + T), ∑ _e ∈ range (D + 1),
          24 * chiveAdj g (chiveLog h J Z) * Z :=
          sum_le_sum (fun J hJ => sum_le_sum (fun e he => hterm J hJ e he))
      _ = (D+1) * (24 * chiveBand g Z h T * Z) := by
          simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
          rw [← mul_sum,← sum_mul,← mul_sum]
          rfl
  have htot := card_le_card hsub
  have hun : (U0 ∪ U1 ∪ U2 ∪ U3 ∪ U4).card ≤
      U0.card + U1.card + U2.card + U3.card + U4.card := by
    calc (U0 ∪ U1 ∪ U2 ∪ U3 ∪ U4).card ≤ (U0 ∪ U1 ∪ U2 ∪ U3).card + U4.card := card_union_le _ _
      _ ≤ (U0 ∪ U1 ∪ U2).card + U3.card + U4.card := by
          gcongr; exact card_union_le _ _
      _ ≤ (U0 ∪ U1).card + U2.card + U3.card + U4.card := by
          gcongr; exact card_union_le _ _
      _ ≤ U0.card + U1.card + U2.card + U3.card + U4.card := by
          gcongr; exact card_union_le _ _
  have hreal : (((range Z).filter (fun x => g x ≠ g (3 ^ h * x / 4 ^ h))).card : ℝ) ≤
      U0.card + U1.card + U2.card + U3.card + U4.card := by exact_mod_cast htot.trans hun
  have hZ₀r : (Z₀ : ℝ) = (D₀ + 1) * 4 ^ h := by rw [hZ₀]; push_cast; ring
  rw [hZ₀r] at b0
  change (((range Z).filter (fun x => g x ≠ g (3 ^ h * x / 4 ^ h))).card : ℝ) ≤ _
  linarith only [hreal,b0,b1,b2,b3,b4]

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

lemma chive_three {d : ℕ} (p : 3 ≤ d) : 2*3^d ≤ 4^d := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [pow_add,pow_add,← mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

lemma chive_shift (h ℓ Z d : ℕ) (p : 3 ≤ d) :
    2 * chivePoint (h+d) (ℓ+d) Z ≤ chivePoint h ℓ Z := by
  let a := chivePoint (h+d) (ℓ+d) Z
  have t : a * 4^(h+d) ≤ 3^(ℓ+d) * Z := Nat.div_mul_le_self _ _
  rw [pow_add,pow_add] at t
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4^d)
  calc 2 * a * 4^h * 4^d = 2 * (a * (4^h * 4^d)) := by ring
    _ ≤ 2 * (3^ℓ * 3^d * Z) := Nat.mul_le_mul_left _ t
    _ = (3^ℓ * Z) * (2 * 3^d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (chive_three p)

lemma chive_separate (h ℓ Z d : ℕ) (p : 3 ≤ d) (v : 4^(h+d) ≤ Z) :
    chiveLog (h+d) (ℓ+d) Z < chiveLog h ℓ Z := by
  have w : 0 < chivePoint (h+d) (ℓ+d) Z :=
    chive_point (D:=0) (by simpa using v) (ℓ+d)
  have f := Nat.log_mono_right (b:=2) (chive_shift h ℓ Z d p)
  rw [mul_comm,Nat.log_mul_base (by decide) w.ne'] at f
  unfold chiveLog
  omega

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- Candidate dilations. One index step shrinks the continuous
image by 27/64 at a fixed relative level. -/
def chiveTry (k i : ℕ) := k/4 + 3*i

lemma chive_try (p : i ∈ range (k/36)) :
    k/4 ≤ chiveTry k i ∧ 3*chiveTry k i ≤ k := by
  rw [mem_range] at p
  unfold chiveTry
  omega

lemma chive_pow {Z : ℕ} (a : 2^k ≤ Z) (p : i ∈ range (k/36)) :
    4^(chiveTry k i) ≤ Z := by
  rw [← two_pow_two_mul]
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by have := chive_try p;omega)) a

lemma chive_idx {Z T : ℕ} (a : 2^k ≤ Z) (b : Z < 2^(k+2)) (p : i ∈ range (k/36))
    (v : 20*T ≤ k) (t : j ∈ range (2*T+1)) :
    chiveLog (chiveTry k i) (chiveTry k i-T+j) Z ∈ range (k+5) := by
  have r := chive_try p
  rw [mem_range] at t
  let h := chiveTry k i
  have f : 3^(h-T+j) ≤ 4^h :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show h-T+j ≤ h+T by unfold h;omega))
        (three_pow_le_four_pow (by unfold h;omega))
  have g : chivePoint h (h-T+j) Z ≤ Z := by
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right _ f
  have z : Z ≠ 0 := (lt_of_lt_of_le (by positivity) a).ne'
  have u := (Nat.log_mono_right (b:=2) g).trans_lt (Nat.log_lt_of_lt_pow z b)
  rw [mem_range]
  change Nat.log 2 (chivePoint h (h-T+j) Z)+3 < _
  omega

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

lemma chive_lt {Z T : ℕ} (a : 2^k ≤ Z) (v : 20*T ≤ k) (p : i < m)
    (w : m ∈ range (k/36)) (j : ℕ) :
    chiveLog (chiveTry k m) (chiveTry k m-T+j) Z <
      chiveLog (chiveTry k i) (chiveTry k i-T+j) Z := by
  let d := 3*(m-i)
  have f : chiveTry k m = chiveTry k i + d := by unfold chiveTry d;omega
  have g : chiveTry k m-T+j = chiveTry k i-T+j+d := by unfold chiveTry d;omega
  rw [g,f]
  have u := chive_pow a w
  rw [f] at u
  exact chive_separate _ _ _ _ (by unfold d;omega) u

lemma chive_stripe {Z T : ℕ} (g : ℕ → Bool) (a : 2^k ≤ Z) (b : Z < 2^(k+2))
    (v : 20*T ≤ k) (t : j ∈ range (2*T+1)) :
    ∑ i ∈ range (k/36), chiveAdj g (chiveLog (chiveTry k i) (chiveTry k i-T+j) Z) ≤
      ∑ n ∈ range (k+5), chiveAdj g n := by
  let f i := chiveLog (chiveTry k i) (chiveTry k i-T+j) Z
  have u : Set.InjOn f ↑(range (k/36)) := by
    intro i p m q e
    rcases lt_trichotomy i m with h|h|h
    · exact ((chive_lt a v h q j).ne e.symm).elim
    · exact h
    exact ((chive_lt a v h p j).ne e).elim
  have z : (range (k/36)).image f ⊆ range (k+5) := by
    intro n e
    obtain ⟨i,p,rfl⟩ := mem_image.mp e
    exact chive_idx a b p v t
  have h := sum_le_sum_of_subset_of_nonneg (f:=chiveAdj g) z (fun _ _ _ => chive_pos ..)
  rw [sum_image u] at h
  exact h

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

lemma chive_slide (g : ℕ → Bool) (Z h T : ℕ) (u : T ≤ h) :
    chiveBand g Z h T = ∑ j ∈ range (2*T+1), chiveAdj g (chiveLog h (h-T+j) Z) := by
  have e : Icc (h-T) (h+T) = Ico (h-T) (h+T+1) := by
    ext x
    simp only [mem_Icc,mem_Ico]
    omega
  unfold chiveBand
  rw [e,sum_Ico_eq_sum_range,show h+T+1-(h-T) = 2*T+1 by omega]

lemma chive_average {Z T : ℕ} (g : ℕ → Bool) (a : 2^k ≤ Z) (b : Z < 2^(k+2))
    (v : 20*T ≤ k) :
    ∑ i ∈ range (k/36), chiveBand g Z (chiveTry k i) T ≤
      (2*(T:ℝ)+1) * ∑ n ∈ range (k+5), chiveAdj g n := by
  calc _ = ∑ i ∈ range (k/36), ∑ j ∈ range (2*T+1),
        chiveAdj g (chiveLog (chiveTry k i) (chiveTry k i-T+j) Z) :=
          sum_congr rfl fun i e => chive_slide _ _ _ _ (by have := chive_try e;omega)
    _ ≤ ∑ _j ∈ range (2*T+1), ∑ n ∈ range (k+5), chiveAdj g n := by
          rw [sum_comm]
          exact sum_le_sum fun _ e => chive_stripe g a b v e
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];push_cast;rfl

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- Pigeonhole in h, keeping the complete window of image rates. -/
theorem chive_choose {Z T : ℕ} (g : ℕ → Bool) (a : 2^k ≤ Z) (b : Z < 2^(k+2))
    (p : 72 ≤ k) (v : 20*T ≤ k) :
    ∃ h : ℕ, k/4 ≤ h ∧ 3*h ≤ k ∧
      (k:ℝ) * chiveBand g Z h T ≤
        72 * (2*(T:ℝ)+1) * ∑ n ∈ range (k+5), chiveAdj g n := by
  let f := fun i => chiveBand g Z (chiveTry k i) T
  have t := chive_average g a b v
  obtain ⟨i,u,l⟩ := exists_min_image (range (k/36)) f (nonempty_range_iff.mpr (by omega))
  have w : (k:ℝ) ≤ 72 * ((k/36:ℕ):ℝ) := by exact_mod_cast (show k ≤ 72 * (k/36) by omega)
  refine ⟨chiveTry k i,(chive_try u).1,(chive_try u).2,?_⟩
  have c := sum_le_sum (s:=range (k/36)) (fun j e => l j e)
  rw [sum_const,card_range,nsmul_eq_mul] at c
  have d := mul_le_mul_of_nonneg_right w (chive_band g Z (chiveTry k i) T)
  change ((k/36:ℕ):ℝ) * chiveBand g Z (chiveTry k i) T ≤ _ at c
  linarith only [c.trans t,d]

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- A numerical form of the averaging gain. -/
lemma chive_price {U C b A : ℝ} {D T : ℕ} (a : 1 ≤ U)
    (ck : 0 < (k:ℝ)) (ua : 0 ≤ A)
    (t : (k:ℝ)*b ≤ 72*(2*(T:ℝ)+1)*A)
    (f : A*U^8 ≤ C*Real.sqrt k)
    (d : (2*(T:ℝ)+1)*((D:ℝ)+4) ≤ 48*U^5*Real.sqrt k) :
    ((D:ℝ)+4)*b ≤ 3456*C*(U^2)⁻¹ := by
  have p : 0 < U := by linarith
  have u : A*U^7 ≤ C*Real.sqrt k :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a (by decide : 7 ≤ 8)) ua) f
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ck
  calc _ = (k*b)*(((D:ℝ)+4)*U^2) := by ring
    _ ≤ (72*(2*(T:ℝ)+1)*A)*(((D:ℝ)+4)*U^2) :=
      mul_le_mul_of_nonneg_right t (by positivity)
    _ = ((2*(T:ℝ)+1)*((D:ℝ)+4))*(72*A*U^2) := by ring
    _ ≤ (48*U^5*Real.sqrt k)*(72*A*U^2) :=
      mul_le_mul_of_nonneg_right d (by positivity)
    _ = 3456*Real.sqrt k*(A*U^7) := by ring
    _ ≤ 3456*Real.sqrt k*(C*Real.sqrt k) :=
      mul_le_mul_of_nonneg_left u (by positivity)
    _ = _ := by
      rw [show 3456*Real.sqrt k*(C*Real.sqrt k) =
        (Real.sqrt k)^2*(3456*C) by ring,Real.sq_sqrt ck.le]

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

lemma chive_factor {s T D : ℕ} {U : ℝ} (p : 1 ≤ m) (q : 1 ≤ s) (w : (m:ℝ) ≤ U)
    (r : (s:ℝ) ≤ Real.sqrt k) (t : T = m * (s+1)) (e : D = m^4) :
    (2*(T:ℝ)+1)*((D:ℝ)+4) ≤ 48*U^5*Real.sqrt k := by
  have b := AdjSqrtRate.factor_le p q t e
  have f : (2*T+1)*(D+4) ≤ 48*m^5*s := by
    have d : 0 < D := by rw [e];positivity
    have g : 0 < T := by rw [t];positivity
    nlinarith
  have g : (2*(T:ℝ)+1)*((D:ℝ)+4) ≤ 48*(m:ℝ)^5*s := by exact_mod_cast f
  refine g.trans ?_
  have : 0 ≤ U := (Nat.cast_nonneg _).trans w
  gcongr

lemma chive_first {Z D : ℕ} {U : ℝ} (p : 0 < U) (t : U^2 ≤ (D:ℝ))
    (v : (D+1)*4^h ≤ Z) (D₀ : ℕ) :
    ((D₀:ℝ)+1)*4^h ≤ ((D₀:ℝ)+1)*(U^2)⁻¹*Z := by
  have m : (D:ℝ)*4^h ≤ Z := by
    exact_mod_cast (Nat.mul_le_mul_right (4^h) (Nat.le_succ D)).trans v
  have f : (4:ℝ)^h ≤ Z*(U^2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right t (by positivity)).trans m
  rw [mul_right_comm _ _ (Z:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left f (by positivity)

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- Use a real parameter instead of imposing a power law yet. -/
lemma chive_parameters {U : ℝ} (a : 5 ≤ U) (t : U^8 ≤ (k:ℝ)) :
    ∃ m s : ℕ, 1 ≤ m ∧ 1 ≤ s ∧ (m:ℝ) ≤ U ∧ U^2 ≤ 4*(m:ℝ)^2 ∧ U^2 ≤ ((m^4:ℕ):ℝ) ∧
      (s:ℝ) ≤ Real.sqrt k ∧ k ≤ (s+1)^2 ∧ 20*(m*(s+1)) ≤ k ∧ 5*m^4 ≤ k := by
  let m := ⌊U⌋₊
  let s := Nat.sqrt k
  have p : 0 < U := by linarith
  have u : (m:ℝ) ≤ U := Nat.floor_le p.le
  have g : 5 ≤ m := Nat.le_floor (by exact_mod_cast a)
  have f : U < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have j : 5 ≤ (m:ℝ) := by exact_mod_cast g
  have b : U^2 ≤ 4*(m:ℝ)^2 := by
    have w := pow_le_pow_left₀ p.le (show U ≤ 2*m by linarith) 2
    linarith
  have d : 4*(m:ℝ)^2 ≤ (m:ℝ)^4 := by
    have h : (4:ℝ) ≤ (m:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (m:ℝ))]
  have e : m^8 ≤ k := by
    exact_mod_cast (pow_le_pow_left₀ (by positivity) u 8).trans t
  have r : m^4 ≤ s := by
    apply Nat.le_sqrt.mpr
    rw [show m^4*m^4 = m^8 by ring]
    exact e
  have l : 40*m ≤ m^4 := by
    have z := Nat.pow_le_pow_left g 3
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  have w : 20*(m*(s+1)) ≤ k := by
    refine le_trans ?_ (Nat.sqrt_le k)
    change 20*(m*(s+1)) ≤ s*s
    have i := Nat.mul_le_mul_right s (l.trans r)
    have h : m ≤ m*s := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_add,mul_one]
    linarith
  have n : 5*m^4 ≤ k := by
    refine le_trans ?_ e
    rw [show m^8 = m^4*m^4 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨m,s,by omega,by omega,u,b,by push_cast;exact b.trans d,Real.nat_sqrt_le_real_sqrt,
    by rw [sq];exact (Nat.lt_succ_sqrt k).le,w,n⟩

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

lemma chive_cover {Z : ℕ} (a : 2^k ≤ Z) (p : k/4 ≤ h) (q : 3*h ≤ k) (v : 5*D ≤ k) :
    (D+1)*4^h ≤ Z := by
  have t : D+1 ≤ 2^h := by have : h < 2^h := Nat.lt_two_pow_self;omega
  refine le_trans (Nat.mul_le_mul_right _ t) (le_trans ?_ a)
  rw [← two_pow_two_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)

lemma chive_estimate {Z T D D₀ : ℕ} {U C : ℝ} (hg : FinDefect χ D₀)
    (p : 0 < U) (v : 0 < h) (q : 0 < m) (t : U^2 ≤ 4*(m:ℝ)^2) (z : U^2 ≤ (D:ℝ))
    (l : 0 < T) (r : m^2*h ≤ T^2) (d : D = m^4)
    (u : 5*T ≤ h) (w : (D+1)*4^h ≤ Z)
    (b : ((D:ℝ)+4)*chiveBand χ Z h T ≤ 3456*C*(U^2)⁻¹) :
    (Dis χ h Z : ℝ) ≤ ((D₀:ℝ)+177+82944*C)*(U^2)⁻¹*Z := by
  have f := chive_dilation hg h T D Z l (by omega) (three_pow_le_four_pow u)
    (by rw [d];positivity) w
  have e := exp_term_le p t v r
  have g := sqrt_term_le q p t d
  have s := chive_first p z w D₀
  have a : 4 * Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ))
      + 40 / Real.sqrt D + 24 * (D+4) * chiveBand χ Z h T ≤
      (176 + 82944*C)*(U^2)⁻¹ := by linarith only [e,g,b]
  linarith only [f,s,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg Z)]

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- Choose a dilation controlling both the actual label error and
the centre octave, which will pay for nested floors in the chain. -/
theorem chive_select {Z D₀ : ℕ} {U C : ℝ} (hg : FinDefect χ D₀)
    (a : 2^k ≤ Z) (b : Z < 2^(k+2)) (p : 72 ≤ k) (v : 5 ≤ U) (t : U^8 ≤ (k:ℝ))
    (f : (∑ i ∈ range (k+5), chiveAdj χ i)*U^8 ≤ C*Real.sqrt k) :
    ∃ h : ℕ, k/4 ≤ h ∧ 3*h ≤ k ∧
      (Dis χ h Z : ℝ) ≤ ((D₀:ℝ)+177+82944*C)*(U^2)⁻¹*Z ∧
      chiveAdj χ (chiveLog h h Z) ≤ 3456*C*(U^2)⁻¹ := by
  obtain ⟨m,s,hm,hs,mu,bm,bu,sk,ks,tr,dv⟩ := chive_parameters v t
  let T := m*(s+1)
  let D := m^4
  obtain ⟨h,l,q,w⟩ := chive_choose χ a b p tr
  have up : 0 < U := by linarith
  have b1 := chive_factor hm hs mu sk (rfl : T = m*(s+1)) (rfl : D = m^4)
  have bd := chive_price (by linarith : 1 ≤ U) (by exact_mod_cast (show 0 < k by omega))
    (sum_nonneg fun _ _ => chive_pos ..) w f b1
  refine ⟨h,l,q,?_,?_⟩
  · have z : m^2*h ≤ T^2 := by
      unfold T
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (by omega)
    exact chive_estimate hg up (by omega) hm bm bu (by unfold T;positivity) z rfl
      (by unfold T;omega) (chive_cover a l q dv) bd
  refine le_trans ?_ bd
  have e : chiveAdj χ (chiveLog h h Z) ≤ chiveBand χ Z h T :=
    single_le_sum (f:=fun i => chiveAdj χ (chiveLog h i Z)) (fun _ _ => chive_pos ..)
      (mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩)
  exact e.trans (le_mul_of_one_le_left (chive_band ..)
    (show (1:ℝ) ≤ (D:ℝ)+4 by linarith [Nat.cast_nonneg (α:=ℝ) D]))

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

lemma chive_successor (h x : ℕ) : Q h (x+1) ≤ Q h x + 1 := by
  have p : 0 < 4^h := by positivity
  have v := Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 4) h
  unfold Q
  rw [mul_add,mul_one]
  exact (Nat.div_le_div_right (Nat.add_le_add_left v _)).trans
    (by rw [Nat.add_div_right _ p])

lemma chive_shrink (H X : ℕ) (u : 200 ≤ Nat.log 2 (Q H X))
    (p : Nat.log 2 (Q H X)/4 ≤ h) :
    16*Nat.log 2 (Q (H+h) X) ≤ 15*Nat.log 2 (Q H X) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le p
  let v := H + Nat.log 2 (Q H X)/4
  have e : Q (v+d) X ≤ Q v X := by
    unfold Q
    rw [pow_add (3:ℕ) v d,pow_add (4:ℕ) v d,mul_comm (4^v),← Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_right
    apply Nat.div_le_of_le_mul
    calc 3^v * 3^d * X = 3^d * (3^v * X) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  rw [← Nat.add_assoc]
  exact (Nat.mul_le_mul_left 16 (Nat.log_mono_right e)).trans (scale_step H X u).2

lemma chive_nest (H X h : ℕ) (u : 4^h ≤ Q H X) :
    Q (H+h) X ≤ 2^chiveLog h h (Q H X+1) ∧
    2^chiveLog h h (Q H X+1) ≤ 16*Q (H+h) X := by
  have f : 1 ≤ Q h (Q H X) := chive_point (D:=0) (by simpa using u) h
  have a : Q h (Q H X) ≤ Q h (Q H X+1) := Q_mono h (Nat.le_succ _)
  have b := chive_successor h (Q H X)
  obtain ⟨l,r⟩ := nest H h X
  obtain ⟨t,z⟩ := chive_room (Z:=Q H X+1) (D:=0)
    (h:=h) (by simpa using u.trans (Nat.le_succ _)) h
  change 4*Q h (Q H X+1) ≤ _ at t
  change _ ≤ 8*Q h (Q H X+1) at z
  omega

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

lemma chive_toll {Y R X H : ℕ} {c : ℝ} (p : 0 ≤ c) (u : (Y:ℝ) ≤ c*R)
    {d : ℕ} (v : R ≤ d * Q H X) :
    (((4^H / 3^H + 2)*Y:ℕ):ℝ) ≤ 3*d*c*X := by
  have t : (4^H / 3^H + 2)*R ≤ 3*d*X := by
    have e : (4^H / 3^H + 2)*Q H X ≤ 3*X := by
      rw [add_mul]
      have := fib_mul_le H X
      have := Q_le H X
      linarith [fib_mul_le H X]
    refine le_trans (Nat.mul_le_mul_left _ v) ?_
    rw [mul_left_comm _ d]
    exact (Nat.mul_le_mul_left d e).trans_eq (by ring)
  have f := Nat.cast_le (α:=ℝ) |>.mpr t
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at f
  rw [Nat.cast_mul]
  calc _ ≤ _ := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (4^H / 3^H + 2))
    _ = (((4^H / 3^H + 2:ℕ):ℝ)*R)*c := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right f p).trans_eq (by ring)

lemma chive_count {X L : ℕ} {a : ℝ} (p : X ≤ 2^L) (u : chiveAdj χ L ≤ a) :
    (adjCount χ 0 X : ℝ) ≤ a*((2^L:ℕ):ℝ) := by
  have f : adjCount χ 0 X ≤ adjCount χ 0 (2^L) := by
    apply card_le_card
    exact filter_subset_filter _ (Ico_subset_Ico_right p)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact (Nat.cast_le.mpr f).trans ((div_le_iff₀ (by positivity)).mp u)

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

noncomputable def chiveConst (D₀ : ℕ) (C : ℝ) :=
  6*((D₀:ℝ)+177+82944*C) + 48*3456*C

/-- A single step, chosen to avoid large adjacency spikes, pays
both the displacement and the nesting error in the original metric. -/
theorem chive_step {D₀ : ℕ} {U C : ℝ} (hg : FinDefect χ D₀) (c : 0 ≤ C)
    (H X : ℕ) (e : Nat.log 2 (Q H X) = k)
    (p : 200 ≤ k) (v : 5 ≤ U) (t : U^8 ≤ (k:ℝ))
    (f : (∑ i ∈ range (k+5), chiveAdj χ i)*U^8 ≤ C*Real.sqrt k) :
    ∃ h : ℕ, 16*Nat.log 2 (Q (H+h) X) ≤ 15*k ∧
      (Dis χ (H+h) X : ℝ) ≤ Dis χ H X + chiveConst D₀ C*(U^2)⁻¹*X := by
  have g : Q H X ≠ 0 := by intro z;rw [z,Nat.log_zero_right] at e;omega
  have a : 2^k ≤ Q H X := by rw [← e];exact Nat.pow_log_le_self _ g
  have b : Q H X + 1 < 2^(k+2) := by
    have d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Q H X)
    rw [e] at d
    exact (Nat.succ_le_of_lt d).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (show k+1 < k+2 by omega))
  obtain ⟨h,l,q,w,u⟩ := chive_select hg (a.trans (Nat.le_succ _)) b (by omega) v t f
  refine ⟨h,by rw [← e];exact chive_shrink H X (by omega) (by omega),?_⟩
  have d : 4^h ≤ Q H X := by
    rw [← two_pow_two_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 2*h ≤ k)).trans a
  obtain ⟨r,z⟩ := chive_nest H X h d
  have v1 := chive_toll (H:=H) (d:=2) (X:=X) (by positivity) w (by omega)
  have v2 := chive_toll (by positivity) (chive_count r u) z
  have m := Nat.cast_le (α:=ℝ) |>.mpr (step_le χ H h X)
  rw [Nat.cast_add,Nat.cast_add] at m
  rw [Nat.cast_ofNat] at v1 v2
  unfold chiveConst
  linarith only [m,v1,v2]

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- Variable-step version of AdjSqrtChain.chain_of_step, project lean-15b24a1b4fab. -/
theorem chive_chain_of_step (g : ℕ → Bool) (L : ℕ) (hL : 200 ≤ L) (u : ℕ → ℝ) {c₀ ρ : ℝ}
    (hρ : 1 < ρ) (hc₀ : 0 ≤ c₀) (hu0 : ∀ ℓ, L ≤ ℓ → 0 ≤ u ℓ)
    (hmono : ∀ a b, L ≤ a → a ≤ b → u b ≤ u a)
    (hgain : ∀ ℓ ℓ', L ≤ ℓ' → 16 * ℓ' ≤ 15 * ℓ → ρ * u ℓ ≤ u ℓ')
    (hstep : ∀ H X, L ≤ Nat.log 2 (Q H X) →
      ∃ h : ℕ, 16*Nat.log 2 (Q (H+h) X) ≤ 15*Nat.log 2 (Q H X) ∧
      (Dis g (H+h) X : ℝ) ≤ Dis g H X + c₀ * u (Nat.log 2 (Q H X)) * X) :
    ∀ X, ∃ H, Q H X < 2 ^ L ∧ (Dis g H X : ℝ) ≤ c₀ * ρ / (ρ - 1) * u L * X := by
  have hρ1 : 0 < ρ - 1 := by linarith
  have hne : ρ - 1 ≠ 0 := ne_of_gt hρ1
  set B : ℝ := c₀ / (ρ - 1) with hB
  have hB0 : 0 ≤ B := div_nonneg hc₀ hρ1.le
  have hB1 : B * (ρ - 1) = c₀ := div_mul_cancel₀ c₀ hne
  have hBρ : B * ρ = B + c₀ := by
    calc B * ρ = B * (ρ - 1) + B := by ring
      _ = B + c₀ := by rw [hB1]; ring
  set A : ℝ := (B + c₀) * u L with hA
  have key : ∀ ℓ, ∀ H X, Nat.log 2 (Q H X) = ℓ → L ≤ ℓ →
      ∃ H', Q H' X < 2 ^ L ∧ (Dis g H' X : ℝ) ≤ Dis g H X + (A - B * u ℓ) * X := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih =>
      intro H X hℓ hLℓ
      obtain ⟨h,hs2,hst⟩ := hstep H X (by omega)
      rw [hℓ] at hs2 hst
      have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
      have huL : u ℓ ≤ u L := hmono L ℓ le_rfl hLℓ
      by_cases hc : Nat.log 2 (Q (H+h) X) < L
      · refine ⟨H+h, ?_, ?_⟩
        · calc Q (H+h) X < 2 ^ (Nat.log 2 (Q (H+h) X) + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hc
        · have h1 : (B + c₀) * u ℓ ≤ (B + c₀) * u L :=
            mul_le_mul_of_nonneg_left huL (by linarith)
          have h2 : c₀ * u ℓ ≤ A - B * u ℓ := by rw [hA]; linarith
          have h3 := mul_le_mul_of_nonneg_right h2 hX
          linarith
      · push Not at hc
        obtain ⟨H', hH', hD⟩ := ih _ (by omega) (H+h) X rfl hc
        refine ⟨H', hH', ?_⟩
        have hg := hgain ℓ _ hc hs2
        have h1 := mul_le_mul_of_nonneg_left hg hB0
        have h2 : B * (ρ * u ℓ) = (B + c₀) * u ℓ := by rw [← hBρ]; ring
        have h4 : c₀ * u ℓ + (A - B * u (Nat.log 2 (Q (H+h) X))) ≤ A - B * u ℓ := by
          linarith
        have h5 := mul_le_mul_of_nonneg_right h4 hX
        linarith
  intro X
  by_cases hX : X < 2 ^ L
  · refine ⟨0, by rw [Q_zero]; exact hX, ?_⟩
    rw [Dis_zero, Nat.cast_zero]
    have hM : 0 ≤ c₀ * ρ / (ρ - 1) := div_nonneg (mul_nonneg hc₀ (by linarith)) hρ1.le
    exact mul_nonneg (mul_nonneg hM (hu0 L le_rfl)) (Nat.cast_nonneg _)
  · push Not at hX
    have hXl : L ≤ Nat.log 2 (Q 0 X) := by
      rw [Q_zero]; exact Nat.le_log_of_pow_le (by norm_num) hX
    obtain ⟨H', hH', hD⟩ := key _ 0 X rfl hXl
    refine ⟨H', hH', ?_⟩
    rw [Dis_zero, Nat.cast_zero, zero_add] at hD
    have hul := hu0 _ hXl
    have hAe : A = c₀ * ρ / (ρ - 1) * u L := by
      rw [hA, ← hBρ, hB]; ring
    have h1 : 0 ≤ B * u (Nat.log 2 (Q 0 X)) * X :=
      mul_nonneg (mul_nonneg hB0 hul) (Nat.cast_nonneg _)
    rw [← hAe]
    linarith

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- The project geometric-potential argument, using a step chosen
separately for every current scale. Adapted from AdjSqrtChain.chain. -/
theorem chive_power {g : ℕ → Bool} {γ c₀ : ℝ} (hγ : 0 < γ) (hc₀ : 0 ≤ c₀)
    {k₀ : ℕ}
    (hs : ∀ H X, k₀ ≤ Nat.log 2 (Q H X) →
      ∃ h : ℕ, 16*Nat.log 2 (Q (H+h) X) ≤ 15*Nat.log 2 (Q H X) ∧
        (Dis g (H+h) X : ℝ) ≤ Dis g H X + c₀ * (Nat.log 2 (Q H X):ℝ)^(-γ) * X) :
    ∀ ε > 0, ∃ L : ℕ, ∀ X : ℕ, ∃ H, Q H X < 2 ^ L ∧ (Dis g H X : ℝ) ≤ ε * X := by
  intro ε hε
  set ρ : ℝ := (16 / 15 : ℝ) ^ γ with hρdef
  have hρ : 1 < ρ := Real.one_lt_rpow (by norm_num) hγ
  set M : ℝ := c₀ * ρ / (ρ - 1) with hM
  have ht : Tendsto (fun L : ℕ => M * (L : ℝ) ^ (-γ)) atTop (𝓝 (M * 0)) :=
    ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul M
  rw [mul_zero] at ht
  obtain ⟨L, hL1, hL2⟩ := ((ht.eventually (eventually_lt_nhds hε)).and
    (eventually_ge_atTop (200 + k₀))).exists
  have hL1' : M * (L : ℝ) ^ (-γ) < ε := hL1
  have hu0 : ∀ ℓ : ℕ, L ≤ ℓ → (0 : ℝ) ≤ (ℓ : ℝ) ^ (-γ) :=
    fun ℓ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmono : ∀ a b : ℕ, L ≤ a → a ≤ b → (b : ℝ) ^ (-γ) ≤ (a : ℝ) ^ (-γ) := by
    intro a b ha hab
    exact rpow_neg_anti hγ.le (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hab)
  have hgain : ∀ ℓ ℓ' : ℕ, L ≤ ℓ' → 16 * ℓ' ≤ 15 * ℓ →
      ρ * (ℓ : ℝ) ^ (-γ) ≤ (ℓ' : ℝ) ^ (-γ) := by
    intro ℓ ℓ' hℓ' h16
    have hpos : (0 : ℝ) < ℓ' := by exact_mod_cast (show 0 < ℓ' by omega)
    have hle : (16 / 15 : ℝ) * ℓ' ≤ ℓ := by
      have : ((16 * ℓ' : ℕ) : ℝ) ≤ ((15 * ℓ : ℕ) : ℝ) := by exact_mod_cast h16
      push_cast at this
      linarith
    have h1 : (ℓ : ℝ) ^ (-γ) ≤ ((16 / 15 : ℝ) * ℓ') ^ (-γ) :=
      rpow_neg_anti hγ.le (by positivity) hle
    rw [Real.mul_rpow (by norm_num) hpos.le] at h1
    have hρ0 : ρ * (16 / 15 : ℝ) ^ (-γ) = 1 := by
      rw [hρdef, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    calc ρ * (ℓ : ℝ) ^ (-γ) ≤ ρ * ((16 / 15 : ℝ) ^ (-γ) * (ℓ' : ℝ) ^ (-γ)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (ρ * (16 / 15 : ℝ) ^ (-γ)) * (ℓ' : ℝ) ^ (-γ) := by ring
      _ = (ℓ' : ℝ) ^ (-γ) := by rw [hρ0, one_mul]
  have hstep : ∀ H X, L ≤ Nat.log 2 (Q H X) →
      ∃ h : ℕ, 16*Nat.log 2 (Q (H+h) X) ≤ 15*Nat.log 2 (Q H X) ∧
        (Dis g (H+h) X : ℝ) ≤ Dis g H X + c₀ * (Nat.log 2 (Q H X):ℝ)^(-γ) * X :=
    fun H X _ => hs H X (by omega)
  refine ⟨L, fun X => ?_⟩
  obtain ⟨H, hH, hD⟩ := chive_chain_of_step g L (by omega) (fun ℓ => (ℓ : ℝ) ^ (-γ)) hρ hc₀
    hu0 hmono hgain hstep X
  refine ⟨H, hH, ?_⟩
  have hD' : (Dis g H X : ℝ) ≤ M * (L : ℝ) ^ (-γ) * X := hD
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right hL1'.le hX
  linarith

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- Cumulative hypothesis (a power saving below the square root).
Five extra octaves allow room for the floor and the fixed shifts. -/
def ChiveSaving (g : ℕ → Bool) (C δ : ℝ) :=
  ∀ᶠ k : ℕ in atTop, (∑ i ∈ range (k+5), chiveAdj g i) * (k:ℝ)^δ ≤ C * Real.sqrt k

theorem chive_small {D₀ : ℕ} (hg : FinDefect χ D₀) (c : 0 ≤ C) (a : 0 < δ)
    (b : δ ≤ 1) (v : ChiveSaving χ C δ) :
    ∀ ε > 0, ∃ L : ℕ, ∀ X : ℕ, ∃ H, Q H X < 2 ^ L ∧ (Dis χ H X : ℝ) ≤ ε * X := by
  have t := ((tendsto_rpow_atTop (show 0 < δ/8 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (5:ℝ))
  obtain ⟨k₀,z⟩ := eventually_atTop.mp (t.and (v.and (eventually_ge_atTop (200:ℕ))))
  have d : 0 ≤ chiveConst D₀ C := by unfold chiveConst;positivity
  refine chive_power (γ:=δ/4) (k₀:=k₀) (by positivity) d ?_
  intro H X q
  let k := Nat.log 2 (Q H X)
  let U := (k:ℝ)^(δ/8)
  obtain ⟨p,f,w⟩ := z k q
  have r : U^8 = (k:ℝ)^δ := by
    unfold U
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  have u : (k:ℝ)^(δ/4) = U^2 := by
    unfold U
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have h : U^8 ≤ (k:ℝ) := by
    rw [r]
    have w' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact (Real.rpow_le_rpow_of_exponent_le w' b).trans_eq (Real.rpow_one _)
  rw [Real.rpow_neg (by positivity),u]
  exact chive_step hg c H X rfl w p h (r.symm ▸ f)

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

lemma chive_fraction (g : ℕ → Bool) (n : ℕ) :
    positiveStartsFraction (fun x => g x = true) n =
      (((range n).filter (fun i => g (i+1) = true)).card:ℝ) / n := by
  unfold positiveStartsFraction
  congr 3
  ext i
  simp

lemma chive_positive {d : ℝ} (p : HasPosUpperDensity χ true)
    (u : Tendsto (positiveStartsFraction (fun x => χ x = true)) atTop (𝓝 d)) : 0 < d := by
  obtain ⟨b,w,h⟩ := p
  apply lt_of_lt_of_le w
  by_contra! e
  obtain ⟨N,z⟩ := eventually_atTop.mp (u.eventually (gt_mem_nhds e))
  obtain ⟨M,t,q⟩ := h (N+1)
  have f : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have v := z M (by omega)
  rw [chive_fraction] at v
  exact v.not_ge ((le_div_iff₀ f).mpr q)

lemma chive_less {d : ℝ} (p : HasPosUpperDensity χ false)
    (u : Tendsto (positiveStartsFraction (fun x => χ x = true)) atTop (𝓝 d)) : d < 1 := by
  obtain ⟨b,w,h⟩ := p
  by_contra! z
  have e : 1-b < d := by linarith
  obtain ⟨N,t⟩ := eventually_atTop.mp (u.eventually (lt_mem_nhds e))
  obtain ⟨M,l,q⟩ := h (N+1)
  have f : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have v := t M (by omega)
  rw [chive_fraction] at v
  have c := congrArg (Nat.cast (R:=ℝ))
    (AdjSqrtLabelBlind.count_true_add_false (fun x => χ (x+1)) M)
  rw [Nat.cast_add] at c
  linarith only [c,q,(lt_div_iff₀ f).mp v]

/-- Apply the project's finite-boundary mean and prepared density
conversion to the label. This avoids a pointwise small-change premise
in the final cell argument. -/
theorem chive_density {D₀ : ℕ} (hg : FinDefect χ D₀)
    (p : HasPosUpperDensity χ true) (q : HasPosUpperDensity χ false) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ Tendsto (fun n => (Ncount χ n:ℝ)/n) atTop (𝓝 d) := by
  let P := fun x => χ x = true
  have a : AboveRule D₀ P := by
    intro x h
    change χ (shortcutStep x) = true ↔ χ x = true
    rw [hg x h]
  obtain ⟨d,u⟩ := UniformPassagePower.AboveRule.limit a
  have g : Calm P := late_shift (fun _ => (CertifiedTargetMargin.flag_bounds _).1) (fun _ => (CertifiedTargetMargin.flag_bounds _).2) D₀
    (fun x h => congrArg flag (propext (a x h.le)))
  refine ⟨d,chive_positive p u,chive_less q u,(calm_density g u).2.2.congr ?_⟩
  intro n
  unfold Ncount WidthSixDonorClock.oddCount
  congr 3
  ext i
  simp [P]

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- Uniform linear approximation for all shorter prefixes from
ordinary natural density. -/
lemma chive_linear {d ε : ℝ} (p : 0 < d) (q : d < 1)
    (u : Tendsto (fun n => (Ncount χ n:ℝ)/n) atTop (𝓝 d)) (h : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ V ≤ X, |(Ncount χ V:ℝ) - d*V| ≤ ε*X := by
  obtain ⟨N,z⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp u ε h)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (((N:ℝ)+1)/ε))] with X w V l
  rcases le_total (N+1) V with a|a
  · have g := z V (by omega)
    rw [Real.dist_eq] at g
    have r : 0 < (V:ℝ) := by exact_mod_cast (show 0 < V by omega)
    have t : (Ncount χ V:ℝ)-d*V = ((Ncount χ V:ℝ)/V-d)*V := by
      rw [sub_mul,div_mul_cancel₀ _ r.ne']
    rw [t,abs_mul,abs_of_pos r]
    exact mul_le_mul g.le (Nat.cast_le.mpr l) r.le h.le
  have v : (V:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast a
  have e : (N:ℝ)+1 ≤ ε * X := (div_le_iff₀' h).mp w
  have f : (Ncount χ V:ℝ) ≤ V := by
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range V)
  have s := mul_le_of_le_one_left (Nat.cast_nonneg V (α:=ℝ)) q.le
  rw [abs_le]
  constructor <;> linarith only [s,e,v,f,Nat.cast_nonneg (α:=ℝ) (Ncount χ V),
    mul_nonneg p.le (Nat.cast_nonneg V)]

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- No cumulative power saving below the square root, even for
two positive upper densities and arbitrary finitely defective labels. -/
theorem chive_obstruction {D₀ : ℕ} (hg : FinDefect χ D₀)
    (p : HasPosUpperDensity χ true) (q : HasPosUpperDensity χ false)
    (c : 0 ≤ C) (a : 0 < δ) (b : δ ≤ 1) : ¬ChiveSaving χ C δ := by
  intro v
  obtain ⟨d,l,r,w⟩ := chive_density hg p q
  let m := min d (1-d)
  have f : 0 < m := lt_min l (sub_pos.mpr r)
  obtain ⟨L,u⟩ := chive_small hg c a b v (m/4) (by positivity)
  let Y : ℕ := 2^L
  let η := m/(4*((Y:ℝ)+1))
  have j : 0 < η := by unfold η;positivity
  obtain ⟨X,z,t⟩ := ((eventually_gt_atTop 0).and (chive_linear l r w j)).exists
  obtain ⟨H,h,o⟩ := u X
  have g : m*X - 2*η*X*((Y:ℝ)+1) ≤ (Dis χ H X:ℝ) :=
    cell_lower χ H X Y h.le t
  have e : 2*η*X*((Y:ℝ)+1) = m/2*X := by
    unfold η
    field_simp
    ring
  have s : 0 < (X:ℝ) := by exact_mod_cast z
  linarith only [e,g,o,mul_pos f s]

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

lemma chive_pad (g : ℕ → Bool) (k : ℕ) :
    ∑ i ∈ range (k+5), chiveAdj g i ≤ (∑ i ∈ range k, adjRate g i) + (2*maceAll g 0+9) := by
  have t := chive_sum g (k+5)
  conv_rhs at t => rw [sum_range_add]
  have u : ∑ i ∈ range 5, adjRate g (k+i) ≤ 5 := by
    simpa using sum_le_card_nsmul (range 5) (fun i => adjRate g (k+i)) 1
      (fun i _ => adjRate_le_one g _)
  linarith only [t,u]

lemma chive_product {δ : ℝ} (p : 0 < k) :
    (k:ℝ)^(1/2-δ) * (k:ℝ)^δ = Real.sqrt k := by
  rw [← Real.rpow_add (by positivity),sub_add_cancel,Real.sqrt_eq_rpow]

/-- Every positive upper density split forces arbitrarily large
multiples of each sub-square-root power for the partial sums. -/
theorem chive_exceed {D₀ : ℕ} (hg : FinDefect χ D₀)
    (p : HasPosUpperDensity χ true) (q : HasPosUpperDensity χ false)
    (c : 0 ≤ C) (a : 0 < δ) (b : δ ≤ 1/2) (J : ℕ) :
    ∃ k ≥ J, C*(k:ℝ)^(1/2-δ) < ∑ i ∈ range k, adjRate χ i := by
  by_contra! h
  have n := mace_all χ 0
  apply chive_obstruction hg p q (show 0 ≤ C+(2*maceAll χ 0+9) by positivity) a
    (by linarith)
  filter_upwards [eventually_ge_atTop J,eventually_gt_atTop 0] with k w u
  have z : 1 ≤ (k:ℝ)^(1/2-δ) :=
    Real.one_le_rpow (by exact_mod_cast u) (sub_nonneg.mpr b)
  have f : ∑ i ∈ range (k+5), chiveAdj χ i ≤ (C+(2*maceAll χ 0+9))*(k:ℝ)^(1/2-δ) := by
    rw [add_mul]
    exact (chive_pad χ k).trans (add_le_add (h k w) (le_mul_of_one_le_right (by positivity) z))
  exact (mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ (k:ℝ)^δ)).trans_eq
    (by rw [mul_assoc,chive_product u])

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- Single-orientation version for an arbitrary affine pair. -/
theorem chive_oriented {D₀ : ℕ} (hg : FinDefect χ D₀)
    (p : HasPosUpperDensity χ true) (q : HasPosUpperDensity χ false)
    (h : P₁.norm ≠ Q₁.norm) (c : 0 ≤ C) (a : 0 < δ) (b : δ ≤ 1/2) (J : ℕ) :
    ∃ k ≥ J, C*(k:ℝ)^(1/2-δ) < marjMass χ P₁ Q₁ (2^k) := by
  obtain ⟨B,W,m,w,t⟩ := marj_transfer hg h
  obtain ⟨k,g,u⟩ := chive_exceed hg p q (show 0 ≤ B+W*C by positivity) a b (J+1)
  refine ⟨k,by omega,?_⟩
  have z : 1 ≤ (k:ℝ)^(1/2-δ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k by omega)) (sub_nonneg.mpr b)
  by_contra! e
  have l := (t k).trans (add_le_add (le_mul_of_one_le_right m z) (mul_le_mul_of_nonneg_left e w))
  linarith only [u,l]

/-- The project reduction under either open failure. -/
theorem chive_failure (bad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit))
    (h : P₁.norm ≠ Q₁.norm) (c : 0 ≤ C) (a : 0 < δ) (b : δ ≤ 1/2) (J : ℕ) :
    ∃ k ≥ J, C*(k:ℝ)^(1/2-δ) < marjMass reachesOneBool P₁ Q₁ (2^k) := by
  obtain ⟨p,q⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz bad
  exact chive_oriented reachesOneBool_finDefect p q h c a b J

end CollatzConjecture.Ceiling.CumulativeSquareRoot

namespace CollatzConjecture.Ceiling.CumulativeSquareRoot
open Finset Filter Topology AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}

/-- Discount each crossing by a power of its dyadic octave. -/
noncomputable def chiveWeight (g : ℕ → Bool) (P Q : AffineForm) (p : ℝ) (n : ℕ) :=
  marjPay g P Q n / ((Nat.log 2 n:ℝ)+1)^p

lemma chive_weight (g : ℕ → Bool) (P Q : AffineForm) (p : ℝ) (n : ℕ) :
    0 ≤ chiveWeight g P Q p n :=
  div_nonneg (marj_nonneg ..) (by positivity)

lemma chive_discount (g : ℕ → Bool) (P Q : AffineForm) {p : ℝ} (a : 0 ≤ p) (k : ℕ) :
    marjMass g P Q (2^k) ≤
      (∑ n ∈ range (2^k), chiveWeight g P Q p n)*(k:ℝ)^p := by
  rw [marjMass,sum_mul]
  refine sum_le_sum fun n u => ?_
  by_cases z : n = 0
  · subst n
    simp [chiveWeight,marj_zero]
  have v := Nat.log_lt_of_lt_pow z (mem_range.mp u)
  have f : (Nat.log 2 n:ℝ)+1 ≤ k := by exact_mod_cast v
  calc _ = chiveWeight g P Q p n * ((Nat.log 2 n:ℝ)+1)^p :=
          (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) f a) (chive_weight ..)

/-- Every discount exponent strictly below one half still gives
infinite mass, separately in each orientation. -/
theorem chive_diverges {D₀ : ℕ} (hg : FinDefect χ D₀)
    (u : HasPosUpperDensity χ true) (v : HasPosUpperDensity χ false)
    (h : P₁.norm ≠ Q₁.norm) {p : ℝ} (a : 0 ≤ p) (b : p < 1/2) :
    ¬Summable (chiveWeight χ P₁ Q₁ p) := by
  intro t
  have n : 0 ≤ ∑' i, chiveWeight χ P₁ Q₁ p i := tsum_nonneg fun _ => chive_weight ..
  obtain ⟨k,_,w⟩ := chive_oriented hg u v h n (sub_pos.mpr b) (by linarith) 1
  rw [sub_sub_cancel] at w
  exact w.not_ge ((chive_discount χ P₁ Q₁ a k).trans (mul_le_mul_of_nonneg_right
    (t.sum_le_tsum (range (2^k)) (fun _ _ => chive_weight ..)) (by positivity)))

end CollatzConjecture.Ceiling.CumulativeSquareRoot
