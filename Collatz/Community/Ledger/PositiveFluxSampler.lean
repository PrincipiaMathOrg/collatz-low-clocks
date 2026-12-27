import Collatz.Community.Ledger.RareOctaveFlux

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
# A positive finite law with every inverse power of the logarithmic size

Use the signed estimate RareOctaveFlux.headland_flux, building on Sven
Ullrich's mask, the trit and density modules and EndpointVariation.
Write H_L for the signed reciprocal sum on [L,2L) minus [2L,3L).
For coefficients depending on x/L, always include the factor 1/x.

* spray_identity. Set F_L=H_(4L)+H_(5L)+H_(6L). Set U_L to have
  coefficients 2,4,8,4 on [4,5),[5,6),[6,8),[8,9), zero elsewhere.
  Then G_L=3F_L-U_L+(3/4)U_(2L) has only nonnegative coefficients.
* spray_series. W(L,t)=U_L+sum_{i<t} (3/4)^i G_(2^i L).
  It also satisfies W(L,t+1)=3F_L+(3/4)W(2L,t).
* spray_atoms, spray_total. Dividing by W(L,t)(1) gives a genuine
  finite probability distribution on [4L,9*2^t*L) for every L>0.
* spray_stable. For each fixed a>0, the positive sample gives the
  natural mean to O_a(t^(-a)) for every test bounded by one and
  stable under the shortcut at x>=H, with mean in [0,1], provided
  L>=16^t and L>=2^t H. Uniform in the test, mean, height and L.

The geometric recursion pays for all the signed comparison errors
with a constant independent of t. This gives a rate for a positive
weighted sample, not the same rate for unrestricted uniform starts.
No value of any particular Collatz density is assumed.
-/

namespace CollatzConjecture.Ceiling.PositiveFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand shoal_cap)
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
/-- Three signed reciprocal comparisons at the consecutive scales 4, 5 and 6. -/
noncomputable def sprayF (L : ℕ) (f : ℕ → ℝ) :=
  headlandFlux f (4*L) + headlandFlux f (5*L) + headlandFlux f (6*L)

noncomputable def sprayU (L : ℕ) (f : ℕ → ℝ) :=
  2*shoalBand f (4*L) (5*L) + 4*shoalBand f (5*L) (6*L) +
    8*shoalBand f (6*L) (8*L) + 4*shoalBand f (8*L) (9*L)

noncomputable def sprayG (L : ℕ) (f : ℕ → ℝ) :=
  shoalBand f (4*L) (5*L) + 2*shoalBand f (5*L) (6*L) +
    shoalBand f (6*L) (8*L) + shoalBand f (8*L) (9*L)/2 +
    9*shoalBand f (9*L) (10*L)/2 + 3*shoalBand f (15*L) (16*L)

/-- A positive finite weighted sample. -/
noncomputable def sprayWeight (L : ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => sprayU L f
  | n+1, f => 3*sprayF L f + (3/4)*sprayWeight (2*L) n f

lemma spray_prefix (f : ℕ → ℝ) (p : L ≤ N) :
    shoalBand f L N = shoalBand f 0 N - shoalBand f 0 L := by
  rw [← headland_sum f (Nat.zero_le _) p,add_sub_cancel_left]

lemma spray_identity (L : ℕ) (f : ℕ → ℝ) :
    3*sprayF L f - sprayU L f +(3/4)*sprayU (2*L) f = sprayG L f := by
  unfold sprayF headlandFlux sprayU sprayG
  simp only [← mul_assoc]
  norm_num
  have v (a b : ℕ) (p : a ≤ b) := spray_prefix f (Nat.mul_le_mul_right L p)
  simp only [v 4 8 (by decide),v 8 12 (by decide),v 5 10 (by decide),
    v 10 15 (by decide),v 6 12 (by decide),v 12 18 (by decide),
    v 4 5 (by decide),v 5 6 (by decide),v 6 8 (by decide),v 8 9 (by decide),
    v 8 10 (by decide),v 10 12 (by decide),v 12 16 (by decide),
    v 16 18 (by decide),v 9 10 (by decide),v 15 16 (by decide)]
  ring

end CollatzConjecture.Ceiling.PositiveFluxSampler

namespace CollatzConjecture.Ceiling.PositiveFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand shoal_cap)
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
/-- The good sign is exact, with no error term or assertion on the underlying orbits. -/
theorem spray_series (L n : ℕ) (f : ℕ → ℝ) :
    sprayWeight L n f = sprayU L f +
      ∑ i ∈ range n, (3/4:ℝ)^i * sprayG (2^i*L) f := by
  induction n generalizing L with
  | zero => simp [sprayWeight]
  | succ n ih =>
    rw [sprayWeight,ih,sum_range_succ',pow_zero,one_mul,pow_zero,one_mul,mul_add,mul_sum]
    have h : (∑ i ∈ range n, (3/4:ℝ) * ((3/4:ℝ)^i*sprayG (2^i*(2*L)) f)) =
        ∑ i ∈ range n, (3/4:ℝ)^(i+1)*sprayG (2^(i+1)*L) f := by
      refine sum_congr rfl fun i _ => ?_
      rw [pow_succ' (3/4:ℝ),pow_succ (2:ℕ),mul_assoc (2^i:ℕ),mul_assoc]
    rw [h,← spray_identity]
    ring

lemma spray_band_nn (p : ∀ i, 0 ≤ f i) (L N : ℕ) : 0 ≤ shoalBand f L N :=
  sum_nonneg fun x _ => div_nonneg (p x) (by positivity)

lemma spray_good (p : ∀ i, 0 ≤ f i) (L : ℕ) : 0 ≤ sprayG L f := by
  unfold sprayG
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (spray_band_nn p _ _)
    (mul_nonneg (by norm_num) (spray_band_nn p _ _))) (spray_band_nn p _ _))
    (div_nonneg (spray_band_nn p _ _) (by norm_num)))
    (div_nonneg (mul_nonneg (by norm_num) (spray_band_nn p _ _)) (by norm_num)))
    (mul_nonneg (by norm_num) (spray_band_nn p _ _))

theorem spray_floor (p : ∀ i, 0 ≤ f i) (L n : ℕ) :
    2*shoalBand f (4*L) (5*L) ≤ sprayWeight L n f := by
  rw [spray_series]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (spray_good p _))
  rw [sprayU]
  linarith only [spray_band_nn p (5*L) (6*L),spray_band_nn p (6*L) (8*L),
    spray_band_nn p (8*L) (9*L)]

theorem spray_nonneg (p : ∀ i, 0 ≤ f i) (L n : ℕ) : 0 ≤ sprayWeight L n f :=
  (mul_nonneg (by norm_num) (spray_band_nn p _ _)).trans (spray_floor p L n)

end CollatzConjecture.Ceiling.PositiveFluxSampler

namespace CollatzConjecture.Ceiling.PositiveFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand shoal_cap)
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
lemma spray_band_linear (L N : ℕ) (X : ℝ) (f g : ℕ → ℝ) :
    shoalBand (fun x => X*f x+g x) L N = X*shoalBand f L N+shoalBand g L N := by
  simp only [shoalBand,add_div,mul_div_assoc,sum_add_distrib,← mul_sum]

lemma spray_linear (L n : ℕ) (X : ℝ) (f g : ℕ → ℝ) :
    sprayWeight L n (fun x => X*f x+g x) = X*sprayWeight L n f+sprayWeight L n g := by
  induction n generalizing L with
  | zero =>
    simp only [sprayWeight,sprayU,spray_band_linear]
    ring
  | succ n ih =>
    simp only [sprayWeight,sprayF,headlandFlux,spray_band_linear,ih]
    ring

lemma spray_zero (L n : ℕ) : sprayWeight L n (fun _ => 0) = 0 := by
  have v := spray_linear L n 1 (fun _ => 0) (fun _ => 0)
  simp only [one_mul,zero_add] at v
  linarith only [v]

lemma spray_sub (L n : ℕ) (f g : ℕ → ℝ) :
    sprayWeight L n (fun x => f x-g x) = sprayWeight L n f-sprayWeight L n g := by
  simpa only [neg_one_mul,neg_add_eq_sub] using spray_linear L n (-1) g f

lemma spray_mono {g : ℕ → ℝ} (p : ∀ i, f i ≤ g i) (L n : ℕ) :
    sprayWeight L n f ≤ sprayWeight L n g := by
  rw [← sub_nonneg,← spray_sub]
  exact spray_nonneg (fun _ => sub_nonneg.mpr (p _)) L n

lemma spray_mass (l : 0 < L) (n : ℕ) :
    (2:ℝ)/5 ≤ sprayWeight L n (fun _ => 1) := by
  refine le_trans ?_ (spray_floor (by intros;norm_num) L n)
  have f : ∑ _x ∈ Ico (4*L) (5*L), (1:ℝ)/(5*L) ≤
      shoalBand (fun _ => 1) (4*L) (5*L) := by
    refine sum_le_sum fun x h => ?_
    have v := mem_Ico.mp h
    have d : 0 < x := by omega
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast v.2.le)
  rw [sum_const,Nat.card_Ico,show 5*L-4*L=L by omega,nsmul_eq_mul] at f
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ)≤2))
  apply le_of_eq
  field_simp

end CollatzConjecture.Ceiling.PositiveFluxSampler

namespace CollatzConjecture.Ceiling.PositiveFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand shoal_cap)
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
/-- A positive, normalized linear functional on all tests. -/
noncomputable def sprayMean (L n : ℕ) (f : ℕ → ℝ) :=
  sprayWeight L n f / sprayWeight L n (fun _ => 1)

lemma spray_pos (l : 0 < L) (n : ℕ) : 0 < sprayWeight L n (fun _ => 1) :=
  lt_of_lt_of_le (by norm_num) (spray_mass l n)

lemma spray_one (l : 0 < L) (n : ℕ) : sprayMean L n (fun _ => 1) = 1 :=
  div_self (spray_pos l n).ne'

lemma spray_order {g : ℕ → ℝ} (p : ∀ i, f i ≤ g i) (L n : ℕ) :
    sprayMean L n f ≤ sprayMean L n g :=
  div_le_div_of_nonneg_right (spray_mono p L n) (spray_nonneg (by intros;norm_num) _ _)

lemma spray_const (l : 0 < L) (n : ℕ) (C : ℝ) : sprayMean L n (fun _ => C) = C := by
  have v := spray_linear L n C (fun _ => 1) (fun _ => 0)
  simp only [spray_zero,mul_one,add_zero] at v
  rw [sprayMean,v,mul_div_cancel_right₀ _ (spray_pos l n).ne']

lemma spray_minus (L n : ℕ) (f g : ℕ → ℝ) :
    sprayMean L n (fun x => f x - g x) = sprayMean L n f-sprayMean L n g := by
  rw [sprayMean,sprayMean,sprayMean,spray_sub,sub_div]

lemma spray_average {g : ℕ → ℝ} (l : 0 < L) (n : ℕ) (p : ∀ x, |f x-g x| ≤ C) :
    |sprayMean L n f-sprayMean L n g| ≤ C := by
  rw [← spray_minus,abs_le]
  exact ⟨(spray_const l n (-C)).symm.le.trans (spray_order (fun x => (abs_le.mp (p x)).1) L n),
    (spray_order (g:=fun _ => C) (fun x => (abs_le.mp (p x)).2) L n).trans (spray_const l n C).le⟩

lemma spray_sum (L n : ℕ) (f : ℕ → ℕ → ℝ) (N : ℕ) :
    sprayMean L n (fun x => (∑ i ∈ range N, f i x)/(N:ℝ)) =
      (∑ i ∈ range N, sprayMean L n (f i))/(N:ℝ) := by
  have v (j : ℕ) : sprayWeight L n (fun x => ∑ i ∈ range j, f i x) =
      ∑ i ∈ range j, sprayWeight L n (f i) := by
    induction j with
    | zero => simp [spray_zero]
    | succ j ih =>
      have u := spray_linear L n 1 (fun x => ∑ i ∈ range j, f i x) (f j)
      simp only [one_mul,ih] at u
      simpa only [sum_range_succ] using u
  have q := spray_linear L n (N:ℝ)⁻¹ (fun x => ∑ i ∈ range N, f i x) (fun _ => 0)
  simp only [spray_zero,add_zero,v,inv_mul_eq_div] at q
  simp only [sprayMean,q,← sum_div]
  rw [div_right_comm]

end CollatzConjecture.Ceiling.PositiveFluxSampler

namespace CollatzConjecture.Ceiling.PositiveFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand shoal_cap)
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
lemma spray_cap (p : ∀ i, |f i| ≤ 1) (l : 0 < L) :
    |sprayU L f| ≤ 36 := by
  have b (a b : ℕ) (u : 0 < a) (v : a ≤ b) (w : b ≤ 3*a) :
      |shoalBand f (a*L) (b*L)| ≤ 2 :=
    shoal_cap p (by positivity) (Nat.mul_le_mul_right L v)
      ((Nat.mul_le_mul_right L w).trans_eq (mul_assoc ..))
  rw [sprayU,abs_le]
  have h := abs_le.mp (b 4 5 (by decide) (by decide) (by decide))
  have g := abs_le.mp (b 5 6 (by decide) (by decide) (by decide))
  have i := abs_le.mp (b 6 8 (by decide) (by decide) (by decide))
  have j := abs_le.mp (b 8 9 (by decide) (by decide) (by decide))
  constructor <;> linarith only [h.1,h.2,g.1,g.2,i.1,i.2,j.1,j.2]

lemma spray_bound (l : 0 < L) (n : ℕ) (b : ∀ i, |f i| ≤ 1)
    (u : 0 ≤ ρ) (v : ρ ≤ 1) (p : 0 ≤ C)
    (q : ∀ i ≥ L, |headlandFlux f i - 2*scale*ρ| ≤ C) :
    |sprayWeight L n f-72*scale*ρ| ≤ 36*C + 108*(3/4:ℝ)^n := by
  induction n generalizing L with
  | zero =>
    have h := abs_le.mp (spray_cap b l)
    have z := mul_nonneg scale_pos.le u
    have m := mul_le_of_le_one_left u (by rw [scale]; linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)] : scale ≤ 1)
    rw [sprayWeight,pow_zero,abs_le]
    constructor <;> linarith only [p,h.1,h.2,z,m,v]
  | succ n ih =>
    have a₀ := abs_le.mp (ih (L:=2*L) (by positivity) (fun i r => q i (by omega)))
    have a₁ := abs_le.mp (q (4*L) (by omega))
    have a₂ := abs_le.mp (q (5*L) (by omega))
    have a₃ := abs_le.mp (q (6*L) (by omega))
    rw [sprayWeight,sprayF,pow_succ,abs_le]
    constructor <;> linarith only [a₀.1,a₀.2,a₁.1,a₁.2,a₂.1,a₂.2,a₃.1,a₃.2]

end CollatzConjecture.Ceiling.PositiveFluxSampler

namespace CollatzConjecture.Ceiling.PositiveFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand shoal_cap)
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
lemma spray_transfer (l : 0 < L) (n : ℕ) (u : 0 ≤ ρ) (v : ρ ≤ 1) (p : 0 ≤ C)
    (b : |sprayWeight L n f-72*scale*ρ| ≤ C)
    (h : |sprayWeight L n (fun _ => 1)-72*scale| ≤ C) :
    |sprayMean L n f-ρ| ≤ 5*C := by
  let Z := sprayWeight L n (fun _ => 1)
  have d : 0 < Z := spray_pos l n
  have t := mul_le_mul_of_nonneg_right (spray_mass l n) p
  have e := mul_le_mul_of_nonneg_left (abs_le.mp h).1 u
  have g := mul_le_mul_of_nonneg_left (abs_le.mp h).2 u
  have i := mul_le_of_le_one_left p v
  rw [sprayMean,div_sub' d.ne',abs_div,abs_of_pos d,div_le_iff₀ d,abs_le]
  unfold Z at *
  constructor <;> linarith only [e,g,(abs_le.mp b).1,(abs_le.mp b).2,t,i]

/-- Every fixed inverse power for the error, uniformly even when
the stable test changes. All weights are nonnegative. -/
theorem spray_stable (a : ℕ) (p : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L H, 16^t ≤ L → 2^t*H ≤ L →
      ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → HeadlandStable H f →
      ∀ ρ, 0 ≤ ρ → ρ ≤ 1 → Tendsto (Av f) atTop (𝓝 ρ) →
        |sprayMean L t f-ρ| ≤ B/(t:ℝ)^a := by
  obtain ⟨D,C,d,h,v⟩ := headland_flux p
  obtain ⟨A,r,g⟩ := headland_exp a (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  refine ⟨5*(36*C+108*A),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop D] with t l L H m z f u w ρ x y b
  have q : 0 < L := lt_of_lt_of_le (by positivity) m
  have s (F : ℕ → ℝ) (i : ∀ j, |F j| ≤ 1) (j : HeadlandStable H F) (R : ℝ)
      (k : 0 ≤ R) (o : R ≤ 1) (a₀ : Tendsto (Av F) atTop (𝓝 R)) :
      |sprayWeight L t F-72*scale*R| ≤ (36*C+108*A)/(t:ℝ)^a := by
    refine (spray_bound q t i k o (by positivity : 0 ≤ C/(t:ℝ)^a)
      (fun N c => v _ _ _ l (m.trans c) (z.trans c) _ i j _ a₀)).trans ?_
    rw [add_div,mul_div_assoc,mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (g t (by omega)) (by norm_num))
  have a₀ : Tendsto (Av (fun _ => (1:ℝ))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n b
    simp [Av,b.ne']
  have i := s (fun _ => 1) (by simp) (fun _ _ => rfl) 1 (by norm_num) le_rfl a₀
  rw [mul_one] at i
  rw [mul_div_assoc]
  exact spray_transfer q t x y (by positivity) (s _ u w _ x y b) i

end CollatzConjecture.Ceiling.PositiveFluxSampler

namespace CollatzConjecture.Ceiling.PositiveFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand shoal_cap)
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
lemma spray_change {g : ℕ → ℝ} (p : ∀ i, L ≤ i → i < N → f i = g i)
    (l : L ≤ x) (q : y ≤ N) : shoalBand f x y = shoalBand g x y := by
  refine sum_congr rfl fun i h => ?_
  obtain ⟨b,t⟩ := mem_Ico.mp h
  rw [p i (by omega) (by omega)]

def sprayStop (L n : ℕ) := 9*2^n*L

lemma spray_local {g : ℕ → ℝ} (p : ∀ i, 4*L ≤ i → i < sprayStop L n → f i = g i) :
    sprayWeight L n f = sprayWeight L n g := by
  induction n generalizing L with
  | zero =>
    simp only [sprayStop,pow_zero,mul_one] at p
    have d {x y : ℕ} (a : 4*L ≤ x) (b : y ≤ 9*L) := spray_change p a b
    rw [sprayWeight,sprayWeight,sprayU,sprayU,
      d (show 4*L ≤ 4*L by omega) (show 5*L ≤ 9*L by omega),
      d (show 4*L ≤ 5*L by omega) (show 6*L ≤ 9*L by omega),
      d (show 4*L ≤ 6*L by omega) (show 8*L ≤ 9*L by omega),
      d (show 4*L ≤ 8*L by omega) (show 9*L ≤ 9*L by omega)]
  | succ n ih =>
    have u : sprayStop L (n+1) = sprayStop (2*L) n := by
      rw [sprayStop,sprayStop,pow_succ];ring
    have t : 18*L ≤ sprayStop L (n+1) := by
      rw [sprayStop]
      exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left 9
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n+1)))
    have j (a b : ℕ) (h : 4 ≤ a) (l : b ≤ 18) : shoalBand f (a*L) (b*L) = shoalBand g (a*L) (b*L) :=
      spray_change p (Nat.mul_le_mul_right L h) ((Nat.mul_le_mul_right L l).trans t)
    have v := ih (L:=2*L) (fun i a b => p i (by omega) (by rwa [u]))
    rw [sprayWeight,sprayWeight,v]
    simp only [sprayF,headlandFlux,← mul_assoc]
    norm_num
    rw [j 4 8 (by decide) (by decide),j 8 12 (by decide) (by decide),
      j 5 10 (by decide) (by decide),j 10 15 (by decide) (by decide),
      j 6 12 (by decide) (by decide),j 12 18 (by decide) (by decide)]

end CollatzConjecture.Ceiling.PositiveFluxSampler

namespace CollatzConjecture.Ceiling.PositiveFluxSampler
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RareOctaveFlux
open EndpointVariation (shoalBand shoal_cap)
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
/-- Exact probability assigned to a single start. -/
noncomputable def sprayAtom (L n x : ℕ) :=
  sprayMean L n (fun y => if y=x then 1 else 0)

lemma spray_atom_nn (L n x : ℕ) : 0 ≤ sprayAtom L n x :=
  div_nonneg (spray_nonneg (fun _ => by split <;> norm_num) _ _)
    (spray_nonneg (by intros;norm_num) _ _)

lemma spray_atom_off (p : x < 4*L ∨ sprayStop L n ≤ x) : sprayAtom L n x = 0 := by
  have b : sprayWeight L n (fun y => if y=x then 1 else 0) = sprayWeight L n (fun _ => 0) := by
    refine spray_local fun i a c => ?_
    exact ite_eq_right (by omega)
  rw [sprayAtom,sprayMean,b,spray_zero,zero_div]

lemma spray_scale (L n : ℕ) (C : ℝ) (f : ℕ → ℝ) :
    sprayMean L n (fun i => C*f i) = C*sprayMean L n f := by
  have v := spray_linear L n C f (fun _ => 0)
  simp only [spray_zero,add_zero] at v
  rw [sprayMean,v,mul_div_assoc,sprayMean]

lemma spray_sum_all (L n : ℕ) (f : ℕ → ℕ → ℝ) (S : Finset ℕ) :
    sprayMean L n (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, sprayMean L n (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [sprayMean,spray_zero]
  | @insert j S z ih =>
    have u := spray_linear L n 1 (f j) (fun x => ∑ i ∈ S, f i x)
    simp only [one_mul] at u
    rw [sum_insert z,← ih]
    simp only [sum_insert z,sprayMean,u,add_div]

theorem spray_atoms (L n : ℕ) (f : ℕ → ℝ) :
    sprayMean L n f = ∑ x ∈ Ico (4*L) (sprayStop L n), sprayAtom L n x * f x := by
  let S := Ico (4*L) (sprayStop L n)
  let g (i y : ℕ) := f i * if y=i then (1:ℝ) else 0
  have v : sprayWeight L n f = sprayWeight L n (fun y => ∑ i ∈ S, g i y) := by
    refine spray_local fun y u p => ?_
    have t : y ∈ S := mem_Ico.mpr ⟨u,p⟩
    simp [g,t]
  have e : sprayMean L n f = sprayMean L n (fun y => ∑ i ∈ S, g i y) := by rw [sprayMean,v,sprayMean]
  rw [e,spray_sum_all]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm,sprayAtom]
  exact spray_scale L n (f x) _

lemma spray_total (l : 0 < L) (n : ℕ) :
    ∑ x ∈ Ico (4*L) (sprayStop L n), sprayAtom L n x = 1 := by
  simpa only [spray_one l,mul_one] using (spray_atoms L n (fun _ => 1)).symm

end CollatzConjecture.Ceiling.PositiveFluxSampler
