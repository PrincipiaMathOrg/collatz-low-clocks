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
# A signed excess forced by the first nonzero value

The integer part of n-127975e03c for the class-2 question of
DreamingOfClouds (3208b452 and 0309119c). Use the sharp octave
flux of RareOctaveFlux, with signed multiplier 3 [y = 2 mod 3] - 1.
For f between 0 and 1 with first nonzero value 1 at r, omit
the negative seed by beginning above r but at most 3 r / 2.

* ripstop_identity. Exact positive toll for each odd input.
* ripstop_signed. Closure just inside [0,3L) forces the excess
  to pay the signed flux, 1/(2r), and a terminal reciprocal.
* devore_octaves. For a closed mark with natural mean p, r at
  least 9, a run of whole octaves on one of two fixed lattices
  converges to at least log(4/3) p + 1/(2r).

No numerical landing floor is used. No upper estimate on
the actual exceptional set is proved here.
-/

namespace CollatzConjecture.Ceiling.SignedClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors EndpointVariation RareOctaveFlux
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

/-- Local closure is needed only below the upper end of a test. -/
structure RipstopMark (f : ℕ → ℝ) (r N : ℕ) : Prop where
  high : 3 ≤ r
  pos : ∀ x, 0 ≤ f x
  cap : ∀ x, f x ≤ 1
  off : ∀ x < r, f x = 0
  hit : f r = 1
  stable : ∀ x, x < N → T x < N → f (T x) = f x

noncomputable def ripstopTrit (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  if y % 3 = 2 then 3 * f y else 0

/-- Prefix of the signed harmonic class-2 excess. -/
noncomputable def ripstopC (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  shoalBand (ripstopTrit f) 0 n - shoalBand f 0 n

lemma ripstop_interval (f : ℕ → ℝ) (h : b ≤ n) :
    ripstopC f n - ripstopC f b =
      shoalBand (ripstopTrit f) b n - shoalBand f b n := by
  unfold ripstopC
  linarith only [headland_sum f (Nat.zero_le _) h,
    headland_sum (ripstopTrit f) (Nat.zero_le _) h]

lemma ripstop_zero (h : RipstopMark f r N) (p : y < N) (u : 2*y ≤ 3*r) :
    ripstopTrit f y = 0 := by
  unfold ripstopTrit
  split
  · rename_i e
    let x := 2*(y/3)+1
    have d : 2*T x = 3*x+1 := T_odd (Nat.odd_iff.mpr (by unfold x; omega))
    have l : T x = y := by unfold x at *; omega
    rw [← l,h.stable x (by omega) (by omega),h.off x (by omega),mul_zero]
  · rfl

lemma ripstop_seed (h : RipstopMark f r N) (u : r < b) (v : 2*b ≤ 3*r) (e : b ≤ N) :
    ripstopC f b ≤ -(1/(r:ℝ)) := by
  have a : shoalBand (ripstopTrit f) 0 b = 0 := by
    refine sum_eq_zero fun y m => ?_
    have d := (mem_Ico.mp m).2
    rw [ripstop_zero h (d.trans_le e) (by omega),zero_div]
  rw [ripstopC,a,zero_sub,neg_le_neg_iff]
  calc
    _ = f r/(r:ℝ) := by rw [h.hit]
    _ ≤ _ := single_le_sum (f:=fun i => f i/(i:ℝ))
      (fun i _ => div_nonneg (h.pos _) (by positivity)) (mem_Ico.mpr ⟨Nat.zero_le _,u⟩)

end CollatzConjecture.Ceiling.SignedClassTwoSeed

namespace CollatzConjecture.Ceiling.SignedClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors EndpointVariation RareOctaveFlux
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

lemma ripstop_next (f : ℕ → ℝ) (i : ℕ) :
    shoalBand f 0 (i+1) = shoalBand f 0 i + f i / (i:ℝ) := by
  simp only [shoalBand,Nat.Ico_zero_eq_range,sum_range_succ]

lemma ripstop_odd (h : RipstopMark f r N) (v : 3*(L+1) ≤ N) :
    shoalBand (ripstopTrit f) 0 (3*(L+1)) =
      shoalBand (ripstopTrit f) 0 (3*L) + 3*f (2*L+1)/(3*(L:ℝ)+2) := by
  have d : 2*T (2*L+1) = 3*(2*L+1)+1 := T_odd (Nat.odd_iff.mpr (by omega))
  have g : T (2*L+1) = 3*L+1+1 := by omega
  have p := h.stable (2*L+1) (by omega) (by omega)
  rw [g] at p
  rw [show 3*(L+1) = 3*L+1+1+1 by omega,ripstop_next,ripstop_next,ripstop_next]
  simp only [ripstopTrit,ite_eq_right (show ¬(3*L)%3 = 2 by omega),
    ite_eq_right (show ¬(3*L+1)%3 = 2 by omega),ite_eq_left (show (3*L+1+1)%3 = 2 by omega),p,
    zero_div,add_zero]
  push_cast
  ring

lemma ripstop_even (h : RipstopMark f r N) (v : 3*(L+1) ≤ N) :
    2*(shoalBand f 0 (2*(L+1)) - shoalBand f 0 (2*L)) =
      shoalBand f 0 (L+1) - shoalBand f 0 L + 2*f (2*L+1)/(2*(L:ℝ)+1) := by
  have e : f L = f (2*L) := by
    simpa only [T_even] using h.stable (2*L) (by omega) (by rw [T_even]; omega)
  rw [show 2*(L+1) = 2*L+1+1 by omega,ripstop_next,ripstop_next,ripstop_next f L,e]
  push_cast
  rw [div_mul_eq_div_div]
  ring

lemma ripstop_phi (f : ℕ → ℝ) (L : ℕ) :
    headlandFlux f L - ripstopC f (3*L) =
      2*shoalBand f 0 (2*L) - shoalBand f 0 L - shoalBand (ripstopTrit f) 0 (3*L) := by
  unfold ripstopC headlandFlux
  linarith only [headland_sum f (Nat.zero_le L) (show L ≤ 2*L by omega),
    headland_sum f (Nat.zero_le (2*L)) (show 2*L ≤ 3*L by omega)]

end CollatzConjecture.Ceiling.SignedClassTwoSeed

namespace CollatzConjecture.Ceiling.SignedClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors EndpointVariation RareOctaveFlux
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

noncomputable def ripstopToll (f : ℕ → ℝ) (i : ℕ) :=
  f (2*i+1)/((2*(i:ℝ)+1)*(3*i+2))

lemma ripstop_step (h : RipstopMark f r N) (v : 3*(L+1) ≤ N) :
    headlandFlux f (L+1) - ripstopC f (3*(L+1)) =
      headlandFlux f L - ripstopC f (3*L) + ripstopToll f L := by
  have g : 2*f (2*L+1)/(2*(L:ℝ)+1) - 3*f (2*L+1)/(3*(L:ℝ)+2) =
      ripstopToll f L := by
    unfold ripstopToll
    field_simp
    ring
  rw [ripstop_phi,ripstop_phi]
  linarith only [ripstop_odd h v,ripstop_even h v,g]

theorem ripstop_identity (h : RipstopMark f r N) (v : 3*L ≤ N) :
    headlandFlux f L - ripstopC f (3*L) = ∑ i ∈ range L, ripstopToll f i := by
  induction L with
  | zero => simp [headlandFlux,ripstopC,shoalBand]
  | succ L ih => rw [ripstop_step h v,ih (by omega),sum_range_succ]

noncomputable def ripstopReserve (r i : ℕ) : ℝ :=
  1/(2*((max r (2*i+1) : ℕ) : ℝ))

lemma ripstop_save (h : RipstopMark f r N) (i : ℕ) :
    ripstopToll f i + ripstopReserve r (i+1) ≤ ripstopReserve r i := by
  have r₀ := h.high
  unfold ripstopToll ripstopReserve
  by_cases e : 2*i+1 < r
  · rw [h.off _ e,zero_div,zero_add]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have a : max r (2*i+1) ≤ max r (2*(i+1)+1) := by omega
    exact_mod_cast Nat.mul_le_mul_left 2 a
  rw [max_eq_right (by omega : r ≤ 2*i+1),max_eq_right (by omega : r ≤ 2*(i+1)+1)]
  push_cast
  refine (add_le_add_left (div_le_div_of_nonneg_right (h.cap (2*i+1)) (by positivity)) _).trans ?_
  have hi : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  field_simp
  nlinarith

end CollatzConjecture.Ceiling.SignedClassTwoSeed

namespace CollatzConjecture.Ceiling.SignedClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors EndpointVariation RareOctaveFlux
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

lemma ripstop_cap (h : RipstopMark f r N) (L : ℕ) :
    (∑ i ∈ range L, ripstopToll f i) + ripstopReserve r L ≤ 1/(2*(r:ℝ)) := by
  induction L with
  | zero =>
    have u := h.high
    rw [sum_range_zero,zero_add,ripstopReserve,max_eq_left (by omega)]
  | succ L ih =>
    rw [sum_range_succ]
    linarith only [ih,ripstop_save h L]

/-- Class-2 excess with its sign, evaluated above b and below n. -/
noncomputable def ripstopExcess (f : ℕ → ℝ) (b n : ℕ) :=
  shoalBand (ripstopTrit f) b n - shoalBand f b n

/-- After skipping the negative seed, one interval pays the signed flux
and a positive reserve. Closure only has to hold inside the test box. -/
theorem ripstop_signed (h : RipstopMark f r N) (u : r < b) (v : 2*b ≤ 3*r)
    (e : b ≤ 3*L) (z : 3*L ≤ N) :
    headlandFlux f L + 1/(2*(r:ℝ)) + ripstopReserve r L ≤ ripstopExcess f b (3*L) := by
  have g : 1/(r:ℝ) = 2*(1/(2*(r:ℝ))) := by rw [div_mul_eq_div_div]; ring
  unfold ripstopExcess
  rw [← ripstop_interval _ e]
  linarith only [ripstop_identity h z,ripstop_cap h L,ripstop_seed h u v (e.trans z),g]

lemma ripstop_upper (h : RipstopMark f r N) (u : r < b) (v : 2*b ≤ 3*r)
    (e : b ≤ 3*L) (z : 3*L ≤ N) :
    headlandFlux f L + 1/(2*(r:ℝ)) ≤ ripstopExcess f b (3*L) := by
  refine le_trans (le_add_of_nonneg_right ?_) (ripstop_signed h u v e z)
  unfold ripstopReserve
  positivity

end CollatzConjecture.Ceiling.SignedClassTwoSeed

namespace CollatzConjecture.Ceiling.SignedClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors EndpointVariation RareOctaveFlux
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

lemma devore_toll (h : RipstopMark f r N) :
    ∃ V : ℝ, V ≤ 1/(2*(r:ℝ)) ∧
      Tendsto (fun n => ∑ i ∈ range n, ripstopToll f i) atTop (𝓝 V) := by
  let c := fun n => ∑ i ∈ range n, ripstopToll f i
  have a : Monotone c := by
    refine monotone_nat_of_le_succ fun i => ?_
    dsimp [c]
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (div_nonneg (h.pos _) (by positivity))
  have g : ∀ i, c i ≤ 1/(2*(r:ℝ)) := by
    intro i
    exact (le_add_of_nonneg_right (show 0 ≤ ripstopReserve r i by
      unfold ripstopReserve; positivity)).trans (ripstop_cap h i)
  have w : BddAbove (Set.range c) := by
    refine ⟨1/(2*(r:ℝ)),?_⟩
    rintro _ ⟨i,rfl⟩
    exact g i
  have l := tendsto_atTop_ciSup a w
  exact ⟨_,le_of_tendsto l (Eventually.of_forall g),l⟩

/-- The lower estimate carries the factor 2 * scale = log(4/3). -/
theorem devore_limit (h : ∀ N, RipstopMark f r N) (u : r < b) (v : 2*b ≤ 3*r)
    (d : Tendsto (Av f) atTop (𝓝 ρ)) :
    ∃ W : ℝ, 2*scale*ρ + 1/(2*(r:ℝ)) ≤ W ∧
      Tendsto (fun L => ripstopExcess f b (3*L)) atTop (𝓝 W) := by
  obtain ⟨V,hV,dV⟩ := devore_toll (h 0)
  refine ⟨2*scale*ρ - V - ripstopC f b,?_,?_⟩
  · have g : 1/(r:ℝ) = 2*(1/(2*(r:ℝ))) := by rw [div_mul_eq_div_div]; ring
    linarith only [ripstop_seed (h b) u v le_rfl,hV,g]
  refine (((headland_limit d).sub dV).sub_const (ripstopC f b)).congr' ?_
  filter_upwards [eventually_ge_atTop b] with i hi
  change headlandFlux f i - (∑ j ∈ range i, ripstopToll f j) - ripstopC f b =
    ripstopExcess f b (3*i)
  rw [← ripstop_identity (h (3*i)) le_rfl,sub_sub_cancel,ripstop_interval _ (by omega : b ≤ 3*i)]
  rfl

end CollatzConjecture.Ceiling.SignedClassTwoSeed

namespace CollatzConjecture.Ceiling.SignedClassTwoSeed
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors EndpointVariation RareOctaveFlux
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

lemma devore_start (p : 9 ≤ r) :
    ∃ c k : ℕ, (c = 3 ∨ c = 4) ∧ r < 3*(c*2^k) ∧ 2*(3*(c*2^k)) ≤ 3*r := by
  let k := Nat.log 2 (r/9)
  have a : 2^k ≤ r/9 := Nat.pow_log_le_self _ (by omega)
  have b : r/9 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  rw [pow_succ] at b
  by_cases t : r < 12*2^k
  · exact ⟨4,k,Or.inr rfl,by omega,by omega⟩
  refine ⟨3,k+1,Or.inl rfl,?_,?_⟩ <;> rw [pow_succ] <;> omega

noncomputable def devoreRun (f : ℕ → ℝ) (b n : ℕ) :=
  ∑ i ∈ range n, ripstopExcess f (b*2^i) (b*2^(i+1))

theorem devore_sum (f : ℕ → ℝ) (b n : ℕ) :
    devoreRun f b n = ripstopExcess f b (b*2^n) := by
  induction n with
  | zero => simp [devoreRun,ripstopExcess,shoalBand]
  | succ n ih =>
    rw [devoreRun,sum_range_succ,← devoreRun,ih]
    have a : b ≤ b*2^n := Nat.le_mul_of_pos_right _ (by positivity)
    have g : b*2^n ≤ b*2^(n+1) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    unfold ripstopExcess
    rw [← ripstop_interval _ a,← ripstop_interval _ g,← ripstop_interval _ (a.trans g)]
    ring

theorem devore_octaves (h : ∀ N, RipstopMark f r N) (p : 9 ≤ r)
    (d : Tendsto (Av f) atTop (𝓝 ρ)) :
    ∃ (c k : ℕ) (W : ℝ), (c = 3 ∨ c = 4) ∧ r < 3*(c*2^k) ∧ 2*(3*(c*2^k)) ≤ 3*r ∧
      2*scale*ρ + 1/(2*(r:ℝ)) ≤ W ∧ Tendsto (devoreRun f (3*(c*2^k))) atTop (𝓝 W) := by
  obtain ⟨c,k,j,u,v⟩ := devore_start p
  obtain ⟨W,a,w⟩ := devore_limit h u v d
  refine ⟨c,k,W,j,u,v,a,?_⟩
  have g : Tendsto (fun n : ℕ => c*2^k*2^n) atTop atTop := by
    have e : 0 < c*2^k := by omega
    exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ e)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  refine (w.comp g).congr' (Eventually.of_forall fun n => ?_)
  rw [devore_sum,Function.comp_apply,mul_assoc 3]

end CollatzConjecture.Ceiling.SignedClassTwoSeed
