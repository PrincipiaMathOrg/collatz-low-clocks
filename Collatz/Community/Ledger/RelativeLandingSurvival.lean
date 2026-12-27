import Collatz.Community.Ledger.FirstLandingSurvival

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
# Relative comparison in both directions after first passage

For the second descent question from Eric Hou. As in FirstLandingSurvival,
on uniform starts in [1,N] enter [0,R], count only actual entries and
test survival above K for n further shortcut steps, including date zero.
Let y be this probability with the original denominator and x the
probability of survival from uniform starts in [1,R] at the same n.

* surge_match. For k>=(350t)^5, n>=2k, R>=2^(5k), R>=2^(4k)(K+4)
  and N>=2^(4t)(R+1), |y-x| <= epsilon*x + B/t^a. This holds for
  every fixed epsilon>0, integer a>=0, all large t and uniformly
  in everything else.

For the new lower bound use a virtual sample of length 2^(350t)R.
A delay of 350t on that sample recovers any endpoint test from the
original R, by averaging triplings with the binomial law and using
RelativeEndpointTripling. Divide the virtual length by 3^(217t)
and round down. RelativeEndpointTripling keeps this longer date.
The length now lies between 2^(6t)R and 2^(7t)R. Almost every start
has already landed at date 350t or earlier by the parity moment.
Read survival from that landing, finally changing back to N with
pool_law. Accuracy on a rare event uses its own weight.

No bound on the amount of permanent or delayed survival is asserted.
Thanks to Eric Hou, Matthew Hart, Sven Ullrich, jtsonis, Lech Mazur
and the density group.
-/

namespace CollatzConjecture.Ceiling.RelativeLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling FirstLandingSurvival HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux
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

def surgeN (t R : ℕ) := 2^(350*t)*R/3^(217*t)

set_option exponentiation.threshold 800 in
lemma surge_size (t R : ℕ) :
    2^(6*t)*R ≤ surgeN t R ∧ surgeN t R ≤ 2^(7*t)*R := by
  have b : 2^(6*t)*3^(217*t) ≤ 2^(350*t) := by
    rw [pow_mul,pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide : 2^6*3^217 ≤ 2^350) _
  have g : 2^(350*t) ≤ 2^(7*t)*3^(217*t) := by
    rw [pow_mul,pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide : 2^350 ≤ 2^7*3^217) _
  unfold surgeN
  constructor
  · rw [Nat.le_div_iff_mul_le (by positivity),mul_right_comm]
    exact Nat.mul_le_mul_right _ b
  apply Nat.div_le_of_le_mul
  simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right R g

set_option exponentiation.threshold 800 in
lemma surge_grid (t : ℕ) (u : 0 < R) (h : ∀ i, 0 ≤ f i) (v : ∀ i, f i ≤ 1) :
    |Av f (2^(350*t)*R) - Av f (3^(217*t)*surgeN t R)| ≤ 1/(R:ℝ) := by
  let L := 2^(350*t)*R
  let M := 3^(217*t)*surgeN t R
  have p : 0 < surgeN t R := lt_of_lt_of_le (by positivity) (surge_size t R).1
  have b : 0 < M := by unfold M;positivity
  have l : M ≤ L := Nat.mul_div_le .. 
  have e : L < M + 3^(217*t) := by
    have := Nat.mod_add_div L (3^(217*t))
    have z := Nat.mod_lt L (by positivity : 0 < 3^(217*t))
    change L < 3^(217*t)*(L/3^(217*t)) + 3^(217*t)
    omega
  have a : 3^(217*t) ≤ 2^(350*t) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3^217 ≤ 2^350) _
  have r : (L:ℝ) - M ≤ (2:ℝ)^(350*t) := by
    rw [sub_le_iff_le_add']
    exact_mod_cast (show L ≤ M+2^(350*t) by omega)
  refine (weir_round b l h v).trans ?_
  rw [div_le_div_iff₀ (show 0 < (L:ℝ) by exact_mod_cast b.trans_le l) (by positivity),one_mul]
  simpa only [L,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) R)

end CollatzConjecture.Ceiling.RelativeLandingSurvival

namespace CollatzConjecture.Ceiling.RelativeLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling FirstLandingSurvival HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux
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

noncomputable def surgeRead (f : ℕ → ℝ) (s x : ℕ) := f (T^[s] x)
noncomputable def surgeProb (f : ℕ → ℝ) (s R : ℕ) := Av (surgeRead f s) R

lemma surge_many (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ k s N i : ℕ,
    q^5 ≤ k → 2*k ≤ s → 2^(5*k) ≤ N → i ≤ q →
    ∀ f : ℕ → ℝ, (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 1) →
    |surgeProb f s (3^i*N) - surgeProb f s N| ≤
      4/(q:ℝ)*surgeProb f s N + B/(q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := weir_many a
  refine ⟨B,h,?_⟩
  filter_upwards [v] with q r
  exact fun k s N i p l e b f u z => r k s N i p l e b
    (fun _ y => f y) (fun _ => u) (fun _ => z)

lemma surge_model (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ k s N d : ℕ,
    q^5 ≤ k → 2*k ≤ s → 2^(5*k) ≤ N → d ≤ q →
    ∀ f : ℕ → ℝ, (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 1) →
    |surgeProb f (s+d) (2^d*N) - surgeProb f s N| ≤
      4/(q:ℝ)*surgeProb f s N + B/(q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := surge_many a
  obtain ⟨D,C,m,c,z⟩ := weir_one (a+1)
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [v,eventually_ge_atTop D] with q r t
  intro k s N d p l e b f u w
  have g : q ≤ k := (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans p
  have y : 16^k ≤ N := by
    refine le_trans ?_ e
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  let Y := fun i => surgeProb f s (3^i*N)
  have x : |surgeProb f (s+d) (2^d*N) - shoreMean d Y| ≤
      d*(C/(k:ℝ)^(a+1)) :=
    weir_walk z (t.trans g) (by omega : k ≤ s) y 0 d (fun _ i => f i)
      (fun _ i => by rw [abs_of_nonneg (u i)]; exact w i)
  have k₀ : 0 < k := by omega
  have q₀ : 0 < q := by omega
  have j : d*(C/(k:ℝ)^(a+1)) ≤ C/(q:ℝ)^a := by
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast b.trans g : (d:ℝ) ≤ k)
      (by positivity : 0 ≤ C/(k:ℝ)^(a+1))).trans ?_
    rw [pow_succ,← div_div,mul_div_cancel₀ _ (by positivity)]
    exact div_le_div_of_nonneg_left c.le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_left g _)
  let W := 4/(q:ℝ)*surgeProb f s N+B/(q:ℝ)^a
  have A (i : ℕ) (u₀ : i ≤ d) : |Y i-surgeProb f s N| ≤ W :=
    r k s N i p l e (u₀.trans b) f u w
  have F : |shoreMean d Y-surgeProb f s N| ≤ W := by
    have H := (shore_abs_mean d (fun i => Y i-surgeProb f s N)).trans
      (shore_mean_le d (F:=fun _ => W) A)
    simpa only [shore_mean_sub,shore_mean_const] using H
  refine (abs_sub_le _ (shoreMean d Y) _).trans ((add_le_add (x.trans j) F).trans ?_)
  rw [add_div]
  unfold W
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.RelativeLandingSurvival

namespace CollatzConjecture.Ceiling.RelativeLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling FirstLandingSurvival HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux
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

lemma surge_lower (u : 0 ≤ X) (a : 0 ≤ α) (j : 2*α ≤ δ)
    (b : 0 ≤ B) (c : 0 ≤ C) (w : 0 ≤ W)
    (l : X-U₀ ≤ α*X+B) (r : L₀-Y ≤ α*Y+C) (m : U₀-L₀ ≤ W) :
    (1-δ)*X ≤ Y+(B+C+W) := by
  by_cases f : Y ≤ X
  · linarith only [mul_le_mul_of_nonneg_right j u,l,r,m,mul_le_mul_of_nonneg_left f a]
  have z : 0 ≤ δ := (by positivity : 0 ≤ 2*α).trans j
  linarith only [mul_nonneg z u,not_le.mp f,b,c,w]

lemma surge_rebase (a : ℕ) (u : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ k s R : ℕ,
    (350*t)^5 ≤ k → 2*k ≤ s → 2^(5*k) ≤ R →
    ∀ f : ℕ → ℝ, (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 1) →
    (1-δ)*surgeProb f s R ≤ surgeProb f (s+350*t) (surgeN t R) + B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := surge_model a
  obtain ⟨C,c,d⟩ := surge_many a
  obtain ⟨A,b,g⟩ := gulf_exp a 1 (by decide)
  refine ⟨B+C+A,by positivity,?_⟩
  have m : Tendsto (fun t : ℕ => 350*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t (by decide)) tendsto_id
  filter_upwards [m.eventually v,m.eventually d,pool_big u,eventually_ge_atTop 1]
    with t r z j t₀
  intro k s R i l e f f₁ f₂
  let Y := surgeN t R
  have y : R ≤ Y := (Nat.le_mul_of_pos_left _ (by positivity)).trans (surge_size t R).1
  have x := r k s R (350*t) i l e le_rfl f f₁ f₂
  have o := z k (s+350*t) Y (217*t) i (by omega) (e.trans y) (by omega) f f₁ f₂
  have p : 0 < R := lt_of_lt_of_le (by positivity) e
  have F : 1/(R:ℝ) ≤ A/(t:ℝ)^a := by
    have I : 350*t ≤ k := (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans i
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast e : (2:ℝ)^(5*k) ≤ R)).trans ((gulf_one t₀ _).trans
        (g _ _ t₀ (by omega)))
  have P : 2*(4/((350*t:ℕ):ℝ)) ≤ δ := by
    refine le_trans ?_ j
    push_cast
    field_simp
    norm_num
  have L (s R : ℕ) : 0 ≤ surgeProb f s R :=
    (weir_bounds (f:=surgeRead f s) (fun _ => f₁ _) (fun _ => f₂ _) R).1
  have G := surge_grid t p (f:=surgeRead f (s+350*t)) (fun _ => f₁ _) (fun _ => f₂ _)
  have D : (t:ℝ)^a ≤ ((350*t:ℕ):ℝ)^a :=
    by exact_mod_cast Nat.pow_le_pow_left (by omega : t ≤ 350*t) a
  rw [add_div,add_div]
  exact surge_lower (L ..) (by positivity) P (by positivity) (by positivity)
    (by positivity) (((abs_sub_le_iff.mp x).2).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_left h.le (by positivity) D)))
    (((abs_le.mp o).2).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_left c.le (by positivity) D))) ((abs_le.mp G).2.trans F)

end CollatzConjecture.Ceiling.RelativeLandingSurvival

namespace CollatzConjecture.Ceiling.RelativeLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling FirstLandingSurvival HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux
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

def SurgeLate (t R x : ℕ) := R < T^[350*t] x

lemma surge_late (p : 0 < t) (v : 2^(350*t) ≤ R) :
    (((range (surgeN t R)).filter (SurgeLate t R)).card:ℝ) /
       surgeN t R ≤ 2*((175:ℝ)/176)^t := by
  let L := surgeN t R
  let S := (range L).filter (SurgeLate t R)
  let j := Nat.log 2 L
  let h := Nat.log 2 R
  have b : R ≤ L := (Nat.le_mul_of_pos_left _ (by positivity)).trans (surge_size t R).1
  have l : 0 < L := lt_of_lt_of_le (by positivity) (v.trans b)
  have e : 350*t ≤ j := Nat.le_log_of_pow_le (by decide) (v.trans b)
  have r : j ≤ 7*t + h := by
    have m : 2^j < 2^(7*t+(h+1)) := by
      rw [pow_add]
      exact ((Nat.pow_log_le_self _ l.ne').trans (surge_size t R).2).trans_lt
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) R) (by positivity))
    have z := lt_of_not_ge (fun g => m.not_ge (Nat.pow_le_pow_right (by decide) g))
    omega
  have f : 2^(350*t)*2^(j+1-350*t) = 2^(j+1) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have w (x : ℕ) (u : x ∈ S) : x < 2^(j+1) :=
    (mem_range.mp (mem_filter.mp u).1).trans (Nat.lt_pow_succ_log_self (by decide) _)
  have i : S ⊆ range (2^(350*t)*2^(j+1-350*t)) :=
    fun x g => mem_range.mpr ((w x g).trans_eq f.symm)
  have z := gulf_rare i (m:=t) (by
    intro x g
    by_contra! h'
    have m := gulf_drop (w x g) (by omega : 350*t ≤ j+1)
      (by omega : j+1+1 ≤ h+71*t) h'
    exact (show R < T^[350*t] x from (mem_filter.mp g).2).not_ge
      (m.le.trans (Nat.pow_log_le_self _ (lt_of_lt_of_le (by positivity) v).ne')))
  have k : (2:ℝ)^(350*t)*2^(j+1-350*t) ≤ 2*L := by
    exact_mod_cast f.le.trans (by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ l.ne'))
  have g : 0 < surgeN t R := l
  rw [div_le_iff₀ (by positivity),show ((175:ℝ)/176)=(176/175:ℝ)⁻¹ by norm_num,
    inv_pow,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  push_cast at z
  exact z.trans k

end CollatzConjecture.Ceiling.RelativeLandingSurvival

namespace CollatzConjecture.Ceiling.RelativeLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling FirstLandingSurvival HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux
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

open MovingLanding (entry entry_above)

lemma surge_entry (p : T^[d] x ≤ R) (u : PoolStay K (n+d) x) :
    PoolDelay R K n x := by
  have b : ∃ t, T^[t] x ≤ R := ⟨_,p⟩
  have g : Nat.find b ≤ d := Nat.find_min' b p
  intro i h
  unfold entry
  rw [dite_eq_left b,← Function.iterate_add_apply]
  exact u _ (by omega)

noncomputable def surgeTest (K n s y : ℕ) := flag (PoolStay K (n-s) y)

lemma surge_source (e : s ≤ n) (K N : ℕ) :
    poolProb N K n ≤ surgeProb (surgeTest K n s) s N + 1/(N:ℝ) :=
  pool_before e K 0 N

lemma surge_target (t R K n s : ℕ) :
    surgeProb (surgeTest K n s) (s+350*t) (surgeN t R) ≤
      positiveStartsFraction (PoolDelay R K n) (surgeN t R) +
      ((2^(s+350*t)*K+4:ℕ):ℝ)/(surgeN t R) +
      (((range (surgeN t R)).filter (SurgeLate t R)).card:ℝ)/(surgeN t R) := by
  let L := surgeN t R
  let f := fun y => flag (PoolDelay R K n y)
  let g := fun y => flag (PoolStay K (n+350*t) y)
  have w : (∑ x ∈ range L, g x) ≤ (∑ x ∈ range L, f x) +
      (((range L).filter (SurgeLate t R)).card:ℝ) := by
    rw [← sum_boole,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have a : 0 ≤ f x := (flag_bounds _).1
    have b : g x ≤ 1 := (flag_bounds _).2
    by_cases v : SurgeLate t R x
    · rw [ite_eq_left v]
      exact b.trans (le_add_of_nonneg_left a)
    rw [ite_eq_right v,add_zero]
    unfold g f
    by_cases h : PoolStay K (n+350*t) x
    · rw [flag_yes h,flag_yes (surge_entry (le_of_not_gt v) h)]
    rw [flag_no h]
    exact (flag_bounds _).1
  have p := div_le_div_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) L)
  rw [add_div] at p
  have m := pool_after (s+350*t) K 0 (n+350*t) L
  have y := (abs_le.mp (gust_difference (PoolDelay R K n) L)).1
  have z := (abs_le.mp (gust_difference (PoolStay K (n+350*t)) L)).2
  have l : weirRead (poolRead K (n+350*t) (s+350*t)) (s+350*t) 0 =
      surgeRead (surgeTest K n s) (s+350*t) := by
    funext x
    simp only [weirRead,poolRead,surgeTest,surgeRead,Nat.add_sub_add_right]
    rfl
  rw [l] at m
  unfold poolProb at m
  unfold Av at m y z
  unfold f g L at p
  unfold L at m y z
  unfold surgeProb Av
  rw [show (2^(s+350*t)*K+4:ℕ) = 2^(s+350*t)*K+2+2 by omega,Nat.cast_add (2^(s+350*t)*K+2),Nat.cast_ofNat,add_div]
  simp only [div_eq_mul_inv] at p m y z ⊢
  linarith only [p,m,y,z]

end CollatzConjecture.Ceiling.RelativeLandingSurvival

namespace CollatzConjecture.Ceiling.RelativeLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling FirstLandingSurvival HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux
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

lemma surge_cost (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t k K R : ℕ, 0 < t → 350*t ≤ k →
    2^(5*k) ≤ R → 2^(4*k)*(K+4) ≤ R →
    1/(R:ℝ) ≤ B/(t:ℝ)^a ∧
    ((2^(2*k+350*t)*K+4:ℕ):ℝ)/(surgeN t R) +
      (((range (surgeN t R)).filter (SurgeLate t R)).card:ℝ)/(surgeN t R) ≤ B/(t:ℝ)^a := by
  obtain ⟨A,h,v⟩ := gulf_exp a 1 (by decide)
  obtain ⟨C,c,d⟩ := headland_exp a (by norm_num : (0:ℝ) ≤ 175/176) (by norm_num)
  refine ⟨A+2*C,by positivity,?_⟩
  intro t k K R p l u e
  have y : R ≤ surgeN t R := (Nat.le_mul_of_pos_left _ (by positivity)).trans (surge_size t R).1
  have b : 2^k ≤ R := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : k ≤ 5*k)).trans u
  have r : 0 < R := lt_of_lt_of_le (by positivity) b
  have z := r.trans_le y
  have x := (gulf_one p k).trans (v t k p (by omega))
  have g : 2^k*(2^(2*k+350*t)*K+4) ≤ R := by
    refine le_trans ?_ e
    rw [show 4*k=k+3*k by omega,pow_add 2 k (3*k),mul_assoc (2^k) (2^(3*k))]
    refine Nat.mul_le_mul_left _ ?_
    rw [mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.le_mul_of_pos_left _ (by positivity))
  rw [add_div,mul_div_assoc (2:ℝ)]
  refine ⟨((div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast b : (2:ℝ)^k ≤ R)).trans x).trans
    (le_add_of_nonneg_right (by positivity)),add_le_add (le_trans ?_ x)
    ((surge_late p ((Nat.pow_le_pow_right (by decide : 0 < 2) l).trans b)).trans
      (mul_le_mul_of_nonneg_left (d t p) (by norm_num)))⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast g.trans y

end CollatzConjecture.Ceiling.RelativeLandingSurvival

namespace CollatzConjecture.Ceiling.RelativeLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling FirstLandingSurvival HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux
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

lemma surge_reverse (a : ℕ) (u : 0 < δ) (o : δ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ k R K n : ℕ,
    (350*t)^5 ≤ k → 2*k ≤ n → 2^(5*k) ≤ R → 2^(4*k)*(K+4) ≤ R →
    (1-δ)*poolProb R K n ≤
      positiveStartsFraction (PoolDelay R K n) (surgeN t R) + B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := surge_rebase a u
  obtain ⟨C,c,d⟩ := surge_cost a
  refine ⟨B+2*C,by positivity,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with t r l
  intro k R K n i b e p
  have g : 350*t ≤ k := (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans i
  obtain ⟨x,y⟩ := d t k K R l g e p
  have j := r k (2*k) R i le_rfl e (surgeTest K n (2*k))
    (fun _ => (flag_bounds _).1) (fun _ => (flag_bounds _).2)
  have f := (surge_source b K R).trans (add_le_add le_rfl x)
  have w := surge_target t R K n (2*k)
  have m := mul_le_mul_of_nonneg_left f (sub_nonneg.mpr o)
  have z : 0 ≤ δ*(C/(t:ℝ)^a) := by positivity
  rw [add_div,mul_div_assoc (2:ℝ)]
  linarith only [m,z,w,j,y]

lemma surge_glue (d : 0 ≤ δ) (l : 4*δ ≤ ε) (p : 0 ≤ Y) (b : δ ≤ 1)
    (j : (1-δ)*Y ≤ (1+δ)*ρ+B) (v : (1-δ)*ρ ≤ X+C)
    (u : 0 ≤ B) :
    (1-ε)*Y ≤ X+(B+C) := by
  by_cases a : ρ ≤ Y
  · linarith only [j,v,mul_le_mul_of_nonneg_left a d,mul_le_mul_of_nonneg_right l p,
      mul_nonneg d p]
  linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge a) (sub_nonneg.mpr b),
    v,mul_le_mul_of_nonneg_right l p,mul_nonneg d p,u]

end CollatzConjecture.Ceiling.RelativeLandingSurvival

namespace CollatzConjecture.Ceiling.RelativeLandingSurvival
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FirstExitPredecessors Fork ComponentContrast OrdinarySurvivalLimit SelectedLandingRates PositiveStopLaw PrefixLandingLaw RelativeOctaveMean SharpSurvivalComparison RelativeCommonOrbit PassageCount UniformPassagePower RelativeEndpointTripling FirstLandingSurvival HarmonicResidues HarmonicParity CentralParityBit RareOctaveFlux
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

open MovingLanding (entry entry_above)

/-- Two-sided precision on survival after first landing, with no change
of the survival deadline between the two experiments. -/
theorem surge_match (a : ℕ) (u : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ k R K n N : ℕ,
    (350*t)^5 ≤ k → 2*k ≤ n → 2^(5*k) ≤ R → 2^(4*k)*(K+4) ≤ R →
    2^(4*t)*(R+1) ≤ N →
    |positiveStartsFraction (PoolDelay R K n) N - poolProb R K n| ≤
      ε*poolProb R K n+B/(t:ℝ)^a := by
  let δ := poolTol ε
  have p : 0 < δ := (pool_tol u).1
  have l : δ ≤ 1 := (pool_tol u).2.1.le
  have w : 4*δ ≤ ε := by
    unfold δ poolTol
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨B,h,v⟩ := surge_reverse a p l
  obtain ⟨C,c,d⟩ := pool_compare a u
  obtain ⟨D,A,z,b,q⟩ := pool_law a p
  refine ⟨C+B+A+A,by positivity,?_⟩
  filter_upwards [v,d,eventually_ge_atTop D] with t r g j
  intro k R K n N i s e f y
  have a₀ : 0 < t := by omega
  have o : 350*t ≤ k := (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans i
  have m : (5*t)^5 ≤ k :=
    (Nat.pow_le_pow_left (by omega : 5*t ≤ 350*t) 5).trans i
  have H : 2^(3*k)*(K+2) ≤ R :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 3*k ≤ 4*k)) (by omega : K+2 ≤ K+4)).trans f
  have x := g k R K n N m s e H y
  have L : 2^(6*t) ≤ R :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6*t ≤ 5*k)).trans e
  have R₀ : 0 < R := lt_of_lt_of_le (by positivity) L
  have P₁ : R ≤ N := (by omega : R ≤ R+1).trans
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans y)
  have P₂ : 2^(4*t)*(R+1) ≤ surgeN t R := by
    refine le_trans ?_ (surge_size t R).1
    refine (Nat.mul_le_mul_left _ (by omega : R+1 ≤ 2*R)).trans ?_
    rw [← mul_assoc,← pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have J : AboveRule (R+1) (PoolDelay R K n) := by
    intro x h'
    unfold PoolDelay
    rw [entry_above h']
  obtain ⟨ρ,J₀⟩ := AboveRule.limit J
  have j₁ := (abs_le.mp (q t N _ j (L.trans P₁) y _ J _ J₀)).1
  have j₂ := (abs_le.mp (q t (surgeN t R) _ j
    ((Nat.le_mul_of_pos_right _ R₀).trans (surge_size t R).1) P₂ _ J _ J₀)).2
  have t₀ := r k R K n i s e f
  have V : (1-δ)*poolProb R K n ≤ (1+δ)*ρ + (B+A)/(t:ℝ)^a := by
    rw [add_div]
    linarith only [t₀,j₂]
  have F : (1-δ)*ρ ≤ positiveStartsFraction (PoolDelay R K n) N + A/(t:ℝ)^a := by
    linarith only [j₁]
  have W := surge_glue p.le w (by unfold poolProb positiveStartsFraction;positivity) l V F
    (by positivity)
  have t₁ : 0 ≤ (B+A+A)/(t:ℝ)^a := by positivity
  have t₂ : 0 ≤ C/(t:ℝ)^a := by positivity
  simp only [add_div] at t₁ W ⊢
  exact abs_le.mpr ⟨by linarith only [W,t₂],by linarith only [x,t₁]⟩

end CollatzConjecture.Ceiling.RelativeLandingSurvival
