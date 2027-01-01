import Collatz.Community.Ledger.StopResidueMixing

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
# Projected chi-square after the positive first stop

This proves the binary marginal in part (1) of n-523c87f928.
Take the positive stop with the extra slow sites from PositiveStopLaw,
restricted and renormalised to stops below 2^L. Keep the low L-k bits.
For every positive integer a, etamine_binary bounds the Pearson
chi-square to uniform by C_a/k^a for all sufficiently large k,
simultaneously for all L >= k.

etamine_law also allows any modulus coprime to 3 with enough room.
etamine_events uses StopResidueMixing with the high stops removed.
etamine_moment uses the third moment from StopAtomMoments, applies
Jensen on each residue fibre and then centres the masses. A scalar
interpolation inequality on each bin finishes the proof.

The coefficients and thresholds are existential. This gives no
numerical claim at ten bits, and no assertion for the law that
keeps all late landings after the exceptional high stops.
-/

namespace CollatzConjecture.Ceiling.ProjectedLandingEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PositiveStopLaw StopResidueMixing StopAtomMoments RareOctaveFlux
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

/-- Unnormalised weight of the true stop through R. -/
noncomputable def etamineLow (R : ℕ) (P : ℕ → Prop) : ℝ :=
  ∑ y ∈ range (R+1), flag (P y) * plumeMass R y

noncomputable def etamineTotal (R : ℕ) := etamineLow R (fun _ => True)

lemma etamine_total (R : ℕ) :
    etamineTotal R = ∑ y ∈ range (R+1), plumeMass R y := by
  simp [etamineTotal,etamineLow,flag]

lemma etamine_ripple (R : ℕ) (P : ℕ → Prop) :
    etamineLow R P = rippleStop R (fun y => y ≤ R ∧ P y) := by
  rw [rippleStop,delta_discrete _ (delta_flag _),
    tsum_eq_sum (s:=range (R+1))]
  · exact sum_congr rfl fun y h => by
      have u : y ≤ R := Nat.lt_succ_iff.mp (mem_range.mp h)
      simp [u,plumeMass]
  intro y h
  have n : ¬ y ≤ R := by simp at h;omega
  simp [n,flag]

lemma etamine_diff (R : ℕ) (P : ℕ → Prop) :
    |etamineLow R P - rippleStop R P| ≤ deltaMass delta_gate (fun y => flag (R < y)) := by
  rw [etamine_ripple,abs_sub_le_iff]
  exact ⟨ripple_change R (fun _ h => and_iff_right h),ripple_change R (fun _ h =>
    (and_iff_right h).symm)⟩

lemma etamine_one (R : ℕ) : rippleStop R (fun _ => True) = scale := by
  rw [rippleStop,delta_discrete _ (delta_flag _)]
  simpa [flag] using delta_point_total (delta_region R)

lemma etamine_total_diff (R : ℕ) :
    |etamineTotal R - scale| ≤ deltaMass delta_gate (fun y => flag (R < y)) := by
  simpa only [etamineTotal,etamine_one] using etamine_diff R (fun _ => True)

end CollatzConjecture.Ceiling.ProjectedLandingEnergy

namespace CollatzConjecture.Ceiling.ProjectedLandingEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PositiveStopLaw StopResidueMixing StopAtomMoments RareOctaveFlux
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

lemma etamine_high (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q R : ℕ, 1 ≤ q → 2^(2000*q) ≤ R →
      deltaMass delta_gate (fun y => flag (R < y)) ≤ B / (q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := plume_tail
  obtain ⟨C,c,w⟩ := headland_exp a (z:=(2:ℝ)⁻¹) (by norm_num) (by norm_num)
  refine ⟨B*C,by positivity,fun q R p l => (v q R p l).trans ?_⟩
  rw [div_eq_mul_inv,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (w q p)) h.le
  rw [inv_pow]
  gcongr
  · norm_num
  · omega

lemma etamine_mass (R : ℕ) (P : ℕ → Prop) :
    |rippleStop R (fun y => P y) - etamineLow R P| ≤
      deltaMass delta_gate (fun y => flag (R < y)) := by
  rw [abs_sub_comm]
  exact etamine_diff R P

theorem etamine_events (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R M : ℕ,
    2^(2000*q) ≤ R → 0 < M → Nat.Coprime 3 M → 2^(1100*q)*M ≤ R →
    ∀ P : ℕ → Prop, |etamineLow R (fun y => P (y%M)) -
      (∑ i ∈ range M, etamineLow R (fun _ => P i))/M| ≤ B/(q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := ripple_mix a u
  obtain ⟨C,g,w⟩ := etamine_high a
  refine ⟨B+2*C,by positivity,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with q r l
  intro R M e b p t P
  have h₁ := r R M e b p t (fun _ i => P i)
  have h₂ := (etamine_diff R (fun y => P (y%M))).trans (w q R l e)
  let f := fun i => rippleStop R (fun _ => P i)
  let g := fun i => etamineLow R (fun _ => P i)
  have h₃ : |(∑ i ∈ range M, f i)/M - (∑ i ∈ range M, g i)/M| ≤ C/(q:ℝ)^a := by
    rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M),
        div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs ..).trans ?_
    have a₀ (i : ℕ) : |f i-g i| ≤ C/(q:ℝ)^a :=
      (etamine_mass R _).trans (w q R l e)
    refine (sum_le_sum (s:=range M) fun i _ => a₀ i).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  unfold f g at h₃
  rw [abs_le]
  rw [abs_le] at h₁ h₂ h₃
  rw [add_div,mul_div_assoc]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

end CollatzConjecture.Ceiling.ProjectedLandingEnergy

namespace CollatzConjecture.Ceiling.ProjectedLandingEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PositiveStopLaw StopResidueMixing StopAtomMoments RareOctaveFlux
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

noncomputable def etamineCell (R M i : ℕ) :=
  ∑ y ∈ range (R+1) with y%M = i, plumeMass R y

noncomputable def etamineDev (R M i : ℕ) :=
  etamineCell R M i - etamineTotal R / M

lemma etamine_cell_nn (R M i : ℕ) : 0 ≤ etamineCell R M i :=
  sum_nonneg fun _ _ => plume_nn ..

lemma etamine_low_const (R : ℕ) (Q : Prop) :
    etamineLow R (fun _ => Q) = flag Q * etamineTotal R := by
  rw [etamine_total,mul_sum,etamineLow]

lemma etamine_cells (p : 0 < M) (P : ℕ → Prop) :
    (∑ i ∈ range M with P i, etamineCell R M i) =
      etamineLow R (fun y => P (y%M)) := by
  simp only [etamineCell,Finset.sum_filter,etamineLow]
  have z (i : ℕ) (F : ℕ → ℝ) :
      (if P i then ∑ y ∈ range (R+1), F y else 0) =
      ∑ y ∈ range (R+1), if P i then F y else 0 := by
    by_cases q : P i <;> simp [q]
  simp_rw [z]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single_of_mem (y%M) (mem_range.mpr (Nat.mod_lt _ p))]
  · by_cases a : P (y%M) <;> simp [flag,a]
  exact fun i _ ni => by simp [Ne.symm ni]

lemma etamine_devs (p : 0 < M) (P : ℕ → Prop) :
    (∑ i ∈ range M with P i, etamineDev R M i) =
      etamineLow R (fun y => P (y%M)) -
        (∑ i ∈ range M, etamineLow R (fun _ => P i))/M := by
  simp only [etamineDev,sum_sub_distrib]
  rw [etamine_cells p P,sum_filter,Finset.sum_div]
  refine congrArg (_-·) (sum_congr rfl fun i _ => ?_)
  rw [etamine_low_const]
  by_cases a : P i <;> simp [a,flag]

lemma etamine_l1 (p : 0 < M)
    (u : ∀ P : ℕ → Prop, |etamineLow R (fun y => P (y%M)) -
      (∑ i ∈ range M, etamineLow R (fun _ => P i))/M| ≤ B) :
    (∑ i ∈ range M, |etamineDev R M i|) ≤ 2*B := by
  let Q := fun i => etamineDev R M i < 0
  have v (P : ℕ → Prop) : |∑ i ∈ range M with P i, etamineDev R M i| ≤ B :=
    by rw [etamine_devs p P]; exact u P
  rw [← sum_filter_add_sum_filter_not (range M) Q,
    sum_congr rfl (fun _ m => abs_of_neg (mem_filter.mp m).2),
    sum_congr rfl (fun _ m => abs_of_nonneg (not_lt.mp (mem_filter.mp m).2)),sum_neg_distrib]
  rw [two_mul]
  refine add_le_add (neg_le.mpr (abs_le.mp (v Q)).1) ?_
  refine le_trans (le_of_eq ?_) (abs_le.mp (v (fun i => ¬Q i))).2
  exact sum_congr (by ext; simp [Q]) (fun _ _ => rfl)

end CollatzConjecture.Ceiling.ProjectedLandingEnergy

namespace CollatzConjecture.Ceiling.ProjectedLandingEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PositiveStopLaw StopResidueMixing StopAtomMoments RareOctaveFlux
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

lemma etamine_card (_p : 0 < M) (l : M ≤ R) (i : ℕ) :
    M * ((range (R+1)).filter (fun y => y%M = i)).card ≤ 2*R := by
  let S := (range (R+1)).filter (fun y => y%M = i)
  have f : S.card ≤ (range (R/M+1)).card := by
    refine card_le_card_of_injOn (fun y => y/M) ?_ ?_
    · intro y a
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp a).1))))
    intro x h y k e
    change x / M = y / M at e
    have d : x%M = y%M := (mem_filter.mp h).2.trans (mem_filter.mp k).2.symm
    rw [← Nat.div_add_mod x M,← Nat.div_add_mod y M,e,d]
  rw [card_range] at f
  refine (Nat.mul_le_mul_left M f).trans ?_
  rw [mul_add,mul_one]
  have z := Nat.mul_div_le R M
  omega

lemma etamine_cube (p : 0 < M) (l : M ≤ R) (i : ℕ) :
    (M:ℝ)^2 * etamineCell R M i ^ 3 ≤
    (2*(R:ℝ))^2 * ∑ y ∈ range (R+1) with y%M = i, plumeMass R y ^ 3 := by
  let S := (range (R+1)).filter (fun y => y%M = i)
  have v := plume_jensen S 2 (plume_nn R)
  have u : (M:ℝ) * (S.card:ℝ) ≤ 2*R := by exact_mod_cast etamine_card p l i
  refine (mul_le_mul_of_nonneg_left v (sq_nonneg (M:ℝ))).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) u 2)
    (sum_nonneg fun y _ => pow_nonneg (plume_nn R y) _)

lemma etamine_cubes (p : 0 < M) (l : M ≤ R) :
    (M:ℝ)^2 * (∑ i ∈ range M, etamineCell R M i ^ 3) ≤
    (2*(R:ℝ))^2 * ∑ y ∈ range (R+1), plumeMass R y ^ 3 := by
  rw [mul_sum]
  refine (sum_le_sum (s:=range M) fun i _ => etamine_cube p l i).trans_eq ?_
  rw [← mul_sum]
  refine congrArg (_*·) ?_
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by simp [Nat.mod_lt y p]

end CollatzConjecture.Ceiling.ProjectedLandingEnergy

namespace CollatzConjecture.Ceiling.ProjectedLandingEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PositiveStopLaw StopResidueMixing StopAtomMoments RareOctaveFlux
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

lemma etamine_total_nn (R : ℕ) : 0 ≤ etamineTotal R := by
  rw [etamine_total]
  exact sum_nonneg fun _ _ => plume_nn ..

lemma etamine_total_le (R : ℕ) : etamineTotal R ≤ scale := by
  rw [etamine_total]
  exact plume_total ..

lemma etamine_pow (a : 0 ≤ X) (b : 0 ≤ Y) : |X-Y|^3 ≤ X^3+Y^3 := by
  rcases le_total X Y with p|p
  · rw [abs_of_nonpos (sub_nonpos.mpr p),neg_sub]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr p) (sub_le_self Y a) 3).trans
      (le_add_of_nonneg_left (pow_nonneg a _))
  rw [abs_of_nonneg (sub_nonneg.mpr p)]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr p) (sub_le_self X b) 3).trans
    (le_add_of_nonneg_right (pow_nonneg b _))

lemma etamine_central (p : 0 < M) :
    (M:ℝ)^2 * (∑ i ∈ range M, |etamineDev R M i|^3) ≤
      (M:ℝ)^2 * (∑ i ∈ range M, etamineCell R M i ^ 3) + scale^3 := by
  have n := div_nonneg (etamine_total_nn R) (Nat.cast_nonneg (α:=ℝ) M)
  have a := sum_le_sum (s:=range M) fun i _ =>
    etamine_pow (etamine_cell_nn R M i) n
  refine (mul_le_mul_of_nonneg_left a (sq_nonneg (M:ℝ))).trans ?_
  rw [sum_add_distrib,mul_add,sum_const,card_range,nsmul_eq_mul]
  refine add_le_add le_rfl (le_trans ?_
    (pow_le_pow_left₀ (etamine_total_nn R) (etamine_total_le R) 3))
  apply le_of_eq
  field_simp

theorem etamine_moment :
    ∃ B : ℝ, 0 < B ∧ ∀ R M : ℕ, 4 ≤ R → 0 < M → M ≤ R →
      (M:ℝ)^2 * (∑ i ∈ range M, |etamineDev R M i|^3) ≤ B := by
  obtain ⟨B,h,v⟩ := plume_moment 2
  have t := scale_pos
  refine ⟨4*B+scale^3,by positivity,fun R M b p l => (etamine_central p).trans ?_⟩
  refine add_le_add ((etamine_cubes p l).trans ?_) le_rfl
  rw [mul_pow,mul_assoc]
  norm_num
  exact v R b (range (R+1))

end CollatzConjecture.Ceiling.ProjectedLandingEnergy

namespace CollatzConjecture.Ceiling.ProjectedLandingEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PositiveStopLaw StopResidueMixing StopAtomMoments RareOctaveFlux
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

lemma etamine_interpolate (U W : ℝ) (x : ℝ) :
    W * (U * x^2) ≤ W^2 * |x| + U^2 * |x|^3 := by
  rw [← sq_abs x]
  have h := mul_nonneg (abs_nonneg x) (sq_nonneg (W-U*|x|))
  have g := mul_nonneg (abs_nonneg x) (sq_nonneg (W+U*|x|))
  linarith only [h,g]

noncomputable def etamineRaw (R M : ℕ) :=
  (M:ℝ) * ∑ i ∈ range M, etamineDev R M i ^ 2

lemma etamine_budget (W : ℝ) (R M : ℕ) :
    W * etamineRaw R M ≤ W^2 * (∑ i ∈ range M, |etamineDev R M i|) +
      (M:ℝ)^2 * (∑ i ∈ range M, |etamineDev R M i|^3) := by
  rw [etamineRaw,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => etamine_interpolate ..

theorem etamine_raw (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R M : ℕ,
    2^(2000*q) ≤ R → 0 < M → Nat.Coprime 3 M → 2^(1100*q)*M ≤ R →
    etamineRaw R M ≤ B/(q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := etamine_events (a*2) (by omega)
  obtain ⟨C,c,w⟩ := etamine_moment
  refine ⟨2*B+C,by positivity,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with q r l
  intro R M e b p t
  have E : 4 ≤ R := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ 2000*q by omega)) e
  have L : M ≤ R := (Nat.le_mul_of_pos_left M (by positivity)).trans t
  have f := etamine_l1 b (r R M e b p t)
  rw [pow_mul] at f
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (etamine_budget _ _ _).trans (add_le_add ?_ (w R M E b L))
  exact (mul_le_mul_of_nonneg_left f (sq_nonneg _)).trans_eq (by field_simp)

end CollatzConjecture.Ceiling.ProjectedLandingEnergy

namespace CollatzConjecture.Ceiling.ProjectedLandingEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PositiveStopLaw StopResidueMixing StopAtomMoments RareOctaveFlux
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

lemma etamine_late :
    ∀ᶠ q : ℕ in atTop, ∀ R : ℕ, 2^(2000*q) ≤ R → scale/2 ≤ etamineTotal R := by
  obtain ⟨B,h,v⟩ := etamine_high 1
  obtain ⟨D,g⟩ := exists_nat_gt (B / (scale/2))
  have p := scale_pos
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 1] with q d l
  intro R e
  have n : B / (scale/2) < q := g.trans_le (by exact_mod_cast d)
  have f : B / (q:ℝ)^1 ≤ scale/2 := by
    rw [pow_one,div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp n).le
  have t := (etamine_total_diff R).trans ((v _ _ l e).trans f)
  linarith only [(abs_le.mp t).1]

/-- Pearson chi-square from uniform on residues, after conditioning on
the positive stop lying at or below R. -/
noncomputable def etamineChi (R M : ℕ) :=
  (M:ℝ) * ∑ i ∈ range M,
    (etamineCell R M i/etamineTotal R - 1/M)^2

lemma etamine_chi_eq (t : 0 < etamineTotal R) :
    etamineChi R M = etamineRaw R M / etamineTotal R ^ 2 := by
  rw [etamineChi,etamineRaw,mul_div_assoc,Finset.sum_div]
  refine congrArg (_*·) (sum_congr rfl fun i _ => ?_)
  rw [← div_pow,etamineDev,sub_div,div_right_comm (etamineTotal R),div_self t.ne']

theorem etamine_law (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R M : ℕ,
    2^(2000*q) ≤ R → 0 < M → Nat.Coprime 3 M → 2^(1100*q)*M ≤ R →
    scale/2 ≤ etamineTotal R ∧ etamineChi R M ≤ B/(q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := etamine_raw a u
  have g := scale_pos
  refine ⟨B/(scale/2)^2,by positivity,?_⟩
  filter_upwards [v,etamine_late] with q r w
  intro R M e b p t
  have f := w R e
  refine ⟨f,?_⟩
  rw [etamine_chi_eq ((by positivity : 0 < scale/2).trans_le f),
    div_right_comm B]
  exact div_le_div₀ (by positivity) (r R M e b p t) (by positivity)
    (pow_le_pow_left₀ (by positivity) f 2)

theorem etamine_mass_sum (p : 0 < M) (h : 0 < etamineTotal R) :
    (∑ i ∈ range M, etamineCell R M i / etamineTotal R) = 1 := by
  rw [← Finset.sum_div]
  have v := etamine_cells (R:=R) p (fun _ => True)
  simp only [filter_true] at v
  exact v ▸ div_self h.ne'

end CollatzConjecture.Ceiling.ProjectedLandingEnergy

namespace CollatzConjecture.Ceiling.ProjectedLandingEnergy
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PositiveStopLaw StopResidueMixing StopAtomMoments RareOctaveFlux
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

/-- Keep the low L-k bits at first stop below 2^L. Only k has to
diverge. Both the coefficient and the threshold are existential. -/
theorem etamine_binary (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ L ≥ k,
      scale/2 ≤ etamineTotal (2^L-1) ∧
      etamineChi (2^L-1) (2^(L-k)) ≤ B/(k:ℝ)^a := by
  obtain ⟨B,h,v⟩ := etamine_law a u
  obtain ⟨D,s⟩ := eventually_atTop.1 v
  refine ⟨B*4200^a,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2100*(D+1))] with k r
  intro L l
  let q := k/2100
  have p : 0 < q := by unfold q;omega
  have d : D ≤ q := by unfold q;omega
  have w (i : ℕ) (i₀ : i < L) : 2^i ≤ 2^L-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) i₀
    omega
  have e := w (2000*q) (by unfold q;omega)
  have f : 2^(1100*q)*2^(L-k) ≤ 2^L-1 := by
    rw [← pow_add]
    exact w _ (by unfold q;omega)
  have b := s q d _ _ e (by positivity : 0 < 2^(L-k)) ((by decide : Nat.Coprime 3 2).pow_right _) f
  refine ⟨b.1,b.2.trans ?_⟩
  have c : (k:ℝ) ≤ 4200*(q:ℝ) := by
    exact_mod_cast (show k ≤ 4200*q by unfold q;omega)
  have n : 0 < k := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c a) h.le

end CollatzConjecture.Ceiling.ProjectedLandingEnergy
