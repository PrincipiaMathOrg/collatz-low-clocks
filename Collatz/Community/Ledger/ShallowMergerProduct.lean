import Collatz.Community.Ledger.SummableLateMergers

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
# Summable depth deletion for the product of the two old sides

Second assertion of n-9e0baebdb7. At m=H+1 equal to 4 modulo 6
use all positive starts through H. On the incoming component
at (H+1)/3 count those who still fit H through the first k
shortcut steps, including all ordinary peaks. On the component
at (H+1)/2 count everyone. Multiply the two counts and divide by
(H+1)^2, obtaining tweedProduct H k. Count even cycle closures.
Use zero at all other heights.

* tweed_product. The sum over all H is finite for the clock
  floor(log_2 H / 200). Use the normalized merger charge when
  the receiver is large enough. A small receiver costs an error
  bounded by orbit_sparse_power along the distinct incoming peaks.
* tweed_shallow. The sum is finite even with the much earlier
  cutoff 55 * floor(log_4(floor(log_2 H))). The intervening dates
  are bounded by the geometric parity estimate crest_date_bound.
  One start and one date can name only one ordinary height.

Every skipped peak is restored. The absolute summability also
controls any sub-sample or masking of the terms. The full
unfiltered product away from the home component remains open.
Thanks to Matthew Hart for investigating the sharp cutoff.
-/

namespace CollatzConjecture.Ceiling.ShallowMergerProduct
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility OpenComponentPotential SummableLateMergers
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

/-- The incoming side has a unique last odd vertex. Keep every
candidate insertion, including ones closing cycles. -/
noncomputable def tweedArm (H : ℕ) :=
  if (H+1)%6=4 then Ceiling.piece H H ((H+1)/3) else ∅

lemma tweed_in (u : x ∈ tweedArm H) :
    (H+1)%6=4 ∧ x ∈ Icc 1 H ∧ Join H ((H+1)/3) x := by
  rw [tweedArm] at u
  split at u
  next v => exact ⟨v,mem_piece.mp u⟩
  simp at u

lemma tweed_limit (u : H < M) : tweedArm H ⊆ Icc 1 M :=
  fun _ m => Icc_subset_Icc le_rfl u.le (tweed_in m).2.1

lemma tweed_trace (x : ℕ) (u : ∀ H ∈ S, H < M) :
    ((S.filter (fun H => x ∈ tweedArm H)).card) ≤
      (Ceiling.traceSet (M-1) x).card := by
  apply card_le_card_of_injOn (fun H => (H+1)/3)
  · intro H h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨q,_,v⟩ := tweed_in e
    have := u H m
    obtain ⟨⟨j,b,_⟩,_⟩ := (nankeen_edges q).1.transport v
    change (H+1)/3 ∈ Ceiling.traceSet (M-1) x
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,⟨j,b⟩⟩
  intro H h K k eq
  have t := (tweed_in (mem_filter.mp h).2).1
  have s := (tweed_in (mem_filter.mp k).2).1
  dsimp at eq
  omega

lemma tweed_swap (u : ∀ H ∈ S, H < M) :
    (∑ H ∈ S, ((tweedArm H).card:ℝ)) ≤
      ∑ x ∈ Icc 1 M, ((Ceiling.traceSet (M-1) x).card:ℝ) := by
  have v (H : ℕ) (h : H ∈ S) :
      ((tweedArm H).card:ℝ) = ∑ x ∈ Icc 1 M, if x ∈ tweedArm H then (1:ℝ) else 0 := by
    rw [sum_boole]
    have b : (Icc 1 M).filter (fun x => x ∈ tweedArm H) = tweedArm H := by
      ext x
      rw [mem_filter]
      exact and_iff_right_of_imp (tweed_limit (u _ h) (x:=x))
    rw [b]
  rw [sum_congr rfl v,sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  exact_mod_cast tweed_trace x u

lemma tweed_sparse (v : 64 ≤ j) (u : ∀ H ∈ S, H < 2^(400*j)) :
    (∑ H ∈ S, ((tweedArm H).card:ℝ))*2^(14*j) ≤ ((2:ℝ)^(400*j))^2 := by
  let M := (2:ℕ)^(400*j)
  have z : M-1 < M := Nat.sub_lt (by unfold M; positivity) (by decide)
  refine (mul_le_mul_of_nonneg_right (tweed_swap u) (by positivity)).trans ?_
  rw [sum_mul]
  have h (x : ℕ) (_ : x ∈ Icc 1 M) :
      ((Ceiling.traceSet (M-1) x).card:ℝ)*2^(14*j) ≤ 2^(400*j) := by
    refine le_trans ?_ (orbit_sparse_power v x z)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (by positivity))) (by positivity)
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  unfold M
  push_cast
  ring

end CollatzConjecture.Ceiling.ShallowMergerProduct

namespace CollatzConjecture.Ceiling.ShallowMergerProduct
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility OpenComponentPotential SummableLateMergers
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

lemma tweed_part (H k y : ℕ) :
    nankeenSize H k y ≤ (Ceiling.piece H H y).card := by
  apply card_le_card
  intro x m
  have t := mem_filter.mp m
  exact mem_piece.mpr ⟨(mem_filter.mp t.1).1,t.2⟩

lemma tweed_unit (H y : ℕ) : (Ceiling.piece H H y).card ≤ H := by
  have h : (Ceiling.piece H H y).card ≤ (Icc 1 H).card := card_le_card (filter_subset ..)
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h

lemma tweed_split (H k y : ℕ) :
    (Ceiling.piece H H y).card ≤ nankeenSize H k y + 2^(2*k+1) := by
  let S := (crestRows H H k).filter (fun x => Join H y x)
  let A := (Ceiling.piece H H y).filter (fun x => ¬Visible (2*k) H x)
  have f : Ceiling.piece H H y ⊆ S ∪ A := by
    intro x m
    by_cases v : Visible (2*k) H x
    · obtain ⟨a,b⟩ := mem_piece.mp m
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨a,crest_of_visible v⟩,b⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,v⟩)
  exact ((card_le_card f).trans (card_union_le ..)).trans
    (Nat.add_le_add le_rfl (early_per_piece H H (2*k) y le_rfl))

noncomputable def tweedLeft (H k : ℕ) :=
  if (H+1)%6=4 then nankeenSize H k ((H+1)/3) else 0

noncomputable def tweedRight (H : ℕ) := (Ceiling.piece H H ((H+1)/2)).card

lemma tweed_pay (H k : ℕ) :
    tweedLeft H k * tweedRight H ≤
      nankeenCost H k * (H+1) + (tweedArm H).card * 2^(2*k+1) := by
  by_cases r : (H+1)%6=4
  case neg => simp [tweedLeft,r]
  let a := (H+1)/3
  let b := (H+1)/2
  have u : nankeenSize H k a * (Ceiling.piece H H b).card ≤ nankeenSize H k a * (H+1) :=
    Nat.mul_le_mul_left _ ((tweed_unit ..).trans (Nat.le_succ _))
  have s : nankeenSize H k a * (Ceiling.piece H H b).card ≤
      nankeenSize H k b * (H+1) + (Ceiling.piece H H a).card * 2^(2*k+1) := by
    refine (Nat.mul_le_mul_left _ (tweed_split H k b)).trans ?_
    rw [mul_add,mul_comm (nankeenSize H k b)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ((chenille_size ..).trans (Nat.le_succ _)))
      (Nat.mul_le_mul_right _ (tweed_part ..))
  rw [nankeenCost,tweedLeft,tweedRight,tweedArm,ite_eq_left r,ite_eq_left r,ite_eq_left r]
  split
  · exact u.trans (Nat.le_add_right ..)
  rcases le_total (nankeenSize H k a) (nankeenSize H k b) with l|l
  · rw [min_eq_left l]
    exact u.trans (Nat.le_add_right ..)
  rw [min_eq_right l]
  exact s

end CollatzConjecture.Ceiling.ShallowMergerProduct

namespace CollatzConjecture.Ceiling.ShallowMergerProduct
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility OpenComponentPotential SummableLateMergers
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

noncomputable def tweedProduct (H k : ℕ) :=
  ((tweedLeft H k:ℝ)*(tweedRight H:ℝ))/((H+1:ℕ):ℝ)^2

noncomputable def tweedExtra (H : ℕ) :=
  ((tweedArm H).card:ℝ)*2^(2*chenilleShort H+1)/((H+1:ℕ):ℝ)^2

lemma tweed_product_nn (H k : ℕ) : 0 ≤ tweedProduct H k := by unfold tweedProduct; positivity

lemma tweed_extra_nn (H : ℕ) : 0 ≤ tweedExtra H := by unfold tweedExtra; positivity

lemma tweed_product_upper (H : ℕ) :
    tweedProduct H (chenilleShort H) ≤ chenilleCost chenilleShort H + tweedExtra H := by
  let k := chenilleShort H
  have g : (tweedLeft H k:ℝ)*tweedRight H ≤
      (nankeenCost H k:ℝ)*((H+1:ℕ):ℝ)+(tweedArm H).card*(2:ℝ)^(2*k+1) :=
    by exact_mod_cast tweed_pay H k
  refine (div_le_div_of_nonneg_right g (by positivity : 0≤((H+1:ℕ):ℝ)^2)).trans_eq ?_
  rw [add_div,chenilleCost,tweedExtra]
  have z : 0 < ((H+1:ℕ):ℝ) := by positivity
  congr 1
  unfold k
  field_simp

lemma tweed_clock (a : H < 2^(400*j)) : 2*chenilleShort H + 1 ≤ 4*j + 1 := by
  unfold chenilleShort
  rcases Nat.eq_zero_or_pos H with rfl|u
  · simp
  have v := (Nat.log_lt_iff_lt_pow (by decide : 1<2) u.ne').2 a
  omega

lemma tweed_band (m : H ∈ Ico (2^(400*j)) (2^(400*(j+1)))) :
    tweedExtra H ≤ (2:ℝ)^(4*(j+1)+1) / ((2:ℝ)^(400*j))^2 * (tweedArm H).card := by
  obtain ⟨a,b⟩ := mem_Ico.mp m
  have t := tweed_clock b
  have u := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) t
  have e : (2:ℝ)^(400*j) ≤ ((H+1:ℕ):ℝ) := by exact_mod_cast a.trans (Nat.le_succ H)
  rw [div_mul_eq_mul_div,mul_comm _ ((tweedArm H).card:ℝ)]
  unfold tweedExtra
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity))
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) e 2))
  exact mul_le_mul_of_nonneg_left u (by positivity)

end CollatzConjecture.Ceiling.ShallowMergerProduct

namespace CollatzConjecture.Ceiling.ShallowMergerProduct
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility OpenComponentPotential SummableLateMergers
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

lemma tweed_band_cost (v : 64 ≤ j) :
    ∑ H ∈ Ico (2^(400*j)) (2^(400*(j+1))), tweedExtra H ≤ (2:ℝ)^792/2^(j+1) := by
  let S := Ico (2^(400*j)) (2^(400*(j+1)))
  have g : ∀ H ∈ S, H < 2^(400*(j+1)) := fun _ h => (mem_Ico.mp h).2
  have q := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^(14*(j+1)))).mpr
    (tweed_sparse (by omega : 64 ≤ j+1) g)
  have w := sum_le_sum (s:=S) fun _ h => tweed_band h
  rw [← mul_sum] at w
  refine w.trans ((mul_le_mul_of_nonneg_left q (by positivity)).trans ?_)
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity),← pow_mul,
    ← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem tweed_extra : Summable tweedExtra := by
  refine chenille_summable (by decide : 1 ≤ 400) (by norm_num : (0:ℝ)<1)
    tweed_extra_nn (F:=fun j => (2:ℝ)^792/2^j) (fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 64] with j v
  rw [one_mul]
  refine (tweed_band_cost v).trans_eq ?_
  rw [pow_succ]
  field_simp
  ring

/-- All starts through H on the receiving side. Only the incoming
side must fit the shortened crest check. Cycle closures included. -/
theorem tweed_product : Summable fun H => tweedProduct H (chenilleShort H) :=
  Summable.of_nonneg_of_le (fun _ => tweed_product_nn ..) tweed_product_upper
    (chenille_short.add tweed_extra)

end CollatzConjecture.Ceiling.ShallowMergerProduct

namespace CollatzConjecture.Ceiling.ShallowMergerProduct
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility OpenComponentPotential SummableLateMergers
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

lemma tweed_inside (p : UnderCrest i H x) : Inside H x (T^[i] x) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact Inside.refl (by simpa [crestFactor] using p 0 le_rfl)
  | succ i ih =>
    have f := ih (fun _ z => p _ (z.trans (Nat.le_succ i)))
    have t : 2*T^[i+1] x ≤ H := by simpa [crestFactor] using p _ le_rfl
    rw [Function.iterate_succ_apply'] at t ⊢
    exact f.trans (inside_step_of_peak (inside_end f) t)

lemma tweed_clock_exit (m : x ∈ tweedArm H) (p : UnderCrest i H x)
    (q : ¬UnderCrest (i+1) H x) : 2*T^[i+1] x=H+1 := by
  obtain ⟨r,_,h⟩ := tweed_in m
  have v := tweed_inside p
  have b := inside_end v
  have d : H < 2*T^[i+1] x := by
    by_contra! e
    refine q fun t l => ?_
    rcases lt_or_eq_of_le l with g|g
    · exact p t (Nat.le_of_lt_succ g)
    simpa [g,crestFactor] using e
  rw [Function.iterate_succ_apply'] at d ⊢
  have c : collatzStep (T^[i] x) = 2*T (T^[i] x) := by
    simp only [collatzStep,T,Nat.even_iff] at d ⊢
    split_ifs at d ⊢ <;> omega
  have z : Exit H x (T^[i] x) := ⟨v,c.trans_gt d⟩
  have g : collatzStep ((H+1)/3) = H+1 := by
    simp only [collatzStep,Nat.even_iff]
    split <;> omega
  rw [← c,z.unique ((nankeen_edges r).1.transport h),g]

lemma tweed_between (m : x ∈ tweedArm H) (p : UnderCrest t H x) (q : ¬UnderCrest k H x) :
    ∃ i ∈ Ioc t k, 2*T^[i] x=H+1 := by
  induction k with
  | zero => exact (q (fun j v => p j (by omega))).elim
  | succ k ih =>
    by_cases v : UnderCrest k H x
    · have h : t < k+1 := lt_of_not_ge (fun z => q fun j w => p j (w.trans z))
      exact ⟨_,mem_Ioc.mpr ⟨h,le_rfl⟩,tweed_clock_exit m v q⟩
    obtain ⟨i,u,l⟩ := ih v
    exact ⟨i,Ioc_subset_Ioc le_rfl (Nat.le_succ k) u,l⟩

lemma tweed_counts (H k : ℕ) :
    tweedLeft H k = ((tweedArm H).filter (UnderCrest k H)).card := by
  by_cases r : (H+1)%6=4
  case neg => simp [tweedLeft,tweedArm,r]
  rw [tweedLeft,tweedArm,ite_eq_left r,ite_eq_left r,nankeenSize,crestRows,Ceiling.piece]
  congr 1
  ext x
  simp only [mem_filter]
  tauto

end CollatzConjecture.Ceiling.ShallowMergerProduct

namespace CollatzConjecture.Ceiling.ShallowMergerProduct
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility OpenComponentPotential SummableLateMergers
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

noncomputable def tweedRows (j i H : ℕ) :=
  (crestAtDate (j+1) i).filter (fun x => 2*T^[i] x - 1 = H)

noncomputable def tweedFees (j t H : ℕ) :=
  ∑ i ∈ Ioc t (j+1), (tweedRows j i H).card

lemma tweed_bound (v : 1 ≤ j) (u : H ∈ Ico (2^j) (2^(j+1)))
    (g : k ≤ j+1) (t : ℕ) : tweedLeft H t ≤ tweedLeft H k + tweedFees j t H := by
  let S := (tweedArm H).filter (UnderCrest k H)
  let A := (Ioc t (j+1)).biUnion fun i => tweedRows j i H
  have b : (tweedArm H).filter (UnderCrest t H) ⊆ S ∪ A := by
    intro x h
    obtain ⟨m,l⟩ := mem_filter.mp h
    by_cases c : UnderCrest k H x
    · exact mem_union_left _ (mem_filter.mpr ⟨m,c⟩)
    obtain ⟨i,r,e⟩ := tweed_between m l c
    obtain ⟨a,w⟩ := mem_Ico.mp u
    have d : 2*2^(j+1-2) = 2^j := by
      rw [← pow_succ',show j+1-2+1=j by omega]
    have o := (mem_Icc.mp (tweed_in m).2.1).2
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,Ioc_subset_Ioc le_rfl g r,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (o.trans_lt w),by omega⟩,by omega⟩⟩)
  rw [tweed_counts,tweed_counts]
  exact ((card_le_card b).trans (card_union_le ..)).trans
    (Nat.add_le_add le_rfl card_biUnion_le)

lemma tweed_date (j i : ℕ) (S : Finset ℕ) :
    (∑ H ∈ S, (tweedRows j i H).card) ≤ (crestAtDate (j+1) i).card := by
  unfold tweedRows
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun x => 2*T^[i] x - 1)]
  exact card_filter_le ..

lemma tweed_all (j t : ℕ) (S : Finset ℕ) :
    (∑ H ∈ S, (tweedFees j t H:ℝ)) ≤ 6*(crestRatio^t/(1-crestRatio))*2^j := by
  have h : crestRatio < 1 := by norm_num [crestRatio]
  simp only [tweedFees,Nat.cast_sum]
  rw [sum_comm]
  have z (i : ℕ) (p : i ∈ Ioc t (j+1)) :
      (∑ H ∈ S, ((tweedRows j i H).card:ℝ)) ≤ 3*crestRatio^i*2^(j+1) := by
    rw [← Nat.cast_sum]
    exact (Nat.cast_le.mpr (tweed_date j i S)).trans (crest_date_bound (mem_Ioc.mp p).2)
  have f : (∑ i ∈ Ioc t (j+1), crestRatio^i) ≤ crestRatio^t/(1-crestRatio) := by
    refine le_trans ?_ (geom_sum_Ico_le_of_lt_one (m:=t) (n:=j+2) crestRatio_pos.le h)
    apply sum_le_sum_of_subset_of_nonneg
    · intro i p
      rw [mem_Ioc] at p
      exact mem_Ico.mpr ⟨p.1.le,by omega⟩
    exact fun _ _ _ => pow_nonneg crestRatio_pos.le _
  refine (sum_le_sum z).trans ?_
  rw [← sum_mul,← mul_sum,pow_succ]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ)≤3))
    (by positivity)).trans_eq ?_
  ring

end CollatzConjecture.Ceiling.ShallowMergerProduct

namespace CollatzConjecture.Ceiling.ShallowMergerProduct
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility OpenComponentPotential SummableLateMergers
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

def tweedDepth (j : ℕ) := 55*Nat.log 4 j

def tweedStop (H : ℕ) := tweedDepth (Nat.log 2 H)

lemma tweed_log (v : H ∈ Ico (2^j) (2^(j+1))) : Nat.log 2 H = j := by
  obtain ⟨m,l⟩ := mem_Ico.mp v
  have t := Nat.le_log_of_pow_le (by decide : 1<2) m
  have u : 0 < H := lt_of_lt_of_le (by positivity) m
  have h := (Nat.log_lt_iff_lt_pow (by decide : 1<2) u.ne').2 l
  omega

lemma tweed_decay (j : ℕ) :
    (∑ i ∈ Ico (2^(2*j)) (2^(2*(j+1))), crestRatio^(tweedDepth i)) ≤
      4*(4*crestRatio^55)^j := by
  have a : ∀ i ∈ Ico (2^(2*j)) (2^(2*(j+1))),
      crestRatio^(tweedDepth i) ≤ (crestRatio^55)^j := by
    intro i p
    have e : 4^j ≤ i := by
      rw [show (4:ℕ)=2^2 by decide,← pow_mul]
      exact (mem_Ico.mp p).1
    rw [tweedDepth,pow_mul]
    exact pow_le_pow_of_le_one (pow_nonneg crestRatio_pos.le _)
      (pow_le_one₀ crestRatio_pos.le (by norm_num [crestRatio])) (Nat.le_log_of_pow_le (by decide) e)
  refine (sum_le_sum a).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  have z : ((2^(2*(j+1))-2^(2*j):ℕ):ℝ) ≤ (4:ℝ)^(j+1) := by
    have h : (2:ℕ)^(2*(j+1))-2^(2*j) ≤ 4^(j+1) := by
      rw [pow_mul]
      exact Nat.sub_le .. 
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right z (pow_nonneg (pow_nonneg crestRatio_pos.le _) _)).trans_eq ?_
  rw [pow_succ',mul_pow,mul_assoc]

lemma tweed_budget : Summable fun j => crestRatio^(tweedDepth j) := by
  let c := 4*crestRatio^55
  have p : 0 < c := by norm_num [c,crestRatio]
  have u : c < 1 := by norm_num [c,crestRatio]
  have v : 0 < 1-c := sub_pos.mpr u
  let F : ℕ → ℝ := fun i => 4*c^i/(1-c)
  have f (i : ℕ) : 0 ≤ F i := by unfold F; positivity
  refine chenille_summable (by decide : 1 ≤ 2) (by norm_num : (0:ℝ)<1)
    (fun _ => pow_nonneg crestRatio_pos.le _) f (Eventually.of_forall fun j => ?_)
  rw [one_mul]
  refine (tweed_decay j).trans_eq ?_
  change 4*c^j = _
  unfold F
  rw [pow_succ,← sub_div,eq_div_iff v.ne']
  ring

end CollatzConjecture.Ceiling.ShallowMergerProduct

namespace CollatzConjecture.Ceiling.ShallowMergerProduct
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility OpenComponentPotential SummableLateMergers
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

noncomputable def tweedGap (H : ℕ) :=
  max (tweedProduct H (tweedStop H) - tweedProduct H (chenilleShort H)) 0

lemma tweed_right (H : ℕ) : (tweedRight H:ℝ) ≤ ((H+1:ℕ):ℝ) :=
  Nat.cast_le.mpr ((tweed_unit ..).trans (Nat.le_succ H))

lemma tweed_one (h : 1 ≤ j) (v : H ∈ Ico (2^j) (2^(j+1))) :
    tweedGap H ≤ tweedFees j (tweedDepth j) H / (2:ℝ)^j := by
  let k := chenilleShort H
  let t := tweedDepth j
  have b : k ≤ j+1 := by rw [show k=Nat.log 2 H/200 from rfl,tweed_log v]; omega
  have c : (tweedLeft H t:ℝ) ≤ tweedLeft H k + (tweedFees j t H:ℝ) :=
    by exact_mod_cast tweed_bound h v b t
  have g : (2:ℝ)^j ≤ ((H+1:ℕ):ℝ) :=
    by exact_mod_cast (mem_Ico.mp v).1.trans (Nat.le_succ H)
  have e : 0 < ((H+1:ℕ):ℝ) := by positivity
  rw [tweedGap,tweedStop,tweed_log v]
  refine max_le ?_ (by positivity)
  have f : (tweedFees j t H:ℝ)/((H+1:ℕ):ℝ) ≤ (tweedFees j t H:ℝ)/(2:ℝ)^j :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) g
  refine le_trans ?_ f
  change tweedProduct H t - tweedProduct H k ≤ _
  rw [tweedProduct,tweedProduct,← sub_div,← sub_mul]
  have z := mul_le_mul (sub_le_iff_le_add'.mpr c) (tweed_right H) (by positivity) (by positivity)
  refine (div_le_div_of_nonneg_right z (by positivity : 0≤((H+1:ℕ):ℝ)^2)).trans_eq ?_
  field_simp

lemma tweed_octave (h : 1 ≤ j) :
    (∑ H ∈ Ico (2^j) (2^(j+1)), tweedGap H) ≤
      (6/(1-crestRatio))*crestRatio^(tweedDepth j) := by
  refine (sum_le_sum (s:=Ico (2^j) (2^(j+1))) fun H m => tweed_one h m).trans ?_
  rw [← sum_div,div_le_iff₀ (by positivity)]
  exact (tweed_all j (tweedDepth j) _).trans_eq (by ring)

lemma tweed_gap : Summable tweedGap := by
  let f := fun j => 6/(1-crestRatio)*crestRatio^(tweedDepth j)
  have p (j : ℕ) : 0 ≤ f j := by
    have q : 0 < 1-crestRatio := by norm_num [crestRatio]
    have := crestRatio_pos
    unfold f
    positivity
  have a : Summable f := tweed_budget.mul_left _
  let F := fun j => (∑' i, f i) - ∑ i ∈ range j, f i
  have w (j : ℕ) : 0 ≤ F j :=
    sub_nonneg.mpr (a.sum_le_tsum (range j) fun _ _ => p _)
  refine chenille_summable (by decide : 1 ≤ 1) (by norm_num : (0:ℝ)<1)
    (fun _ => le_max_right ..) w ?_
  filter_upwards [eventually_ge_atTop 1] with j h
  rw [one_mul,one_mul,one_mul]
  refine (tweed_octave h).trans_eq ?_
  change f j = F j-F (j+1)
  unfold F
  rw [sum_range_succ]
  ring

theorem tweed_shallow : Summable fun H => tweedProduct H (tweedStop H) := by
  refine Summable.of_nonneg_of_le (fun _ => tweed_product_nn ..) (fun H => ?_)
    (tweed_gap.add tweed_product)
  exact sub_le_iff_le_add.mp (le_max_left ..)

end CollatzConjecture.Ceiling.ShallowMergerProduct
