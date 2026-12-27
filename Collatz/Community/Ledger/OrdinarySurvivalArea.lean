import Collatz.Community.Ledger.OrdinarySurvivalLimit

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
# Ordinary survival area and the reciprocal deficit at 4

For Ryan Sandford n-070bb2b0c9, Anton Shakov n-a9bd8a5d1a and
Matthew Hart n-9443a4ec93. Uses RareOctaveFlux based on Sven
Ullrich n-ec5c699490, the slow-site method of Eric Hou, and the
community trit and density modules by jtsonis based on work by
Lech Mazur.

Let V_b(m) be the fraction of all starts in [16,2^(100m)]
remaining above 15 through shortcut date 64 b m, including date
zero and the indicated date. Put S_b(N)=sum_{m<N} V_b(m), setting
V_b(0)=0. L(N) is the cumulative deficit of the reciprocal levels
at 4 (channelGap N).

* helm_lower, helm_upper. Comparisons at a single date with the
  stop law and its shifted version, up to every inverse power.
* helm_direct, helm_reverse. For each integer b >= 8,
    S_b(N) <= 160 L(N) + O(1),   L(N) <= 128 b S_b(N) + O_b(1).
  In the second direction positive b suffices.
* helm_log. The two logarithmic upper bounds are equivalent.
* helm_score. An O(log N) upper on this one ordinary sum suffices
  for the selected signed upper at all M <= k under the cutoff
  conditions. No 1/m bound on every layer is assumed.

Neither logarithmic upper is established here.
-/

namespace CollatzConjecture.Ceiling.OrdinarySurvivalArea
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour LandingDelayComparison PrefixScoreComparison UnweightedSurvivalTransfer OrdinarySurvivalLimit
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

lemma helm_prefix (b : 0 ≤ B)
    (u : ∀ i ≥ k, (((Ico (2^i) (2*2^i)).filter P).card:ℝ) ≤ 2^i*B) :
    ∀ d ≥ k, (((range (2^d)).filter P).card:ℝ) ≤ 2^k+2^d*B := by
  intro d h
  induction d,h using Nat.le_induction with
  | base =>
    have v := Nat.cast_le (α:=ℝ) |>.mpr
      (card_le_card (filter_subset P (range (2^k))))
    rw [card_range] at v
    push_cast at v
    exact v.trans (le_add_of_nonneg_right (by positivity))
  | succ d h ih =>
    have r : (range (2^(d+1))).filter P ⊆
        (range (2^d)).filter P ∪ (Ico (2^d) (2*2^d)).filter P := by
      intro x g
      obtain ⟨a,t⟩ := mem_filter.mp g
      rw [mem_range,pow_succ'] at a
      rcases lt_or_ge x (2^d) with l|l
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr l,t⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨l,a⟩,t⟩)
    have v := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card r).trans (card_union_le ..))
    rw [Nat.cast_add] at v
    exact v.trans ((add_le_add ih (u _ h)).trans_eq (by rw [pow_succ];ring))

lemma helm_boundary (b : 0 ≤ B)
    (u : ∀ i ≥ 4*m, (((Ico (2^i) (2*2^i)).filter P).card:ℝ) ≤ 2^i*B) :
    positiveStartsFraction P (2^(100*m)) ≤ 1/(2:ℝ)^(96*m)+2*B := by
  have v : population P (2^(100*m)) ⊆ (range (2^(100*m+1))).filter P := by
    intro x h
    obtain ⟨e,g⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_Icc.mp e).2.trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))),g⟩
  rw [← population_rate,div_le_iff₀ (by positivity)]
  refine ((Nat.cast_le.mpr (card_le_card v)).trans (helm_prefix b u _ (by omega))).trans_eq ?_
  push_cast
  rw [add_mul,one_div,show ((2:ℝ)^(96*m))⁻¹ * 2^(100*m) = 2^(4*m) from ?_]
  · rw [pow_succ];ring
  rw [show 100*m=96*m+4*m by omega,pow_add,inv_mul_cancel_left₀ (by positivity)]

end CollatzConjecture.Ceiling.OrdinarySurvivalArea

namespace CollatzConjecture.Ceiling.OrdinarySurvivalArea
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour LandingDelayComparison PrefixScoreComparison UnweightedSurvivalTransfer OrdinarySurvivalLimit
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

lemma helm_size (v : 64 ≤ m) (q : 4*m ≤ i) :
    16^m ≤ (2:ℕ)^i ∧ 2^m*(gulfFloor m+1) ≤ 2^i := by
  rw [show (16:ℕ) = 2^4 by decide,← pow_mul,← (gulf_floor v).2.1,← pow_add]
  exact ⟨Nat.pow_le_pow_right (by decide) q,Nat.pow_le_pow_right (by decide) (by omega)⟩

lemma helm_octave (h : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 0 < B ∧ ∀ m : ℕ, D ≤ m →
      positiveStartsFraction (GulfLate m) (2^(100*m)) ≤
        80*deltaDelay delta_gate m+B/(m:ℝ)^a := by
  obtain ⟨D,A,_,p,g⟩ := bank_flux h
  obtain ⟨B,r,f⟩ := gulf_exp a 1 (by decide)
  obtain ⟨w,u,_⟩ := gulf_mean
  refine ⟨D+64,40*A+B,by positivity,?_⟩
  intro m l
  have v : 64 ≤ m := by omega
  have t : 0 < m := by omega
  have e := delta_tail_nn delta_gate m
  have z : ∀ i ≥ 4*m, (((Ico (2^i) (2*2^i)).filter (GulfLate m)).card:ℝ) ≤
      2^i*(40*deltaDelay delta_gate m + 20*(A/(m:ℝ)^a)) := by
    intro i q
    obtain ⟨b,c⟩ := helm_size v q
    have d := (g m _ _ _ (by omega) b c _ (u m)).2
    rw [bankFirst,div_le_iff₀ (by positivity)] at d
    have y := (le_div_iff₀ scale_pos).mp (gulf_delay v (u m))
    refine d.trans ?_
    push_cast
    rw [mul_comm (2^i:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [y]) (by positivity)
  have a₀ := helm_boundary (by positivity) z
  have a₁ := (gulf_one t (96*m)).trans (f _ _ t (by omega))
  rw [add_div,mul_div_assoc]
  linarith only [a₀,a₁]

end CollatzConjecture.Ceiling.OrdinarySurvivalArea

namespace CollatzConjecture.Ceiling.OrdinarySurvivalArea
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour LandingDelayComparison PrefixScoreComparison UnweightedSurvivalTransfer OrdinarySurvivalLimit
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

lemma helm_ratio (v : 1 ≤ m) (n : ℕ) :
    bankRaw ((2^m)^100) n ≤ 2*gulfRaw m n := by
  let X := (2:ℕ)^(100*m)
  have e : (30:ℝ) ≤ (X:ℝ) := by
    exact_mod_cast (show 30 ≤ 2^5 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega : 5 ≤ 100*m))
  have p : 0 < (X:ℝ) := by unfold X;positivity
  have t : 1/2 ≤ 1 - 15/(X:ℝ) := by
    have := (div_le_iff₀ p).mpr (show (15:ℝ) ≤ (1/2)*X by linarith only [e])
    linarith only [this]
  have z : 0 ≤ gulfRaw m n := by rw [gulfRaw,← population_rate];positivity
  rw [gulf_raw,div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) t)]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left t (by positivity))

theorem helm_upper (h : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 0 < B ∧ ∀ m n : ℕ, D ≤ m → 512*m ≤ n →
      bankRaw ((2^m)^100) n ≤ 160*deltaDelay delta_gate m+B/(m:ℝ)^a := by
  obtain ⟨D,A,p,f⟩ := helm_octave h
  obtain ⟨B,r,g⟩ := gulf_rate a
  refine ⟨D+439040000,2*A+2*B,by positivity,?_⟩
  intro m n v q
  have d := g m (by omega)
  dsimp only at d
  rw [mul_comm _ (B/(m:ℝ)^a)] at d
  have z := (div_le_iff₀ (by positivity)).mpr d
  rw [population_rate] at z
  have i := (gulf_window (by omega) q).trans (add_le_add (f m (by omega)) z)
  rw [add_div,mul_div_assoc,mul_div_assoc]
  linarith only [i,helm_ratio (by omega : 1 ≤ m) n]

end CollatzConjecture.Ceiling.OrdinarySurvivalArea

namespace CollatzConjecture.Ceiling.OrdinarySurvivalArea
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour LandingDelayComparison PrefixScoreComparison UnweightedSurvivalTransfer OrdinarySurvivalLimit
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

/-- The converse uses the final octave in the sample and advances
the absolute time by 32 for the small possible returns from 1 to 15. -/
theorem helm_lower (h : 0 < a) :
    ∃ (D : ℕ) (B : ℝ), 0 < B ∧ ∀ m n : ℕ, D ≤ m →
      straitDelay delta_gate (n+32) ≤ 2*bankRaw ((2^m)^100) n+B/(m:ℝ)^a := by
  obtain ⟨D,A,_,p,g⟩ := bank_flux h
  obtain ⟨B,r,f⟩ := gulf_exp a 22400 (by decide)
  obtain ⟨C,c,w⟩ := strait_lower
  refine ⟨D+22400,A+C*B,by positivity,?_⟩
  intro m n v
  have t : 0 < m := by omega
  have z : 64 ≤ m := by omega
  let L := (2:ℕ)^(100*m-1)
  have l : 16 ≤ L := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 4 ≤ 100*m-1)
  have e : 2*L = (2^m)^100 := by
    unfold L
    rw [← pow_succ',← pow_mul,show 100*m-1+1=m*100 by omega]
  have s : facetStable (gulfFloor m+1) (EstuaryLate (gulfFloor m) (n+32)) :=
    fun _ e => estuary_above e _
  obtain ⟨d,u⟩ := facet_mean s
  obtain ⟨i,j⟩ := helm_size z (by omega : 4*m ≤ 100*m-1)
  have k := (g m _ _ _ (by omega) i j _ u).1.trans
    ((bank_mass (by omega : 0 < L) (gulf_floor z).1 n).trans
      (bank_compare l e.le (e.ge.trans (by omega)) _))
  have b := w _ _ _ (gulf_floor z).2.1.le _ u
  have y := (gulf_one t (5*(m/32/350))).trans (f _ _ t (by omega))
  have q := mul_le_mul_of_nonneg_left y c.le
  have x : 0 ≤ bankRaw ((2^m)^100) n := by
    have := (bank_octave_nn L n).trans (bank_compare l e.le (e.ge.trans (by omega)) _)
    linarith only [this]
  have z₁ : 0 ≤ A/(m:ℝ)^a := by positivity
  rw [← mul_div_assoc,mul_one] at q
  rw [add_div,mul_div_assoc]
  linarith only [x,b,k,z₁,q]

end CollatzConjecture.Ceiling.OrdinarySurvivalArea

namespace CollatzConjecture.Ceiling.OrdinarySurvivalArea
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour LandingDelayComparison PrefixScoreComparison UnweightedSurvivalTransfer OrdinarySurvivalLimit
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

lemma helm_pay (h : 0 < B) (v : ∀ i ≥ D, f i ≤ w i + B/(i:ℝ)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, (∑ i ∈ range N, f i) ≤ (∑ i ∈ range N, w i)+C := by
  let e (i : ℕ) := max (f i-w i) 0
  have t : Summable e := by
    have q := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left B
    apply (summable_nat_add_iff D).mp
    refine Summable.of_nonneg_of_le (fun i => le_max_right ..)
      (fun i => ?_) ((summable_nat_add_iff D).mpr q)
    rw [← mul_div_assoc,mul_one]
    exact max_le (by linarith only [v (i+D) (Nat.le_add_left _ _)]) (by positivity)
  refine ⟨∑' i, e i,tsum_nonneg (fun _ => le_max_right ..),?_⟩
  intro N
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  exact (sum_le_sum (g:=e) (fun _ _ => le_max_left ..)).trans
    (t.sum_le_tsum _ (fun _ _ => le_max_right ..))

lemma helm_stride (p : 0 < b) (h : Antitone f) (z : ∀ i, 0 ≤ f i) (d N : ℕ) :
    (∑ i ∈ range N, f i) ≤ (∑ i ∈ range d, f i) +
      (b:ℝ)*∑ i ∈ range N, f (b*i+d) := by
  have g : N ≤ d+b*N := (Nat.le_mul_of_pos_left N p).trans (Nat.le_add_left ..)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono g) (fun i _ _ => z i)).trans ?_
  rw [sum_range_add]
  apply add_le_add_right
  clear g
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_add,sum_range_succ,mul_add]
    refine add_le_add ih ?_
    have v (i : ℕ) (_ : i ∈ range b) : f (d+(b*N+i)) ≤ f (b*N+d) :=
      h (by omega)
    exact (sum_le_sum v).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

end CollatzConjecture.Ceiling.OrdinarySurvivalArea

namespace CollatzConjecture.Ceiling.OrdinarySurvivalArea
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour LandingDelayComparison PrefixScoreComparison UnweightedSurvivalTransfer OrdinarySurvivalLimit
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

lemma helm_change (h : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N,
      (∑ i ∈ range N, deltaDelay delta_gate (b*i+32)) ≤
      (∑ i ∈ range N, straitDelay delta_gate (b*i+32)) + B := by
  let e (i : ℕ) := deltaDelay delta_gate (b*i+32)-straitDelay delta_gate (b*i+32)
  have f : Function.Injective (fun i : ℕ => b*i+32) :=
    fun i j u => Nat.eq_of_mul_eq_mul_left h (Nat.add_right_cancel u)
  have v : Summable (fun i => |e i|) := (strait_change delta_gate).abs.comp_injective f
  refine ⟨∑' i, |e i|,tsum_nonneg (fun _ => abs_nonneg _),?_⟩
  intro N
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  exact (sum_le_sum (g:=fun i => |e i|) (fun _ _ => le_abs_self _)).trans
    (v.sum_le_tsum _ (fun _ _ => abs_nonneg _))

/-- The area under a single ordinary survival diagonal. -/
noncomputable def helmArea (b N : ℕ) :=
  ∑ i ∈ range N, bankRaw ((2^i)^100) (64*(b*i))

theorem helm_direct (b : ℕ) (g : 8 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N, helmArea b N ≤ 160*channelGap N+B := by
  obtain ⟨D,A,t,v⟩ := helm_upper (by decide : 0 < 2)
  obtain ⟨C,c,w⟩ := helm_pay (D:=D) (f:=fun i => bankRaw ((2^i)^100) (64*(b*i)))
    (w:=fun i => 160*deltaDelay delta_gate i) t
    (fun i p => v _ _ p (by have := Nat.mul_le_mul_right i g;omega))
  obtain ⟨B,h,z⟩ := channel_compare
  refine ⟨C+160*B,by positivity,?_⟩
  intro N
  have y := w N
  rw [← mul_sum,← channelTail] at y
  rw [helmArea]
  linarith only [y,(abs_le.mp (z N)).1]

end CollatzConjecture.Ceiling.OrdinarySurvivalArea

namespace CollatzConjecture.Ceiling.OrdinarySurvivalArea
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour LandingDelayComparison PrefixScoreComparison UnweightedSurvivalTransfer OrdinarySurvivalLimit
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

theorem helm_reverse (b : ℕ) (g : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N, channelGap N ≤ 128*b*helmArea b N+B := by
  obtain ⟨D,A,t,v⟩ := helm_lower (by decide : 0 < 2)
  obtain ⟨C,c,w⟩ := helm_pay (D:=D) (f:=fun i => straitDelay delta_gate (64*b*i+32))
    (w:=fun i => 2*bankRaw ((2^i)^100) (64*(b*i))) t
    (fun i p => by rw [mul_assoc];exact v _ _ p)
  obtain ⟨B,h,z⟩ := channel_compare
  obtain ⟨E,r,q⟩ := helm_change (show 0 < 64*b by positivity)
  have f := channel_nn 32
  refine ⟨B+channelTail 32+64*b*(C+E),by positivity,?_⟩
  intro N
  have y := w N
  rw [← mul_sum,← helmArea] at y
  have u := helm_stride (show 0 < 64*b by positivity) (delta_decreasing delta_gate)
    (delta_tail_nn delta_gate) 32 N
  rw [← channelTail,← channelTail] at u
  push_cast at u
  have a := (q N).trans (add_le_add_left y E)
  linarith only [u,(abs_le.mp (z N)).2,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) b)]

end CollatzConjecture.Ceiling.OrdinarySurvivalArea

namespace CollatzConjecture.Ceiling.OrdinarySurvivalArea
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast RareOctaveFlux SelectedLandingRates SelectedBlockTime WholeOctaveBlocks PrefixLandingLaw ApartLandingSquare PositiveStopLaw FirstExitPredecessors SelectedScoreAtFour LandingDelayComparison PrefixScoreComparison UnweightedSurvivalTransfer OrdinarySurvivalLimit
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

def HelmLog (F : ℕ → ℝ) := ∃ A : ℝ, 0 ≤ A ∧ ∀ N, F N ≤ A*kk N

lemma helm_log_step {W : ℕ → ℝ} (u : 0 ≤ C)
    (v : ∃ B : ℝ, 0 ≤ B ∧ ∀ N, f N ≤ C*W N+B) (w : HelmLog W) : HelmLog f := by
  obtain ⟨B,h,b⟩ := v
  obtain ⟨A,t,g⟩ := w
  refine ⟨C*A+B,by positivity,?_⟩
  intro N
  refine (b N).trans ?_
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (g N) u)
    (le_mul_of_one_le_right h (delta_digit N))

/-- The diagonal hypothesis concerns a sum over sample sizes.
No pointwise decay rate is needed. -/
theorem helm_log (b : ℕ) (g : 8 ≤ b) :
    HelmLog (helmArea b) ↔ HelmLog channelGap :=
  ⟨helm_log_step (by positivity) (helm_reverse b (by omega)),
    helm_log_step (by norm_num) (helm_direct b g)⟩

theorem helm_score (g : 0 < b) (w : HelmLog (helmArea b)) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧
    ∀ k U M : ℕ, d ≤ k → k^100+1 ≤ 2^U → U ≤ k/2 → M ≤ k →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart (2^U) x) →
      Real.sqrt k * tideScore k U M S ≤ C*2^k*kk k := by
  obtain ⟨A,t,h⟩ := helm_log_step (by positivity) (helm_reverse b g) w
  exact channel_log t h

end CollatzConjecture.Ceiling.OrdinarySurvivalArea
