import Collatz.Community.Ledger.StoppingDateMargin
import Collatz.Community.Ledger.RareOctaveFlux
import Collatz.Community.Ledger.SelectedScoreAtFour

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
# Lower bounds at every future reciprocal level from one block

For Matthew Hart n-9443a4ec93, Anton Shakov n-a9bd8a5d1a and
Ryan Sandford n-070bb2b0c9. Builds on the positive stop measure,
Eric Hou's slow sites, the trit and density modules by jtsonis
based on work by Lech Mazur, and the community parity estimates.

Let H_n be the reciprocal weight of the unrestricted shortcut
preimage level of 4. Let D_m be the unsettled mass of the positive
stop law at date m and lambda = (1/2) log(4/3).

* wharf_late. For n-m >= a, the tilted part of level n from first
  stops strictly later than n-m has mass lambda-D_m+O(a^(-4)).
* wharf_tail. A uniform O(k^(-5)) cost for removing the trit tilt
  on the interval [3^k,N) with an admissible endpoint test.
* wharf_slack. H_n >= lambda - D_m - O(a^(-4)) for n >= m+a.
* wharf_future. For all n >= 3m simultaneously,
    m H_n >= sum_{m<=i<2m} H_i - o(1).
* wharf_equivalence, wharf_delay_iff. The one-sided bound
  lambda-H_n <= C/n, bounded signed deficits summed on [m,2m),
  and D_n <= C'/n are equivalent. All remain open.
-/

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

/-- A positive first stop cannot be a point of the shortcut cycle.
Its immediate predecessor would already be in the gate. -/
lemma wharf_empty (u : deltaDate delta_gate x = r+1) :
    ¬ Settled 0 (deltaSite delta_gate x) := by
  intro v
  have a : T^[r] x ≤ 2 * deltaSite delta_gate x := by
    rw [deltaSite,u,Function.iterate_succ_apply']
    simpa using lower_clock (T^[r] x) 1
  have b := settled_small v
  have t : DeltaStop (T^[r] x) := Or.inl (by norm_num at b;omega)
  have := delta_first delta_gate t
  omega

lemma wharf_home (r : ℕ) : jettyArrival delta_gate r 0 = 0 := by
  refine sum_eq_zero fun x _ => ?_
  unfold jettyTerm deltaSeen
  by_cases a : deltaDate delta_gate x = r+1
  · rw [flag_no (wharf_empty a),mul_zero,zero_mul]
  rw [flag_no a,zero_mul,zero_mul]

theorem wharf_zero : deltaDelay delta_gate 0 = scale := by
  suffices |scale - deltaDelay delta_gate 0| ≤ 0 by
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp this)).symm
  apply ge_of_tendsto' (jetty_series delta_gate).tendsto_atTop_zero
  intro r
  simpa only [wharf_home,sub_zero] using jetty_arrival delta_gate r 0

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

noncomputable def wharfTest (i x : ℕ) := flag (InLevel i x)
noncomputable def wharfPart (n i x : ℕ) :=
  jettyTerm delta_gate (n-(i+1)) (wharfTest i) x

lemma wharf_change (i : ℕ) :
    deltaMass delta_gate (wharfTest i) =
      deltaDelay delta_gate i - deltaDelay delta_gate (i+1) := by
  have h : wharfTest i = fun x => deltaSeen (i+1) x - deltaSeen i x := by
    funext x
    exact (settled_jump ..).symm
  rw [h,delta_linear delta_gate (f:=deltaSeen (i+1)) (q:=deltaSeen i) (delta_flag (Settled (i+1))) (delta_flag (Settled i)),
    deltaDelay,deltaDelay]
  ring

/-- Landing exactly at time n-i, then taking exactly i more steps to 4. -/
lemma wharf_row (p : i < n) :
    |(deltaDelay delta_gate i - deltaDelay delta_gate (i+1)) -
      ∑ x ∈ range (2^n*5), wharfPart n i x| ≤ jettyError delta_gate (n-(i+1)) := by
  have b : ∀ x ≥ 2^i*5, wharfTest i x = 0 := by
    intro x h
    have := Nat.two_pow_pos i
    exact flag_no fun t => by have := lake_small t;omega
  have e : 2*(2^(n-(i+1))*(2^i*5)) = (2:ℕ)^n*5 := by
    rw [← Nat.mul_assoc _ (2^i),← Nat.pow_add,← Nat.mul_assoc,← Nat.pow_succ']
    rw [show (n-(i+1)+i).succ=n by omega]
  rw [← wharf_change,← e]
  exact jetty_uniform delta_gate (delta_flag (InLevel i)) b _

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

lemma wharf_flag (p : i < n) (x : ℕ) :
    wharfPart n i x =
    (flag (deltaDate delta_gate x = n-i) * wharfTest n x) * TaoDensity.H x := by
  rw [wharfPart,jettyTerm,show n-(i+1)+1=n-i by omega]
  by_cases a : deltaDate delta_gate x = n-i
  · have b : InLevel i (deltaSite delta_gate x) ↔ InLevel n x := by
      unfold InLevel
      rw [deltaSite,← Function.iterate_add_apply,show i+deltaDate delta_gate x=n by omega]
    rw [wharfTest,wharfTest,b]
  simp only [flag_no a,zero_mul]

lemma wharf_slice (p : m ≤ n) (x : ℕ) :
    ∑ i ∈ range m, wharfPart n i x =
      if n < m + deltaDate delta_gate x ∧ deltaDate delta_gate x ≤ n then
        wharfTest n x * TaoDensity.H x else 0 := by
  by_cases a : n < m+deltaDate delta_gate x ∧ deltaDate delta_gate x ≤ n
  · rw [ite_eq_left a,sum_eq_single_of_mem (n-deltaDate delta_gate x) (mem_range.mpr (by omega))]
    · rw [wharf_flag (by omega : n-deltaDate delta_gate x < n),flag_yes (show deltaDate delta_gate x = n-(n-deltaDate delta_gate x) by omega),one_mul]
    intro i u v
    have := mem_range.mp u
    rw [wharf_flag (by omega : i < n),flag_no (by omega : deltaDate delta_gate x ≠ n-i),zero_mul,zero_mul]
  rw [ite_eq_right a]
  apply sum_eq_zero
  intro i u
  have := mem_range.mp u
  rw [wharf_flag (by omega : i < n),flag_no (by omega : deltaDate delta_gate x ≠ n-i),zero_mul,zero_mul]

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

/-- Tilted part of the level at date n coming from first stops
strictly later than date n-m. -/
noncomputable def wharfLate (n m : ℕ) :=
  ∑ x ∈ range (2^n*5), ∑ i ∈ range m, wharfPart n i x

lemma wharf_join (u : m ≤ n) :
    |(scale - deltaDelay delta_gate m) - wharfLate n m| ≤
      ∑ i ∈ range m, jettyError delta_gate (n-(i+1)) := by
  have t : (∑ i ∈ range m,
      (deltaDelay delta_gate i - deltaDelay delta_gate (i+1))) =
      scale - deltaDelay delta_gate m := by
    rw [sum_range_sub' (deltaDelay delta_gate) m,wharf_zero]
  rw [← t,wharfLate,sum_comm (f:=fun x i => wharfPart n i x),← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum
    fun i a => wharf_row ((mem_range.mp a).trans_le u))

lemma wharf_price (u : 45300*j + m ≤ n) (p : 0 < j) :
    |(scale - deltaDelay delta_gate m) - wharfLate n m| ≤
      m*jettyPrice ledgerC j := by
  refine (wharf_join (by omega : m ≤ n)).trans ?_
  have h (i : ℕ) (a : i ∈ range m) :
      jettyError delta_gate (n-(i+1)) ≤ jettyPrice ledgerC j :=
    jetty_explicit p (by have := mem_range.mp a;omega)
  exact (sum_le_sum h).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

lemma wharf_supported (u : 45300*j + m ≤ n) (p : 0 < j) (h : x < 3^(150*j)) :
    ∑ i ∈ range m, wharfPart n i x = 0 := by
  have b := delta_short delta_gate x
  have v := jetty_length p h
  rw [wharf_slice (by omega : m ≤ n),ite_eq_right (by omega)]

lemma wharf_test_nn (n x : ℕ) : 0 ≤ wharfTest n x :=
  (flag_bounds _).1

lemma wharf_high (u : 45300*j + m ≤ n) (p : 0 < j) :
    wharfLate n m ≤ ∑ x ∈ Ico (3^(150*j)) (2^n*5), wharfTest n x * TaoDensity.H x := by
  let f (x : ℕ) := ∑ i ∈ range m, wharfPart n i x
  have a : ∑ x ∈ Ico (3^(150*j)) (2^n*5), f x = wharfLate n m := by
    refine sum_subset (fun x q => mem_range.mpr (mem_Ico.mp q).2) (fun x e w => ?_)
    exact wharf_supported u p (lt_of_not_ge (fun t => w (mem_Ico.mpr ⟨t,mem_range.mp e⟩)))
  rw [← a]
  apply sum_le_sum
  intro x _
  rw [show f x = _ from wharf_slice (by omega : m ≤ n) x]
  split
  · exact le_rfl
  exact mul_nonneg (wharf_test_nn n x) (H_nonneg x)

lemma wharf_test (n : ℕ) : LakeTest (wharfTest n) := by
  intro t _
  rcases le_or_gt t n with v|v
  · refine ⟨wharfTest (n-t),delta_flag _,?_⟩
    intro x _
    have a : InLevel (n-t) (T^[t] x) ↔ InLevel n x := by
      unfold InLevel
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel v]
    rw [wharfTest,wharfTest,a]
  exact ⟨fun _ => 0,fun _ => by norm_num,fun _ h => flag_no (lake_none h v)⟩

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

lemma wharf_power {a L d : ℕ} (y : 0 < L) (u : L ≤ d*t)
    (b : 0 ≤ B) :
    B/(t:ℝ)^a ≤ (B*d^a)/(L:ℝ)^a := by
  have v : 0 < t := Nat.pos_of_mul_pos_left (y.trans_le u)
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast u) _) b

lemma wharf_elm (v : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, 0 < t → elmRate 6 C t ≤ B/(t:ℝ)^6 := by
  obtain ⟨A,u,b⟩ := headland_exp 6 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨C+15*A,by positivity,?_⟩
  intro t p
  unfold elmRate
  rw [add_div,mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (b t p) (by norm_num))

lemma wharf_cost (η : ℝ) (u : 0 < η) (v : 0 < C) (a : 2 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∀ k p : ℕ, 0 < p → k ≤ 8*D*p → 0 < k →
      3 * (η/(p:ℝ)^6) + 17 * elmRate 6 C (D*p) ≤ B/(k:ℝ)^6 := by
  obtain ⟨A,h,b⟩ := wharf_elm v
  refine ⟨3*(η*((↑(8*D:ℕ):ℝ)^6)) + 17*(A*(↑(8:ℕ):ℝ)^6),by positivity,?_⟩
  intro k p i y z
  have x := wharf_power (a:=6) (d:=8*D) z y u.le
  have e := (b (D*p) (Nat.mul_pos (by omega) i)).trans
    (wharf_power (a:=6) (d:=8) z (by rwa [← mul_assoc]) h.le)
  rw [add_div,mul_div_assoc 3,mul_div_assoc 17]
  exact add_le_add (mul_le_mul_of_nonneg_left x (by norm_num))
    (mul_le_mul_of_nonneg_left e (by norm_num))

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

theorem wharf_shell : ∃ (R : ℕ) (B : ℝ), 0 < R ∧ 0 < B ∧
    ∀ k ≥ R, ∀ L N, 3^k ≤ L → L ≤ N → N ≤ 3^(k+1) →
    ∀ f, LakeTest f → |∑ x ∈ Ico L N, pondErr f x| ≤ B/(k:ℝ)^6 := by
  obtain ⟨D,C,d,hc,a⟩ := pond_estimate
  obtain ⟨η,hη,o⟩ := h_osc
  obtain ⟨B,hB,c⟩ := wharf_cost η hη hc d
  have m : 0 < 4*D := by omega
  refine ⟨4*D,B,m,hB,?_⟩
  intro k y L N u q l f g
  let p := k/(4*D)
  have e : 1 ≤ p := (Nat.le_div_iff_mul_le m).mpr (by simpa using y)
  have h : p ≤ k := Nat.div_le_self _ _
  have j : p ≤ D*p := Nat.le_mul_of_pos_left _ (by omega)
  have z : 16^(D*p) ≤ 3^k := by
    have c : 4*(D*p) ≤ k := by rw [← Nat.mul_assoc];exact Nat.mul_div_le ..
    refine (Nat.pow_le_pow_left (by decide : 16 ≤ 3^4) (D*p)).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) c
  obtain ⟨b,hb,hf⟩ := g (D*p) (by omega)
  let v := fun x => b (T^[D*p] x)
  have r : PondRead (D*p) v := Or.inr ⟨fun _ => b,fun _ => hb,rfl⟩
  have w : (∑ x ∈ Ico L N, pondErr f x) = ∑ x ∈ Ico L N, pondErr v x := by
    refine sum_congr rfl fun x h => ?_
    rw [pondErr,pondErr,hf _ ((z.trans u).trans (mem_Ico.mp h).1)]
  rw [w]
  have h₁ : k ≤ 8*D*p := by
    have g : k < (p+1)*(4*D) := (Nat.div_lt_iff_lt_mul m).mp (Nat.lt_succ_self p)
    have r := Nat.mul_le_mul_left (4*D) e
    nlinarith only [g,r]
  refine (pond_shell o hc a e h (by omega : 0 < D*p) le_rfl z u q l
    (fun _ => hb _) r).trans (c k p e h₁ (by omega))

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

lemma wharf_series (g : 0 < C) (h : 0 < a) (u : 0 < k) (v : k ≤ m) :
    ∑ i ∈ Ico k m, C/(i:ℝ)^(a+1) ≤ 2*C/(k:ℝ)^a - 2*C/(m:ℝ)^a := by
  induction m, v using Nat.le_induction with
  | base => simp
  | succ m p ih =>
    rw [sum_Ico_succ_top p,Nat.cast_succ]
    exact (add_le_add ih (headland_drop (u.trans_le p) h g)).trans_eq (by ring)

lemma wharf_pack (u : 0 < B)
    (a : ∀ k ≥ R, ∀ L N, 3^k ≤ L → L ≤ N → N ≤ 3^(k+1) →
      ∀ f, LakeTest f → |∑ x ∈ Ico L N, pondErr f x| ≤ B/(k:ℝ)^6)
    (b : LakeTest f) (p : R ≤ k) (N : ℕ) (v : k ≤ m) :
    |pondTotal f (min N (3^m)) - pondTotal f (min N (3^k))| ≤
      ∑ i ∈ Ico k m, B/(i:ℝ)^6 := by
  induction m, v using Nat.le_induction with
  | base => simp
  | succ m l ih =>
    rw [sum_Ico_succ_top l]
    have h : |pondTotal f (min N (3^(m+1))) - pondTotal f (min N (3^m))| ≤ B/(m:ℝ)^6 := by
      have e : 3^m ≤ (3:ℕ)^(m+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rcases le_total N (3^m) with t|t
      · rw [min_eq_left t,min_eq_left (t.trans e),sub_self,abs_zero]
        positivity
      rw [min_eq_right t,pond_diff _ (le_min t e)]
      exact a m (by omega) _ _ le_rfl (le_min t e) (min_le_right ..) f b
    have q := abs_sub_le (pondTotal f (min N (3^(m+1)))) (pondTotal f (min N (3^m)))
      (pondTotal f (min N (3^k)))
    exact q.trans ((add_le_add h ih).trans_eq (add_comm ..))

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

/-- Quantitative comparison on the entire large-input tail.
Only the endpoint at the stated date is needed for sufficiently high inputs. -/
theorem wharf_tail :
    ∃ (R : ℕ) (C : ℝ), 0 < R ∧ 0 < C ∧ ∀ k ≥ R, ∀ N,
    ∀ f, LakeTest f → |∑ x ∈ Ico (3^k) N, pondErr f x| ≤ C/(k:ℝ)^5 := by
  obtain ⟨R,B,v,u,a⟩ := wharf_shell
  refine ⟨R,2*B,v,by positivity,?_⟩
  intro k p N f b
  rcases le_total N (3^k) with q|q
  · rw [Ico_eq_empty_of_le q,sum_empty,abs_zero]
    positivity
  let m := max k (Nat.log 3 N + 1)
  have e : k ≤ m := le_max_left ..
  have r : N ≤ 3^m :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 3) N).le.trans
      (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  have g := wharf_pack u a b p N e
  rw [min_eq_left r,min_eq_right q,pond_diff _ q] at g
  exact g.trans ((wharf_series u (by decide : 0 < 5) (v.trans_le p) e).trans
    (sub_le_self _ (by positivity)))

lemma wharf_reciprocal (n k : ℕ) :
    ∑ x ∈ Ico (3^k) (2^n*5), wharfTest n x / (x:ℝ) ≤ lakeLevel n := by
  unfold wharfTest
  have v : 2^n ≤ (2:ℕ)^(n+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← lake_extend_div (N:=2^(n+2)*5) (show 2*(2^n*2+1) ≤ 2^(n+2)*5 by
    have := Nat.two_pow_pos n; rw [pow_add];omega)]
  exact sum_le_sum_of_subset_of_nonneg
    (fun x u => mem_range.mpr (by have := (mem_Ico.mp u).2;omega))
    (fun _ _ _ => div_nonneg (flag_bounds _).1 (by positivity))

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

lemma wharf_jetty :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≥ 45300, jettyError delta_gate t ≤ B/(t:ℝ)^5 := by
  obtain ⟨A,u,b⟩ := headland_exp 5 (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
  let W := 270*ledgerC + 149600*A
  have v := ledger_oscillation.1
  have w : 0 < W := by unfold W;positivity
  refine ⟨W * (↑(90600:ℕ):ℝ)^5,by positivity,?_⟩
  intro t p
  let j := t/45300
  have d : 1 ≤ j := by unfold j;omega
  have y : t ≤ 90600*j := by unfold j;omega
  have e : jettyPrice ledgerC j ≤ W/(j:ℝ)^5 := by
    unfold W jettyPrice
    rw [add_div,mul_div_assoc 149600]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (b j d) (by norm_num))
  exact (jetty_explicit d (by unfold j;omega : 45300*j ≤ t)).trans
    (e.trans (wharf_power (by omega : 0 < t) y w.le))

/-- The error is controlled by how long the first stops wait.
No dependence on the number of possible remaining dates. -/
theorem wharf_late :
    ∃ C : ℝ, 0 < C ∧ ∀ n m j : ℕ, 45300 ≤ j → j + m ≤ n →
      |(scale - deltaDelay delta_gate m) - wharfLate n m| ≤ C/(j:ℝ)^4 := by
  obtain ⟨B,h,v⟩ := wharf_jetty
  refine ⟨2*B,by positivity,?_⟩
  intro n m j p q
  refine (wharf_join (by omega : m ≤ n)).trans ?_
  let f (t : ℕ) := B/(t:ℝ)^5
  let b (i : ℕ) := n-(i+1)
  have a : ∀ i ∈ range m, b i ∈ Ico j n := by
    intro i u
    rw [mem_Ico]
    unfold b
    have := mem_range.mp u
    omega
  have g : Set.InjOn b ↑(range m) := by
    intro x h y k l
    have := mem_range.mp h
    have := mem_range.mp k
    unfold b at l
    omega
  have l : ∑ i ∈ range m, f (b i) ≤ ∑ t ∈ Ico j n, f t := by
    rw [← sum_image g]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr a)
      (fun _ _ _ => by unfold f;positivity)
  refine (sum_le_sum (fun i r => v (b i) (p.trans (mem_Ico.mp (a i r)).1))).trans (l.trans ?_)
  exact (wharf_series h (by decide : 0 < 4) (by omega : 0 < j) (by omega : j ≤ n)).trans
    (sub_le_self _ (by positivity))

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

/-- The individual reciprocal deficit is bounded from above by
the stop delay with an arbitrary slack of 45300 j dates. -/
theorem wharf_bound :
    ∃ (R : ℕ) (C : ℝ), 0 < R ∧ 0 < C ∧ ∀ n m j : ℕ, R ≤ j → 45300*j + m ≤ n →
      scale - lakeLevel n ≤ deltaDelay delta_gate m + C/(j:ℝ)^4 := by
  obtain ⟨R,A,r,t,a⟩ := wharf_tail
  obtain ⟨B,h,b⟩ := wharf_late
  refine ⟨R+45300,A+B,by omega,by positivity,?_⟩
  intro n m j p q
  have v : 0 < j := by omega
  have z : ((j:ℝ)^4) ≤ (↑(150*j:ℕ):ℝ)^5 := by
    refine (pow_le_pow_right₀ (by exact_mod_cast v : (1:ℝ) ≤ j) (by decide : 4 ≤ 5)).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show j ≤ 150*j by omega)) _
  have g := (abs_le.mp (a (150*j) (by omega) (2^n*5) _ (wharf_test n))).2
  simp only [pondErr,sum_sub_distrib] at g
  have y := g.trans (div_le_div_of_nonneg_left t.le (by positivity) z)
  have w := (abs_le.mp (b n m j (by omega) (by omega))).2
  rw [add_div]
  linarith only [wharf_reciprocal n (150*j),wharf_high q v,y,w]

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

/-- The arithmetic bound at one date. The slack is free and the cost
in the bound is independent of the final date. -/
theorem wharf_slack :
    ∃ (R : ℕ) (C : ℝ), 0 < R ∧ 0 < C ∧ ∀ n m a : ℕ, R ≤ a → a + m ≤ n →
      scale - lakeLevel n ≤ deltaDelay delta_gate m + C/(a:ℝ)^4 := by
  obtain ⟨R,B,r,h,b⟩ := wharf_bound
  refine ⟨45300*R,B * (↑(90600:ℕ):ℝ)^4,by positivity,by positivity,?_⟩
  intro n m a p q
  exact (b n m (a/45300) (by omega) (by omega)).trans
    (add_le_add le_rfl (wharf_power (by omega : 0 < a) (by omega : a ≤ 90600*(a/45300)) h.le))

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

noncomputable def wharfLoss (m : ℕ) :=
  ∑' i : ℕ, |scale-lakeLevel (i+m)-deltaDelay delta_gate (i+m)|

lemma wharf_loss_zero : Tendsto wharfLoss atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun i => |scale-lakeLevel i-deltaDelay delta_gate i|)

lemma wharf_loss_nn (m : ℕ) : 0 ≤ wharfLoss m := tsum_nonneg fun _ => abs_nonneg _

noncomputable def wharfSum (m k : ℕ) :=
  ∑ i ∈ range k, lakeLevel (i+m)

lemma wharf_mean (m k : ℕ) :
    wharfSum m k + k * deltaDelay delta_gate (m+k) ≤ k*scale + wharfLoss m := by
  let e (i : ℕ) := |scale-lakeLevel (i+m)-deltaDelay delta_gate (i+m)|
  have s : Summable e := (delta_comparison delta_gate).abs.comp_injective
    (i:=fun i => i+m) (fun _ _ h => Nat.add_right_cancel h)
  have a (i : ℕ) (u : i ∈ range k) :
      lakeLevel (i+m) + deltaDelay delta_gate (m+k) ≤ scale + e i := by
    have d := delta_decreasing delta_gate (show i+m ≤ m+k by have := mem_range.mp u;omega)
    unfold e
    linarith only [d,neg_le_abs (scale-lakeLevel (i+m)-deltaDelay delta_gate (i+m))]
  have b := sum_le_sum a
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at b
  exact b.trans (add_le_add le_rfl (s.sum_le_tsum _ (fun _ _ => abs_nonneg _)))

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

/-- Any previous block supplies a lower bound at every later
individual date, paying an arbitrary slack of a steps. -/
theorem wharf_block :
    ∃ (R : ℕ) (C : ℝ), 0 < R ∧ 0 < C ∧ ∀ m k a n : ℕ, R ≤ a → m+k+a ≤ n →
      wharfSum m k ≤ k * lakeLevel n + wharfLoss m + k*(C/(a:ℝ)^4) := by
  obtain ⟨R,C,v,h,b⟩ := wharf_slack
  refine ⟨R,C,v,h,?_⟩
  intro m k a n q p
  have t := mul_le_mul_of_nonneg_left (b n (m+k) a q (by omega)) (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [t,wharf_mean m k]

lemma wharf_decay (C : ℝ) :
    Tendsto (fun m : ℕ => wharfLoss m + C/(m:ℝ)^3) atTop (𝓝 0) := by
  have a : Tendsto (fun m : ℕ => C/(m:ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  simpa only [add_zero] using wharf_loss_zero.add a

/-- In particular, m H_n is at least the sum of H_i over [m,2m)
up to o(1), simultaneously for all n at least 3m. -/
theorem wharf_future (p : 0 < ε) :
    ∃ L : ℕ, ∀ m ≥ L, ∀ n ≥ 3*m, wharfSum m m ≤ m * lakeLevel n + ε := by
  obtain ⟨R,C,v,_,b⟩ := wharf_block
  obtain ⟨L,h⟩ := eventually_atTop.1 ((wharf_decay C).eventually (gt_mem_nhds p))
  refine ⟨R+L,?_⟩
  intro m u n q
  have t : 0 < m := by omega
  have s : (m:ℝ)*(C/(m:ℝ)^4) = C/(m:ℝ)^3 := by field_simp
  have j := b m m m n (by omega) (by omega)
  rw [s,add_assoc] at j
  exact j.trans (add_le_add le_rfl (h m (by omega)).le)

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

/-- Eventual, one-sided 1/n bound. -/
def WharfRate (f : ℕ → ℝ) :=
  ∃ (L : ℕ) (B : ℝ), 0 < B ∧ ∀ n ≥ L, n * f n ≤ B

def WharfWindow :=
  ∃ (L : ℕ) (B : ℝ), 0 < B ∧ ∀ m ≥ L, m * scale - wharfSum m m ≤ B

lemma wharf_window (p : WharfRate (fun n => scale - lakeLevel n)) :
    WharfWindow := by
  obtain ⟨L,B,u,b⟩ := p
  refine ⟨L+1,B,u,?_⟩
  intro m h
  have v : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have f (i : ℕ) (_ : i ∈ range m) : scale - lakeLevel (i+m) ≤ B/m := by
    refine le_trans ?_ (div_le_div_of_nonneg_left u.le v (Nat.cast_le.mpr (show m ≤ i+m by omega)))
    exact (le_div_iff₀ (v.trans_le (Nat.cast_le.mpr (show m ≤ i+m by omega)))).mpr (by rw [mul_comm];exact b _ (by omega))
  have g := sum_le_sum f
  rw [sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,← wharfSum] at g
  exact g.trans_eq (by field_simp)

lemma wharf_delay (p : WharfWindow) : WharfRate (deltaDelay delta_gate) := by
  obtain ⟨L,B,u,b⟩ := p
  obtain ⟨D,g⟩ := eventually_atTop.1
    (wharf_loss_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨2*(L+D+1),3*(B+1),by positivity,?_⟩
  intro n v
  let m := n / 2
  have y : L+D+1 ≤ m := by unfold m;omega
  have a : (n:ℝ) ≤ 3*m := by exact_mod_cast (show n ≤ 3*m by unfold m;omega)
  have d := wharf_mean m m
  have s := g m (by omega)
  have h := b m (by omega)
  have e : (m:ℝ)*deltaDelay delta_gate n ≤ B+1 := by
    refine (mul_le_mul_of_nonneg_left (delta_decreasing delta_gate (by unfold m;omega : m+m ≤ n))
      (Nat.cast_nonneg _)).trans ?_
    linarith only [s,d,h]
  exact (mul_le_mul_of_nonneg_right a (delta_tail_nn delta_gate n)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left e (by norm_num))

end CollatzConjecture.Ceiling.FutureReciprocalLevels

namespace CollatzConjecture.Ceiling.FutureReciprocalLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicResidues HarmonicParity ParitySurvivors PositiveStopLaw StoppingDateMargin RareOctaveFlux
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

lemma wharf_level (p : WharfRate (deltaDelay delta_gate)) :
    WharfRate (fun n => scale - lakeLevel n) := by
  obtain ⟨L,B,u,b⟩ := p
  obtain ⟨R,C,r,h,w⟩ := wharf_slack
  refine ⟨2*(L+R),3*(B+C),by positivity,?_⟩
  intro n v
  let m := n / 2
  have y : L+R ≤ m := by unfold m;omega
  have z : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have f : 0 < (m:ℝ) := by linarith only [z]
  have a : (n:ℝ) ≤ 3*m := by exact_mod_cast (show n ≤ 3*m by unfold m;omega)
  have e : deltaDelay delta_gate m + C/(m:ℝ)^4 ≤ (B+C)/m := by
    rw [add_div]
    refine add_le_add ((le_div_iff₀ f).mpr ?_) (div_le_div_of_nonneg_left h.le f ?_)
    · rw [mul_comm];exact b m (by omega)
    exact le_self_pow₀ z (by decide)
  have g := (w n m m (by omega) (by unfold m;omega)).trans e
  exact ((mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) n)).trans
    (mul_le_mul_of_nonneg_right a (by positivity))).trans_eq (by field_simp)

/-- A bound for the signed deficit on [m,2m) gives the pointwise upper.
Negative deficits are permitted throughout. -/
theorem wharf_equivalence :
    WharfRate (fun n => scale - lakeLevel n) ↔ WharfWindow :=
  ⟨wharf_window,fun h => wharf_level (wharf_delay h)⟩

theorem wharf_delay_iff :
    WharfRate (fun n => scale - lakeLevel n) ↔ WharfRate (deltaDelay delta_gate) :=
  ⟨fun h => wharf_delay (wharf_window h),wharf_level⟩

end CollatzConjecture.Ceiling.FutureReciprocalLevels
