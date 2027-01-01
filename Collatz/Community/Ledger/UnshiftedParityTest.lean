import Collatz.Community.Ledger.ShiftedParityCycles
import Collatz.Community.Ledger.OddCountFixedPoints
import Collatz.Community.Ledger.DescentTree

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
# Exact unshifted parity classification via a small verified interval

Uses Sven Ullrich's DescentTree at depth 19 with one gate. The
calculation is checked with decide +kernel in this module.
See n-cc9414d448, n-fbc99a5977 and the general thread,
message 3bcf976869e44db7acd00000270f4003.

* carbasus_reciprocal. The sum of odd reciprocals on any
  sequence of distinct positive shortcut departures is below
  37. Use the two unit progressions below 2^100, then
  flannel_card. carbasus_correction gives the factor 2^18.
* alencon_unshifted. At ANY date with x*3^J <= 2^(t+1),
  the terminal is at most 2^19 exactly on the basin of 1.
  A higher terminal is already on a foreign lap.
* alencon_escape. No such date exactly on an unbounded path.
* alencon_cycles. The cycle problem is equivalent to excluding
  actual nondecrease at the specified arithmetic matches in
  4 <= j <= t <= 2*j, above the certified base.
* alencon_score. The two remaining tests are equivalent to
  the full class-two signed smallness criterion.

These conclusions are unconditional. Both universal tests
remain open. No extension of the certified range of starts.
-/

namespace CollatzConjecture.Ceiling.UnshiftedParityTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover ShiftedParityCycles OddCountFixedPoints ShortcutImageBound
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


/-- A high odd progression is bounded by the ordinary harmonic sum. -/
lemma carbasus_progression (l : ∀ z ∈ S, 6 ≤ z ∧ z ≤ N ∧ z%6 = r) :
    (∑ z ∈ S, 1/(z:ℝ)) ≤ (1+Real.log N)/6 := by
  have b : (∑ z ∈ S, 1/(z:ℝ)) ≤ ∑ j ∈ Icc 1 N, (j:ℝ)⁻¹ / 6 := by
    refine sum_le_sum_of_injOn (fun z => z/6) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro z p y q e
      have := (l z p).2.2
      have := (l y q).2.2
      dsimp at e
      omega
    · intro j g
      obtain ⟨z,p,rfl⟩ := mem_image.mp g
      obtain ⟨a,d,_⟩ := l z p
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    intro z g
    obtain ⟨a,_,_⟩ := l z g
    have q : 0 < (↑(z/6):ℝ) := by exact_mod_cast (show 0 < z/6 by omega)
    rw [← one_div,div_div]
    have w : (↑(z/6):ℝ) * 6 ≤ z := by exact_mod_cast (show z/6*6 ≤ z by omega)
    exact one_div_le_one_div_of_le (by positivity) w
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  rw [← Finset.sum_div] at b
  exact b.trans (div_le_div_of_nonneg_right h (by norm_num))

lemma carbasus_multiple (u : ∀ z ∈ S, Odd z ∧ ∃ i < t, T^[i] x = z)
    (a : z ∈ S) (b : y ∈ S) (c : z%3=0) (d : y%3=0) : z=y := by
  obtain ⟨f,i,_,rfl⟩ := u z a
  obtain ⟨g,j,_,rfl⟩ := u y b
  have v (s w : ℕ) (l : s < w) (h : Odd (T^[s] x)) (e : T^[w] x%3=0) : False := by
    rw [← Nat.sub_add_cancel l.le,Function.iterate_add_apply] at e
    have p := flannel_three_back e
    have r : Even (2^(w-s) : ℕ) := Nat.even_pow.mpr ⟨by decide,by omega⟩
    exact Nat.not_odd_iff_even.mpr (p.symm ▸ r.mul_right _) h
  rcases lt_trichotomy i j with l|l|l
  · exact (v i j l f d).elim
  · rw [l]
  exact (v j i l g c).elim

end CollatzConjecture.Ceiling.UnshiftedParityTest

namespace CollatzConjecture.Ceiling.UnshiftedParityTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover ShiftedParityCycles OddCountFixedPoints ShortcutImageBound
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


lemma carbasus_three (u : ∀ z ∈ S, Odd z ∧ ∃ i < t, T^[i] x = z)
    (a : ∀ z ∈ S, z%3=0) :
    (∑ z ∈ S, 1/(z:ℝ)) ≤ 1/3 := by
  by_cases p : S.Nonempty
  · obtain ⟨y,h⟩ := p
    have e : S = {y} := by
      ext z
      rw [mem_singleton]
      exact ⟨fun g => carbasus_multiple u g h (a _ g) (a _ h),fun f => f.symm ▸ h⟩
    rw [e,sum_singleton]
    have w : 3 ≤ y := by have := (u _ h).1.pos; have := a _ h;omega
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast w)
  rw [not_nonempty_iff_eq_empty.mp p]
  norm_num

lemma carbasus_units (u : ∀ z ∈ S, Odd z ∧ z%3≠0 ∧ z ≤ N) :
    (∑ z ∈ S, 1/(z:ℝ)) ≤ 6/5 + (1+Real.log N)/3 := by
  let A := S.filter fun z => z < 6
  let B := S.filter fun z => ¬ z < 6
  have a : (∑ z ∈ A, 1/(z:ℝ)) ≤ 6/5 := by
    have d : A ⊆ {1,5} := by
      intro z g
      obtain ⟨b,v⟩ := mem_filter.mp g
      obtain ⟨o,f,_⟩ := u z b
      rw [Nat.odd_iff] at o
      rw [mem_insert,mem_singleton]
      omega
    refine (sum_le_sum_of_subset_of_nonneg d (fun _ _ _ => by positivity)).trans ?_
    norm_num
  have h : (∑ z ∈ B, 1/(z:ℝ)) ≤ (1+Real.log N)/3 := by
    rw [← sum_filter_add_sum_filter_not B (fun z => z%6=1)]
    rw [show (1+Real.log N)/3=(1+Real.log N)/6+(1+Real.log N)/6 by ring]
    apply add_le_add
    · apply carbasus_progression (r:=1)
      intro z g
      obtain ⟨b,w⟩ := mem_filter.mp g
      obtain ⟨d,k⟩ := mem_filter.mp b
      exact ⟨by omega,(u z d).2.2,w⟩
    apply carbasus_progression (r:=5)
    intro z g
    obtain ⟨b,w⟩ := mem_filter.mp g
    obtain ⟨d,k⟩ := mem_filter.mp b
    obtain ⟨o,f,p⟩ := u z d
    rw [Nat.odd_iff] at o
    exact ⟨by omega,p,by omega⟩
  rw [← sum_filter_add_sum_filter_not S (fun z => z < 6)]
  exact add_le_add a h

end CollatzConjecture.Ceiling.UnshiftedParityTest

namespace CollatzConjecture.Ceiling.UnshiftedParityTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover ShiftedParityCycles OddCountFixedPoints ShortcutImageBound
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


lemma carbasus_cut (u : ∀ z ∈ S, Odd z ∧ ∃ i < t, T^[i] x = z) :
    (∑ z ∈ tambourCut S n, 1/(z:ℝ)) ≤ 1/3 + (6/5 + (1+Real.log ((2:ℝ)^n))/3) := by
  rw [← sum_filter_add_sum_filter_not _ (fun z => z%3=0)]
  apply add_le_add
  · exact carbasus_three (S:=(tambourCut S n).filter fun z => z%3=0)
      (fun z h => u z (mem_filter.mp (mem_filter.mp h).1).1) (fun _ h => (mem_filter.mp h).2)
  have f := carbasus_units (S:=(tambourCut S n).filter fun z => ¬z%3=0) (N:=2^n)
    (fun z h => by
      obtain ⟨b,w⟩ := mem_filter.mp h
      obtain ⟨d,k⟩ := mem_filter.mp b
      exact ⟨(u z d).1,w,k.le⟩)
  push_cast at f
  exact f

lemma carbasus_start (u : ∀ z ∈ S, Odd z ∧ ∃ i < t, T^[i] x = z) :
    tambourSum S 100 ≤ 126/5 := by
  have b (n : ℕ) : tambourSum S n ≤ ∑ z ∈ tambourCut S n, 1/(z:ℝ) := by
    unfold tambourCut tambourSum
    rw [sum_filter]
    refine sum_le_sum fun z _ => ?_
    unfold tambourWeight
    split
    next => exact max_le (by positivity) (sub_le_self _ (by positivity))
    next p =>
      have q : (2:ℝ)^n ≤ z := by exact_mod_cast le_of_not_gt p
      exact max_le le_rfl (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) q))
  have a := (b 100).trans (carbasus_cut u)
  rw [Real.log_pow] at a
  push_cast at a
  linarith only [a,Real.log_two_lt_d9]

end CollatzConjecture.Ceiling.UnshiftedParityTest

namespace CollatzConjecture.Ceiling.UnshiftedParityTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover ShiftedParityCycles OddCountFixedPoints ShortcutImageBound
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

lemma carbasus_image (n : ℕ) : ((flannelImage n).card:ℝ) ≤
    13/5 * (2*(43/44))^n := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  have a : Real.sqrt 3 ≤ 17321/10000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine (flannel_card n).trans ?_
  rw [pow_mul,mul_pow,← pow_mul (2*(43/44):ℝ),mul_comm n 3,pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]) n)
    (by positivity) (by positivity)


noncomputable def carbasusTail (n : ℕ) : ℝ :=
  (n+2:ℝ)/2^n+(572/5)*(43/44)^(n+1)

lemma carbasus_diff (n : ℕ) :
    carbasusTail n = carbasusTail (n+1) + ((n+1:ℝ)+13/5*(2*(43/44))^(n+1))/2^(n+1) := by
  unfold carbasusTail
  push_cast
  rw [mul_pow,add_div _ (13/5*_),mul_div_assoc,show (2:ℝ)^(n+1)*(43/44)^(n+1) / 2^(n+1) =
    (43/44)^(n+1) from mul_div_cancel_left₀ _ (by positivity)]
  rw [pow_succ (2:ℝ),pow_succ (43/44:ℝ) (n+1)]
  ring

lemma carbasus_high (v : DamasseFresh t x)
    (u : ∀ z ∈ S, Odd z ∧ ∃ i < t, T^[i] x = z) (n : ℕ) :
    tambourSum S (n+1) + carbasusTail (n+1) ≤ tambourSum S n + carbasusTail n := by
  have b := tambour_count v u (n+1)
  have e : ((tambourCut S (n+1)).card:ℝ) ≤ n+1+((flannelImage (n+1)).card:ℝ) := by
    exact_mod_cast b
  have a := div_le_div_of_nonneg_right
    (e.trans (add_le_add_right (carbasus_image (n+1)) _))
    (show (0:ℝ) ≤ 2^(n+1) by positivity)
  rw [carbasus_diff n]
  linarith only [a,tambour_increment S n]

end CollatzConjecture.Ceiling.UnshiftedParityTest

namespace CollatzConjecture.Ceiling.UnshiftedParityTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover ShiftedParityCycles OddCountFixedPoints ShortcutImageBound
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


set_option maxRecDepth 4096 in
lemma carbasus_numeric : carbasusTail 100 < 45/4 := by norm_num [carbasusTail]

set_option maxRecDepth 4096 in
/-- Uniform bound for the sum of odd reciprocals on distinct
shortcut departures. No numerical orbit verification is used. -/
theorem carbasus_reciprocal (v : DamasseFresh t x)
    (u : ∀ z ∈ S, Odd z ∧ ∃ i < t, T^[i] x = z) :
    (∑ z ∈ S, 1/(z:ℝ)) < 37 := by
  have b (n : ℕ) : tambourSum S (100+n)+carbasusTail (100+n) ≤
      tambourSum S 100 + carbasusTail 100 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (carbasus_high v u (100+n)).trans ih
  have a : carbasusTail 100 < 45/4 := carbasus_numeric
  have f : 0 ≤ carbasusTail (100+S.card) := by unfold carbasusTail;positivity
  have w := tambour_close S (n:=100+S.card) (by omega)
  linarith only [w,b S.card,f,a,carbasus_start u]

/-- Fully quantitative correction from unit and image bounds. -/
theorem carbasus_correction (l : 0 < x) (v : DamasseFresh t x) :
    2^t * T^[t] x < (3^shortcutOddCount t x * x)*2^18 := by
  obtain ⟨S,_,u,e⟩ := paduasoy_path
    (x:=x) (t:=t) (fun i _ => shortcutIterate_pos l i) v
  have b := damasse_product S (fun z h => (u z h).1.pos)
  have f : Real.exp ((∑ z ∈ S, 1/(z:ℝ))/3) < 2^18 := by
    rw [← Real.lt_log_iff_exp_lt (by positivity),Real.log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9,carbasus_reciprocal v u]
  have p := b.trans_lt (pow_lt_pow_left₀ f (Real.exp_pos _).le (by decide : 6 ≠ 0))
  have c := mul_lt_mul_of_pos_left p (by positivity : 0 < ((3:ℝ)^shortcutOddCount t x*x)^6)
  rw [← e,← mul_pow,pow_lt_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : 6 ≠ 0)] at c
  exact_mod_cast c

end CollatzConjecture.Ceiling.UnshiftedParityTest

namespace CollatzConjecture.Ceiling.UnshiftedParityTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover ShiftedParityCycles OddCountFixedPoints ShortcutImageBound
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


/-- Low check used by the unshifted classification. The ledger
version discharges it with a single instance of DescentTree. -/
def AlenconBase : Prop := ∀ n : ℕ, 0 < n → n ≤ 2^19 → ReachesOne n

/-- This half needs no low-range hypothesis. -/
theorem alencon_high (l : 0 < x) (q : DamassePass t x) (v : 2^19 < T^[t] x) :
    DamasseLoop (T^[t] x) ∧ ¬ReachesOne x := by
  have a : ¬DamasseFresh t x := by
    intro w
    have d := (carbasus_correction l w).trans_le (Nat.mul_le_mul_right _ q)
    rw [mul_assoc,show 2*2^18=(2:ℕ)^19 by norm_num] at d
    exact v.not_ge (Nat.lt_of_mul_lt_mul_left d).le
  unfold DamasseFresh at a
  push Not at a
  obtain ⟨j,g,i,h,e⟩ := a
  have p := damasse_move (fjord_loop h e) (h.trans g).le
  exact ⟨p,fun b => by
    have := damasse_home_small p ((shortcut_one _ t).mp b)
    omega⟩

/-- At every unshifted passing date, decide the basin by
comparing the actual terminal with the verified height. -/
theorem alencon_home (b : AlenconBase) (l : 0 < x) (q : DamassePass t x) :
    ReachesOne x ↔ T^[t] x ≤ 2^19 := by
  refine ⟨fun h => le_of_not_gt (fun e => (alencon_high l q e).2 h),?_⟩
  exact fun v => (shortcut_one x t).mpr (b (T^[t] x) (shortcutIterate_pos l t) v)

theorem alencon_foreign (b : AlenconBase) (l : 0 < x) (q : DamassePass t x) :
    ¬ReachesOne x ↔ 2^19 < T^[t] x := by
  rw [alencon_home b l q,not_le]

theorem alencon_bounded (b : AlenconBase) (l : 0 < x) :
    Bounded x ↔ ∃ t, DamassePass t x := by
  refine ⟨damasse_bound_pass l,?_⟩
  rintro ⟨t,q⟩
  by_cases a : ReachesOne x
  · obtain ⟨H,j⟩ := reaches_fits a
    exact ⟨max H 4,((spandex_full (H:=max H 4) (by omega)).mpr (j.mono (by omega))).1⟩
  obtain ⟨k,p⟩ := (alencon_high l q ((alencon_foreign b l q).mp a)).1
  exact (fjord_bound (fjord_step ..)).mpr (fjord_recur p)

end CollatzConjecture.Ceiling.UnshiftedParityTest

namespace CollatzConjecture.Ceiling.UnshiftedParityTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover ShiftedParityCycles OddCountFixedPoints ShortcutImageBound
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


def AlenconMatch (t j : ℕ) :=
  4 ≤ j ∧ j ≤ t ∧ t ≤ 2*j ∧ BalzarineHit t j ∧
  2^19 < balzarineB t j ∧ balzarineB t j ≤ T^[t] (balzarineB t j)

theorem alencon_witness (b : AlenconBase) (v : ¬NoNontrivialCycle) :
    ∃ t j, AlenconMatch t j := by
  obtain ⟨t,j,a,l,c,h,d,g,p⟩ := balzarine_locus v
  refine ⟨t,j,a,l,c,h,?_,g⟩
  by_contra! e
  have := damasse_home_small p (b _ (by omega) e)
  omega

lemma alencon_match (h : AlenconMatch t j) :
    DamasseLoop (T^[t] (balzarineB t j)) ∧ ¬ReachesOne (balzarineB t j) := by
  obtain ⟨_,_,_,a,p,g⟩ := h
  exact alencon_high (by omega) (balzarine_pass a) (p.trans_le g)

/-- Excluding nondecrease just at these explicit count matches
suffices for the open cycle step. -/
theorem alencon_exact (b : AlenconBase) :
    NoNontrivialCycle ↔ ∀ t j, ¬AlenconMatch t j := by
  constructor
  · intro l t j a
    obtain ⟨g,f⟩ := alencon_match a
    have := a.2.2.2.2.1
    exact f (maline_good l (by omega) g)
  intro h
  by_contra v
  obtain ⟨t,j,p⟩ := alencon_witness b v
  exact h t j p

theorem alencon_sign (b : AlenconBase) :
    SpandexSmall true ↔ DamasseStop ∧ ∀ t j, ¬AlenconMatch t j := by
  rw [maline_sign,tambour_divergence,← maline_exact,← alencon_exact b,plisse_divergence]

theorem alencon_gap (g : AlenconMatch t j) (a : 9232 ≤ H)
    (u : 600*(balzarineB t j)^4 ≤ H) :
    1/(9*(balzarineB t j:ℝ)^2) ≤ spandexRaw true H := by
  have := g.2.2.2.2.1
  exact spandex_witness a (by omega) u (fun h => (alencon_match g).2 (h.2 rfl))

end CollatzConjecture.Ceiling.UnshiftedParityTest

namespace CollatzConjecture.Ceiling.UnshiftedParityTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover ShiftedParityCycles OddCountFixedPoints ShortcutImageBound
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


lemma alencon_of_descent
    (d : ∀ x : ℕ, 2 ≤ x → x < 2^19 → ∃ j, shortcutStep^[j] x < x) :
    AlenconBase := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v
    by_cases q : n = 1
    · exact ⟨0,q⟩
    have e : ∃ j : ℕ, T^[j] n < n := by
      by_cases a : n < 2^19
      · exact d n (by omega) a
      rw [show n=2^19 by omega]
      exact ⟨1,by decide⟩
    obtain ⟨j,h⟩ := e
    exact (shortcut_one n j).mpr (ih _ h (shortcutIterate_pos u j) (h.le.trans v))

/-- The same large-terminal implication holds even if the
verified low interval is later extended. -/
theorem alencon_above (b : AlenconBase) (l : 0 < x) (q : DamassePass t x)
    (w : 2^19 ≤ K) (z : ∀ n : ℕ, 0 < n → n ≤ K → ReachesOne n) :
    ReachesOne x ↔ T^[t] x ≤ K :=
  ⟨fun h => ((alencon_home b l q).mp h).trans w,
    fun v => (shortcut_one x t).mpr (z _ (shortcutIterate_pos l t) v)⟩

end CollatzConjecture.Ceiling.UnshiftedParityTest

namespace CollatzConjecture.Ceiling.UnshiftedParityTest
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open ClassTwoSignCriterion CommonRayCoefficient TerminalParityCertificates FirstPassageParity RayAccounting TritBandScreen FirstPassageStrip ShiftedParityCover ShiftedParityCycles OddCountFixedPoints ShortcutImageBound
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/- The low input, discharged inside this module. Uses Sven
Ullrich's proof-producing tree at depth 19 with a single gate. -/
set_option maxHeartbeats 0 in
theorem alencon_tree : DescentTree.tree 400 18 0 1 19 1 0 0 1 = true := by
  decide +kernel

theorem alencon_base : AlenconBase := by
  apply alencon_of_descent
  intro x h v
  exact DescentTree.descent_of_tree (K:=0) (by decide)
    alencon_tree h v (Nat.zero_le _) (Nat.mod_lt _ (by decide))

theorem alencon_unshifted (l : 0 < x) (q : DamassePass t x) :
    (ReachesOne x ↔ T^[t] x ≤ 2^19) ∧
    (2^19 < T^[t] x → DamasseLoop (T^[t] x) ∧ ¬ReachesOne x) :=
  ⟨alencon_home alencon_base l q,alencon_high l q⟩

theorem alencon_escape (l : 0 < x) :
    ¬Bounded x ↔ ∀ t, ¬DamassePass t x := by
  rw [alencon_bounded alencon_base l,not_exists]

theorem alencon_cycles :
    NoNontrivialCycle ↔ ∀ t j, ¬AlenconMatch t j :=
  alencon_exact alencon_base

theorem alencon_score :
    SpandexSmall true ↔ DamasseStop ∧ ∀ t j, ¬AlenconMatch t j :=
  alencon_sign alencon_base

end CollatzConjecture.Ceiling.UnshiftedParityTest
