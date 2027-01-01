import Collatz.Community.Ledger.SignedLaunchCutoff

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
# Selecting late launches using one complete period of parity bits

Build a list without reading any marks. Its membership test compares
the start with every iterate through the binary logarithm. This is
a selection of starts, before grouping by any endpoint.

* satinette_card and satinette_count bound the list size.
* satinette_cut bounds the omitted inverse squares for closed marks.
* satinette_sandwich applies the estimate to the signed prices.
* satinette_collatz and satinette_escape use a cofinal upper bound.

Only the late odd-count sum is restricted. No upper bound establishing
the required sign at arbitrarily large heights is claimed.
-/

namespace CollatzConjecture.Ceiling.ParityLaunchList
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool}

/-- Apply the test before looking up any failure marks. Only the first
binary logarithm of each start is used. -/
def SatinetteTest (k x : ℕ) :=
  ∀ i ≤ Nat.log 2 x, 10000^k*x ≤ 10001^k*T^[i] x

noncomputable def satinetteList (k : ℕ) :=
  (range (2^(20*k))).filter fun x => 0 < x ∧ SatinetteTest k x

lemma satinette_test (k i x : ℕ) :
    10000^k*x ≤ 10001^k*T^[i] x ↔ (x:ℝ) ≤ linonG^k*T^[i] x := by
  unfold linonG
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (x:ℝ)]
  norm_cast

lemma satinette_pass (z : x ∈ satinetteList k) :
    1 ≤ 2*linonG^k*linonMoment (Nat.log 2 x) x := by
  obtain ⟨_,p,t⟩ := mem_filter.mp z
  exact linon_pay (Nat.pow_log_le_self _ p.ne') (one_le_pow₀ linon_large.le)
    ((satinette_test k _ x).mp (t _ le_rfl))

lemma satinette_cell (k i : ℕ) :
    (((satinetteList k).filter (fun x => Nat.log 2 x = i)).card:ℝ) ≤
      4*linonG^k*(2*linonRho)^i := by
  let S := (satinetteList k).filter (fun x => Nat.log 2 x = i)
  have f : S ⊆ range (2^i*2) := by
    intro x h
    rw [mem_range,← pow_succ,← (mem_filter.mp h).2]
    exact Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have g := linon_pos
  calc
    _ = ∑ _ ∈ S, (1:ℝ) := by simp [S]
    _ ≤ ∑ x ∈ S, 2*linonG^k*linonMoment i x := by
      refine sum_le_sum ?_
      intro x h
      rw [← (mem_filter.mp h).2]
      exact satinette_pass (mem_filter.mp h).1
    _ ≤ ∑ x ∈ range (2^i*2), 2*linonG^k*linonMoment i x := by
      exact sum_le_sum_of_subset_of_nonneg f
        (fun x _ _ => mul_nonneg (by positivity) (linon_moment_nn i x))
    _ = _ := by
      rw [← mul_sum,linon_dyadic,mul_pow]
      push_cast
      ring

end CollatzConjecture.Ceiling.ParityLaunchList

namespace CollatzConjecture.Ceiling.ParityLaunchList
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool}

lemma satinette_geometric (m : ℕ) :
    ∑ i ∈ range m, (2*linonRho)^i ≤ 2*(2*linonRho)^m := by
  have g := linon_positive
  have q : 3 ≤ 4*linonRho := by
    nlinarith only [linon_sq,g,Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 3)]
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right q
      (show 0 ≤ (2*linonRho)^m by positivity)]

lemma satinette_rate (k : ℕ) :
    linonG^k*(2*linonRho)^(20*k) ≤ (2:ℝ)^(19*k)/linonG^k := by
  have b := linon_pos
  have c := linon_positive
  rw [le_div_iff₀ (by positivity)]
  have g : (2*linonRho^20*linonG^2)^k ≤ 1 :=
    pow_le_one₀ (by positivity) linon_rate.le
  calc
    _ = (2:ℝ)^(19*k)*(2*linonRho^20*linonG^2)^k := by
      rw [mul_pow,mul_pow,mul_pow,← pow_mul,←pow_mul,
        show 20*k=19*k+k by omega,pow_add]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) g

/-- Count every possible launch before a ceiling or mark is specified. -/
theorem satinette_card (k : ℕ) :
    ((satinetteList k).card:ℝ) ≤ 8*(2:ℝ)^(19*k)/linonG^k := by
  have u : Set.MapsTo (Nat.log 2) (satinetteList k) (range (20*k)) := by
    intro x z
    obtain ⟨p,h,_⟩ := mem_filter.mp z
    exact mem_range.mpr (Nat.log_lt_of_lt_pow h.ne' (mem_range.mp p))
  rw [card_eq_sum_card_fiberwise u,Nat.cast_sum]
  have g := linon_pos
  calc
    _ ≤ ∑ i ∈ range (20*k), 4*linonG^k*(2*linonRho)^i :=
      sum_le_sum (fun i _ => satinette_cell k i)
    _ ≤ 4*linonG^k*(2*(2*linonRho)^(20*k)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (satinette_geometric _) (by positivity)
    _ ≤ _ := by
      rw [mul_div_assoc]
      linarith only [satinette_rate k]

end CollatzConjecture.Ceiling.ParityLaunchList

namespace CollatzConjecture.Ceiling.ParityLaunchList
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool}
lemma satinette_drop (p : LinonClosed H P) (h : 2 ≤ H) (a : H ≤ 2^(21*k+21))
    (l : 2*x ≤ H) (d₁ : i ≤ 20*k) (e : 2^i ≤ x) (q : x ∈ linonBox P L)
    (u : ChinoLate H (linonCut H) x)
    (v : linonG^k * T^[i] x < (x:ℝ)) :
    ∃ t ∈ range (41*k+22), BuckskinTo (fun _ => linonG^k) t (linonBox P L) x := by
  obtain ⟨r,b,_,w⟩ := mem_filter.mp q
  have E := mem_range.mp r
  have g : 1 ≤ linonG^k := one_le_pow₀ linon_large.le
  have f : T^[i] x ≤ x := by
    exact_mod_cast ((le_mul_of_one_le_left (Nat.cast_nonneg _) g).trans v.le)
  have d := linon_low h l e u f
  obtain ⟨t,z,G,V⟩ := linon_drop (by linarith : 0 < linonG^k) v
  have I := G.start
  have y := linon_preserve p b w (m:=t) (fun i j => d i (j.trans z))
  obtain ⟨s,o,A,m,U,c,B⟩ := linon_odd p G (shortcutIterate_pos b _) (d t z) y
    (by omega : T^[t] x ≤ 2^(21*k+21))
  refine ⟨s,mem_range.mpr (by omega),T^[s] x,mem_filter.mpr
    ⟨mem_range.mpr (by omega),m,c,B⟩,A,?_⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr U) (by linarith)).trans V.le

def SatinetteHigh (k x : ℕ) :=
  2^(20*k) ≤ x ∧ (x:ℝ) ≤ linonG^k*T^[20*k] x

lemma satinette_cover (p : LinonClosed H P) (h : 2 ≤ H) (a : H ≤ 2^(21*k+21))
    (l : L ≤ H/2+1) (v : x ∈ linonLate P H L)
    (b : x ∉ satinetteList k) (c : ¬ SatinetteHigh k x) :
    ∃ t ∈ range (41*k+22), BuckskinTo (fun _ => linonG^k) t (linonBox P L) x := by
  obtain ⟨q,u⟩ := mem_filter.mp v
  obtain ⟨w,z,_⟩ := mem_filter.mp q
  have t := mem_range.mp w
  have r : 2*x ≤ H := by omega
  by_cases e : 2^(20*k) ≤ x
  · exact linon_cover p h a r e q u (lt_of_not_ge (fun j => c ⟨e,j⟩))
  have g : ¬ SatinetteTest k x := fun j =>
    b (mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge e),z,j⟩)
  unfold SatinetteTest at g
  push Not at g
  obtain ⟨i,u₀,o⟩ := g
  have d := Nat.log_lt_of_lt_pow z.ne' (lt_of_not_ge e)
  have f : 2^i ≤ x :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) u₀).trans (Nat.pow_log_le_self _ z.ne')
  exact satinette_drop p h a r (by omega) f q u
    (lt_of_not_ge (fun b => o.not_ge ((satinette_test k i x).mpr b)))

end CollatzConjecture.Ceiling.ParityLaunchList

namespace CollatzConjecture.Ceiling.ParityLaunchList
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool}
noncomputable def satinetteIn (P : ℕ → Prop) (H L k : ℕ) :=
  H * baftMass ((linonLate P H L).filter (fun x => x ∈ satinetteList k))

noncomputable def satinetteOut (P : ℕ → Prop) (H L k : ℕ) :=
  H * baftMass ((linonLate P H L).filter (fun x => ¬x ∈ satinetteList k))

lemma satinette_split (P : ℕ → Prop) (H L k : ℕ) :
    H*baftMass (linonLate P H L) = satinetteIn P H L k + satinetteOut P H L k := by
  unfold satinetteIn satinetteOut baftMass
  rw [← mul_add,sum_filter_add_sum_filter_not]

theorem satinette_remainder (p : LinonClosed H P) (h : 12 ≤ H)
    (a : H ≤ 2^(21*k+21)) (l : L ≤ H/2+1) :
    satinetteOut P H L k ≤
      16777216/linonG^k + (12*((41:ℝ)*k+22)^2/linonG^k)*
        (satinetteIn P H L k + satinetteOut P H L k + 64*(21*k+22)) := by
  let S := (linonLate P H L).filter (fun x => ¬x ∈ satinetteList k)
  let R := SatinetteHigh k
  have f := linon_high_wide (S:=S.filter R) a
    (fun _ z => (mem_filter.mp z).2.1) (fun _ z => (mem_filter.mp z).2.2)
  have c : ∀ x ∈ S.filter (fun x => ¬ R x), ∃ t ∈ range (41*k+22),
      BuckskinTo (fun _ => linonG^k) t (linonBox P L) x := by
    intro x z
    obtain ⟨o,w⟩ := mem_filter.mp z
    exact satinette_cover p (by omega) a l (mem_filter.mp o).1 (mem_filter.mp o).2 w
  change H*baftMass S ≤ _
  rw [show baftMass S = baftMass (S.filter R) + baftMass (S.filter fun x => ¬ R x)
        from (sum_filter_add_sum_filter_not S R _).symm,mul_add]
  refine add_le_add f ((mul_le_mul_of_nonneg_left (linon_dates c) (Nat.cast_nonneg H)).trans ?_)
  rw [mul_left_comm,← satinette_split]
  have g := linon_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have u := linon_total (P:=P) h l
  have e : (linonCut H:ℝ) ≤ 21*k+21 := by exact_mod_cast linon_clock_bound h a
  exact u.trans (by linarith)

end CollatzConjecture.Ceiling.ParityLaunchList

namespace CollatzConjecture.Ceiling.ParityLaunchList
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool}

lemma satinette_height (H : ℕ) : H ≤ 2^(21*linonIndex H+21) := by
  unfold linonIndex
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) H).le.trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

lemma satinette_card_power (e : 1 ≤ k)
    (g : 2*linonQ k*linonR^k ≤ 1) :
    linonR^k * (satinetteList k).card ≤ (2:ℝ)^(19*k) := by
  have a := linon_pos
  have b : 0 < linonR := by norm_num [linonR]
  have C : (1:ℝ) ≤ k := by exact_mod_cast e
  have l : 8/linonG^k ≤ 2*linonQ k := by
    unfold linonQ
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [one_le_pow₀ C (n:=3)])
      (by positivity)
  have f : 8/linonG^k*linonR^k ≤ 1 :=
    (mul_le_mul_of_nonneg_right l (by positivity)).trans g
  calc
    _ ≤ linonR^k * (8*(2:ℝ)^(19*k)/linonG^k) :=
      mul_le_mul_of_nonneg_left (satinette_card k) (by positivity)
    _ = 8/linonG^k*linonR^k*2^(19*k) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) f

theorem satinette_cut :
    ∀ᶠ H : ℕ in atTop,
      (H:ℝ)^((1000000:ℝ)⁻¹)*(satinetteList (linonIndex H)).card ≤
        (2:ℝ)^(19*linonIndex H) ∧
      ∀ (P : ℕ → Prop) (L : ℕ), LinonClosed H P → L ≤ H/2+1 →
      (H:ℝ)^((1000000:ℝ)⁻¹)*satinetteOut P H L (linonIndex H) ≤
        1+satinetteIn P H L (linonIndex H) := by
  filter_upwards [eventually_ge_atTop 12,linon_index.eventually (eventually_ge_atTop 1),
    linon_index.eventually linon_q_power] with H h e g
  have b := satinette_height H
  refine ⟨(mul_le_mul_of_nonneg_right (linon_power b e)
    (Nat.cast_nonneg _)).trans (satinette_card_power e g),?_⟩
  intro P L p l
  have u := linon_pos
  have q : 0 ≤ 2*linonQ (linonIndex H) := by unfold linonQ; positivity
  have r : 1 ≤ linonR^(linonIndex H) := one_le_pow₀ (by norm_num [linonR])
  have d := (le_mul_of_one_le_right q r).trans g
  have z : 0 ≤ satinetteIn P H L (linonIndex H) := by unfold satinetteIn baftMass; positivity
  have y : 0 ≤ satinetteOut P H L (linonIndex H) := by unfold satinetteOut baftMass; positivity
  have t := linon_control e z y d (satinette_remainder p h b l)
  refine (mul_le_mul (linon_power b e) t y (by linarith)).trans ?_
  rw [← mul_assoc,mul_comm (linonR^_)]
  exact mul_le_of_le_one_left (by positivity) g

end CollatzConjecture.Ceiling.ParityLaunchList

namespace CollatzConjecture.Ceiling.ParityLaunchList
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool}

noncomputable def satinetteKeep (full : Bool) (H : ℕ) :=
  locknitPrice H ((locknitLate full H).filter (fun x => x ∈ satinetteList (linonIndex H)))

noncomputable def satinetteOmit (full : Bool) (H : ℕ) :=
  locknitPrice H ((locknitLate full H).filter (fun x => x ∉ satinetteList (linonIndex H)))

noncomputable def satinetteReading (full : Bool) (H : ℕ) :=
  locknitBoundary full H + locknitEarly full H + satinetteKeep full H

theorem satinette_balance (full : Bool) (h : 9232 ≤ H) :
    H * spandexRaw full H = satinetteReading full H + satinetteOmit full H := by
  have b := locknit_balance (full:=full) h (le_refl (spandexL H))
  rw [← sum_filter_add_sum_filter_not _ (ChinoLate H (linonCut H)),
    ← sum_filter_add_sum_filter_not _ (fun x => x ∈ satinetteList (linonIndex H))] at b
  unfold spandexRaw satinetteReading locknitBoundary locknitEarly satinetteKeep satinetteOmit
    locknitPrice locknitOdd locknitLate linonLate
  rw [sub_eq_iff_eq_add.mp b]
  ring

/-- Only the late sum is restricted. Keep the full early price and boundary. -/
theorem satinette_sandwich :
    ∀ᶠ H : ℕ in atTop, ∀ full : Bool,
      satinetteReading full H ≤ H * spandexRaw full H ∧
      (H:ℝ)^((1000000:ℝ)⁻¹)*(H * spandexRaw full H - satinetteReading full H) ≤
          16/9+8*satinetteKeep full H := by
  filter_upwards [eventually_ge_atTop 9232,satinette_cut] with H h p
  intro full
  have v := locknit_price h (locknit_piece full H (Q:=fun x => x ∉ satinetteList (linonIndex H)))
  have a := locknit_price h (locknit_piece full H (Q:=fun x => x ∈ satinetteList (linonIndex H)))
  have u := p.2 _ (2*spandexL H) (locknit_closed full H) (by unfold spandexL; omega)
  rw [satinette_balance full h,add_sub_cancel_left]
  refine ⟨le_add_of_nonneg_right (le_trans ?_ v.1),locknit_scale (by positivity) a.1 v.2 u⟩
  unfold baftMass
  positivity

end CollatzConjecture.Ceiling.ParityLaunchList

namespace CollatzConjecture.Ceiling.ParityLaunchList
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork Frontier FirstExitPredecessors NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices LateLaunchCutoff SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance EntrancePeakBounds ClassTwoSignCriterion SignedLaunchCutoff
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

variable {full : Bool}

theorem satinette_count :
    ∀ᶠ H : ℕ in atTop, (satinetteList (linonIndex H)).card^21 ≤ H^19 := by
  filter_upwards [eventually_ge_atTop 1,satinette_cut] with H h p
  have a : (1:ℝ) ≤ H := by exact_mod_cast h
  have b : 1 ≤ (H:ℝ)^((1000000:ℝ)⁻¹) := Real.one_le_rpow a (by positivity)
  have f : (satinetteList (linonIndex H)).card ≤ 2^(19*linonIndex H) := by
    exact_mod_cast ((le_mul_of_one_le_left (Nat.cast_nonneg _) b).trans p.1)
  apply (Nat.pow_le_pow_left f 21).trans
  rw [← pow_mul,show 19*linonIndex H*21=linonIndex H*21*19 by ring,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.div_mul_le_self (Nat.log 2 H) 21)).trans (Nat.pow_log_le_self _ (by omega))) 19

def SatinetteCofinal (full : Bool) :=
  ∀ M : ℕ, ∃ H ≥ M, (H:ℝ)^((1000000:ℝ)⁻¹)*satinetteReading full H +
    (16/9+8*satinetteKeep full H) ≤ 0

theorem satinette_sign (p : SatinetteCofinal full) :
    ∀ M : ℕ, ∃ H ≥ M, spandexRaw full H ≤ 0 := by
  intro M
  obtain ⟨B,h⟩ := eventually_atTop.1 satinette_sandwich
  obtain ⟨H,d,q⟩ := p (max M (B+1))
  have v := (h H (by omega) full).2
  have a : (H:ℝ)^((1000000:ℝ)⁻¹)*(H * spandexRaw full H) ≤ 0 := by
    linarith only [q,v]
  have z : 0 < H := by omega
  exact ⟨H,by omega,nonpos_of_mul_nonpos_right
    (nonpos_of_mul_nonpos_right a (by positivity)) (by positivity)⟩

theorem satinette_collatz (p : SatinetteCofinal true) :
    ∀ x : ℕ, 0 < x → ∃ t, collatzStep^[t] x = 1 :=
  spandex_collatz (satinette_sign p)

theorem satinette_escape (p : SatinetteCofinal false) : NoDivergentOrbit :=
  spandex_escape (satinette_sign p)

end CollatzConjecture.Ceiling.ParityLaunchList
