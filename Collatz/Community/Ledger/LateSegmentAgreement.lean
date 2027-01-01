import Collatz.Community.Ledger.KeptComponentLaw
import Collatz.Community.Ledger.ClassTwoSignCriterion
import Collatz.Community.Ledger.PassageCount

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
# Reset once. Two integer decisions and the full signed limit at 4

See n-88f0bceaba for the foreign entrance term, n-ddb13c4b8c
for the separate phase method, and the general discussion
041d84a7bf7f44789a43e791537e6452. No numerical bounds on
reciprocals or unverified initial interval are needed here.

Let V = 12 * floor(log_2 N). Put z = T^t x in shortcut time.
High means 2^h * T^h z < 2 * 3^(odd count in h steps) * z.
No early stopping. This retains more than half of the unit
product on the new segment.

* cambrelle_read. Up to any prescribed exceptional fraction on
  1,...,N, High identifies the unbounded starts for ALL t >= V and
  ALL sufficiently long h, on one common good set.
* cambrelle_infinite. Among ordered pairs test for an ordinary
  meeting through a date >= V, and use High on just the first
  arm. The fraction tends to the infinite common-path mass. The
  three clocks can depend on both starts. The length h need
  only tend to infinity uniformly.
* cambrelle_magnet and cambrelle_sign. Add the independently
  computed foreign entrance squares with coefficient two. After
  scaling, the resulting limit is the exact parent obstruction.
  Vanishing is equivalent to SpandexSmall true, still open.

This is the undiscounted counterpart to KeptComponentLaw.
-/

namespace CollatzConjecture.Ceiling.LateSegmentAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting LifetimeProductLaw KeptComponentLaw RestoredEntranceSquares
open PassageCount (fee_numerator)
open TritBandScreen (kept_pos)
open CommonOrbitPower (obstruction obstruction_zero_iff OtherFork)
open Fork FirstExitPredecessors ClassTwoSignCriterion
open Frontier (DensityList density_list)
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


/-- Discount only the h shortcut departures after the first t. -/
noncomputable def cambrelleWeight (x t h : ℕ) := pathWeight (T^[t] x) h

lemma cambrelle_on (a : ¬Bounded x) (e : 0 < ε) :
    ∃ B, ∀ t ≥ B, ∀ h, |cambrelleWeight x t h - 1| < ε := by
  have p := kept_pos a
  obtain ⟨B,m⟩ := eventually_atTop.mp ((path_limit x).eventually
    (gt_mem_nhds (show kept x < kept x + ε*kept x by exact lt_add_of_pos_right _ (mul_pos e p))))
  refine ⟨B,fun t l h => ?_⟩
  have r := m t l
  have v := retained_product x (t+h)
  rw [path_later] at v
  have b := mul_le_mul_of_nonneg_left (retained_product x t) e.le
  rw [cambrelleWeight,abs_of_nonpos (sub_nonpos.mpr (path_range _ _).2)]
  apply lt_of_mul_lt_mul_left _ (path_range x t).1.le
  nlinarith only [r,v,b]

lemma cambrelle_off (l : 0 < x) (a : Bounded x) (e : 0 < ε) :
    ∃ B, ∀ t h, B ≤ h → |cambrelleWeight x t h| < ε := by
  obtain ⟨K,b⟩ := a
  have v : ∀ᶠ h in atTop, ∀ z ∈ range (K+1),
      0 < z → Bounded z → |pathWeight z h| < ε := by
    refine (eventually_all_finset _).mpr fun z _ => ?_
    filter_upwards [Metric.tendsto_nhds.mp (path_limit z) _ e] with h u p a
    rwa [Real.dist_eq,bounded_discount a p,sub_zero] at u
  obtain ⟨B,g⟩ := eventually_atTop.mp v
  refine ⟨B,fun t h f => ?_⟩
  obtain ⟨i,q⟩ := T_iter_collatz x t
  exact g h f _ (mem_range.mpr (Nat.lt_succ_of_le (q ▸ b i)))
    (shortcutIterate_pos l t) ((ancestor_bounded ⟨i,q⟩).mp ⟨K,b⟩)

end CollatzConjecture.Ceiling.LateSegmentAgreement

namespace CollatzConjecture.Ceiling.LateSegmentAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting LifetimeProductLaw KeptComponentLaw RestoredEntranceSquares
open PassageCount (fee_numerator)
open TritBandScreen (kept_pos)
open CommonOrbitPower (obstruction obstruction_zero_iff OtherFork)
open Fork FirstExitPredecessors ClassTwoSignCriterion
open Frontier (DensityList density_list)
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


/-- Only two shortcut endpoints and the intervening odd count. -/
def CambrelleHigh (x t h : ℕ) :=
  2^h * T^[h] (T^[t] x) < 2 * 3^(shortcutOddCount h (T^[t] x)) * T^[t] x

lemma cambrelle_half (l : 0 < x) (t h : ℕ) :
    CambrelleHigh x t h ↔ 1/2 < cambrelleWeight x t h := by
  let z := T^[t] x
  have v : 0 < z := shortcutIterate_pos l _
  have g : 0 < T^[h] z := shortcutIterate_pos v _
  have q : 0 < 2^h * (T^[h] z:ℝ) := by positivity
  change _ ↔ (1:ℝ)/2 < pathWeight z h
  rw [← mul_lt_mul_iff_left₀ q,fee_numerator,odds_count]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
  simp only [one_mul]
  have r : CambrelleHigh x t h ↔
      (2:ℝ)^h * (T^[h] z:ℝ) < 2 * 3^(shortcutOddCount h z) * (z:ℝ) := by
    unfold CambrelleHigh
    exact_mod_cast Iff.rfl
  rw [r]
  constructor <;> intro a <;> linarith

lemma cambrelle_signal (K : ℕ) :
    ∃ B, ∀ z ∈ Icc 1 K, ∀ t ≥ B, ∀ h ≥ B, (CambrelleHigh z t h ↔ ¬Bounded z) := by
  have p : ∀ᶠ B in atTop, ∀ z ∈ Icc 1 K, ∀ t ≥ B, ∀ h ≥ B,
      (CambrelleHigh z t h ↔ ¬Bounded z) := by
    refine (eventually_all_finset _).mpr fun z u => ?_
    have l : 0 < z := (mem_Icc.mp u).1
    by_cases q : Bounded z
    · obtain ⟨B,g⟩ := cambrelle_off l q (show (0:ℝ)<1/2 by norm_num)
      filter_upwards [eventually_ge_atTop B] with b r t _ h a
      rw [cambrelle_half l]
      exact iff_of_false (not_lt.mpr ((le_abs_self _).trans (g t h (r.trans a)).le))
        (not_not.mpr q)
    obtain ⟨B,g⟩ := cambrelle_on q (show (0:ℝ)<1/2 by norm_num)
    filter_upwards [eventually_ge_atTop B] with b r t a h _
    rw [cambrelle_half l]
    exact iff_of_true (by linarith only [(abs_lt.mp (g t (r.trans a) h)).1]) q
  exact p.exists

end CollatzConjecture.Ceiling.LateSegmentAgreement

namespace CollatzConjecture.Ceiling.LateSegmentAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting LifetimeProductLaw KeptComponentLaw RestoredEntranceSquares
open PassageCount (fee_numerator)
open TritBandScreen (kept_pos)
open CommonOrbitPower (obstruction obstruction_zero_iff OtherFork)
open Fork FirstExitPredecessors ClassTwoSignCriterion
open Frontier (DensityList density_list)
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


lemma cambrelle_restart (x r t h : ℕ) :
    CambrelleHigh x (r+t) h ↔ CambrelleHigh (T^[t] x) r h := by
  simp only [CambrelleHigh,Function.iterate_add_apply]

lemma cambrelle_timely {h : ℕ} (v : ∀ z ∈ Icc 1 K, ∀ t ≥ b, ∀ h ≥ b,
    (CambrelleHigh z t h ↔ ¬Bounded z))
    (l : 0 < x) (q : Timely K m x) (a : m+b ≤ t) (u : b ≤ h) :
    CambrelleHigh x t h ↔ ¬Bounded x := by
  obtain ⟨i,s,w⟩ := short_when_timely q le_rfl
  have p := v _ (mem_Icc.mpr
    ⟨show 0 < T^[i] x from shortcutIterate_pos l i,w⟩) (t-i) (by omega) h u
  rw [← cambrelle_restart,Nat.sub_add_cancel (by omega : i ≤ t)] at p
  exact p.trans (not_congr (ancestor_bounded (T_iter_collatz x i)).symm)

/-- Uniformly over all later starting dates and all sufficiently long
    windows. Both dates can depend arbitrarily on the path. -/
theorem cambrelle_read (e : 0 < ε) :
    ∃ B : ℕ, ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ) ≤ ε*N ∧
      ∀ x ∈ Icc 1 N, x ∉ E → ∀ t ≥ verdictTime N, ∀ h ≥ B,
        (CambrelleHigh x t h ↔ ¬Bounded x) := by
  obtain ⟨K,C,g⟩ := low_clock _ e
  obtain ⟨b,v⟩ := cambrelle_signal K
  refine ⟨b,?_⟩
  filter_upwards [log_eventually (C+b)] with N n
  refine ⟨behind K N C,g N,?_⟩
  intro x l r t a h u
  have p : Timely K (11*Nat.log 2 N+C) x := by
    by_contra v
    exact r (mem_filter.mpr ⟨l,v⟩)
  exact cambrelle_timely v (mem_Icc.mp l).1 p (by unfold verdictTime at a; omega) u

end CollatzConjecture.Ceiling.LateSegmentAgreement

namespace CollatzConjecture.Ceiling.LateSegmentAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting LifetimeProductLaw KeptComponentLaw RestoredEntranceSquares
open PassageCount (fee_numerator)
open TritBandScreen (kept_pos)
open CommonOrbitPower (obstruction obstruction_zero_iff OtherFork)
open Fork FirstExitPredecessors ClassTwoSignCriterion
open Frontier (DensityList density_list)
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


/-- Meet on the ordinary clock. Use only the first arm for the
    high decision, on a later shortcut segment. -/
def CambrellePair (b t h : ℕ → ℕ → ℕ) (x y : ℕ) :=
  PopelineMet (b x y) x y ∧ CambrelleHigh x (t x y) (h x y)

def CambrelleLong (B : ℕ) (h : ℕ → ℕ → ℕ) := ∀ x y, B ≤ h x y

theorem cambrelle_pairs (e : 0 < ε) :
    ∃ B, ∀ᶠ N in atTop, ∀ b t h, PopelineAfter N b → PopelineAfter N t → CambrelleLong B h →
      |pairFraction (CambrellePair b t h) N - observation N Set.Infinite| ≤ ε := by
  obtain ⟨K,C,r⟩ := low_clock _ (half_pos e)
  obtain ⟨A,p⟩ := popeline_bot K
  obtain ⟨B,q⟩ := cambrelle_signal K
  refine ⟨B,?_⟩
  filter_upwards [log_eventually (C+A+B)] with N l
  let m := 11*Nat.log 2 N+C
  obtain ⟨E,u,g⟩ := lost_symmetric (fun _ y => ¬Timely K m y) N (δ:=ε/2)
    (fun _ => by simpa [behind,m] using r N)
  intro b t h z s w
  refine pair_error (E:=E) e.le (u.trans_eq (by ring)) ?_
  intro x i y j a
  obtain ⟨y₁,x₁⟩ := g x i y j a
  have f := not_not.mp x₁
  have f' := not_not.mp y₁
  have u₁ := z x y
  have u₂ := s x y
  change CambrellePair b t h x y ↔ (Common x y).Infinite
  rw [CambrellePair,common_infinite,ShareRay,
    popeline_cut p f f' (show m+A ≤ b x y by unfold m; unfold verdictTime at u₁; omega),
    cambrelle_timely q (mem_Icc.mp i).1 f
      (show m+B ≤ t x y by unfold m; unfold verdictTime at u₂; omega) (w x y)]

end CollatzConjecture.Ceiling.LateSegmentAgreement

namespace CollatzConjecture.Ceiling.LateSegmentAgreement
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting LifetimeProductLaw KeptComponentLaw RestoredEntranceSquares
open PassageCount (fee_numerator)
open TritBandScreen (kept_pos)
open CommonOrbitPower (obstruction obstruction_zero_iff OtherFork)
open Fork FirstExitPredecessors ClassTwoSignCriterion
open Frontier (DensityList density_list)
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


variable {μ : (Set ℕ → Prop) → ℝ}
variable {b₀ t₀ h₀ : ℕ → ℕ → ℕ → ℕ} {n₀ M₀ : ℕ → ℕ}

def CambrellePlan (b₀ t₀ h₀ : ℕ → ℕ → ℕ → ℕ) :=
  ∀ B, ∀ᶠ N in atTop, PopelineAfter N (b₀ N) ∧ PopelineAfter N (t₀ N) ∧
    CambrelleLong B (h₀ N)

theorem cambrelle_infinite (w : CommonLaw μ) (k : CambrellePlan b₀ t₀ h₀) :
    Tendsto (fun N => pairFraction (CambrellePair (b₀ N) (t₀ N) (h₀ N)) N)
      atTop (𝓝 (μ Set.Infinite)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have p := show 0 < ε/3 by positivity
  obtain ⟨B,h⟩ := cambrelle_pairs p
  obtain ⟨M,g⟩ := w _ p
  filter_upwards [h,k B,eventually_ge_atTop M] with N a z l
  have v := a _ _ _ z.1 z.2.1 z.2.2
  rw [Real.dist_eq]
  exact ((abs_sub_le _ _ _).trans (add_le_add v (g N l _))).trans_lt (by linarith)

/-- A finite readout of the parent sign with one reset on the first
    arm and a trit table at any independently increasing depth. -/
noncomputable def cambrelleScore (N n M : ℕ) (b t h : ℕ → ℕ → ℕ) :=
  scale^2 * pairFraction (CambrellePair b t h) N + 2*cambraiEnergy n M

theorem cambrelle_magnet (p : DensityList f) (w : CommonLaw μ)
    (k : CambrellePlan b₀ t₀ h₀)
    (s : Tendsto n₀ atTop atTop) (r : Tendsto M₀ atTop atTop)
    (u : ∀ᶠ N in atTop, M₀ N < 3^(n₀ N)) :
    Tendsto (fun N => cambrelleScore N (n₀ N) (M₀ N) (b₀ N) (t₀ N) (h₀ N))
      atTop (𝓝 (scale^2 * obstruction μ)) := by
  rw [obstruction,mul_add,mul_left_comm (scale^2) 2]
  exact ((cambrelle_infinite w k).const_mul (scale^2)).add
    ((cambrai_energy p w s r u).const_mul 2)

theorem cambrelle_sign (k : CambrellePlan b₀ t₀ h₀)
    (s : Tendsto n₀ atTop atTop) (r : Tendsto M₀ atTop atTop)
    (u : ∀ᶠ N in atTop, M₀ N < 3^(n₀ N)) :
    Tendsto (fun N => cambrelleScore N (n₀ N) (M₀ N) (b₀ N) (t₀ N) (h₀ N))
      atTop (𝓝 0) ↔ SpandexSmall true := by
  obtain ⟨μ,w⟩ := common_law
  obtain ⟨f,p⟩ := density_list
  rw [spandex_complete,← obstruction_zero_iff w]
  have g := cambrelle_magnet p w k s r u
  constructor
  · intro l
    exact (mul_eq_zero.mp (tendsto_nhds_unique g l)).resolve_left (pow_ne_zero 2 scale_pos.ne')
  intro q
  simpa only [q,mul_zero] using g

end CollatzConjecture.Ceiling.LateSegmentAgreement
