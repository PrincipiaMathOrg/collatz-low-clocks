import Collatz.Community.Ledger.OddRankInterior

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
# Two separately testable upper bounds for the two community steps

At odd date m=n+2 write D(K) for the largest prefix gain through
rank K in the same histograms as OddRankInterior. SergeExtra n J K d
says D(K) <= D(J) + d without requiring a choice between tied rows.

* serge_upper. Under NoDivergentOrbit, for any positive error the
  inequality holds eventually for J=floor(m/2) and all K. Use the
  same cap as in cord_upper. There are now no watched escaping rays.
* serge_band. For each positive e, there are fixed q and d so that
  eventually for all J < m-d,
  (scale/2)^2 * mu(Infinite) < 2*(D(q*(m-1))-D(J)) + e.
  Compare the scalar and threshold-one gains to the linear-rank
  budget. The term from the foreign basins cancels.
* serge_force. An escaping orbit forces a positive improvement even
  when J is within a fixed distance of m. This holds regardless of
  whether foreign cycles also exist.
* serge_test. Arbitrarily small cofinal improvements, with J=floor(m/2)
  and K=q*(m-1) separately for each q, are equivalent to NoDivergentOrbit.
* serge_split. This test and cord_test recover the exact two steps
  of Collatz.Reduction. They need no common choice of dates.

Both upper bounds remain open. No appeal to the full limit for all
ranks or to threshold convergence at moving cutoffs is needed.
-/

namespace CollatzConjecture.Ceiling.OddRankSeparation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower MovingOddLevels OddGenerationRows AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRankInterior
open FourthLevelFlux (scale scale_pos)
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

lemma serge_idle (h : NoDivergentOrbit) (w : CordFull n H X) (z : ℕ) :
    cordDiff n X z z ≤ if z ∈ reelSeen H n then 0 else max 0 (reelDelta n z) := by
  split
  · rename_i e
    obtain ⟨a,g,rfl⟩ := mem_image.mp e
    rw [cordDiff,min_eq_left (w a g (h a (mem_filter.mp g).2.pos))]
    exact sub_nonpos.mpr (min_le_left _ _)
  exact cord_cap_le (le_max_left ..) (le_max_right ..)

lemma serge_capped (h : NoDivergentOrbit) (X : ℝ) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ K, CordCap n K X ε := by
  obtain ⟨H,j⟩ := reel_local e
  filter_upwards [j,cord_full H X] with n v w K A l _
  refine ⟨A,l,rfl,?_⟩
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  have g : (A.filter fun z => z ∉ reelSeen H n) ⊆ reelRows n \ reelSeen H n := by
    intro z b
    obtain ⟨k,t⟩ := mem_filter.mp b
    exact mem_sdiff.mpr ⟨l k,t⟩
  have b := sum_le_sum_of_subset_of_nonneg (f:=fun z => max 0 (reelDelta n z))
    g (fun _ _ _ => le_max_left ..)
  rw [sum_filter] at b
  refine le_trans (sum_le_sum (s:=A) fun z _ => serge_idle h w z) (le_trans ?_ v)
  simpa only [ite_not,reelLeak] using b

theorem serge_all (h : NoDivergentOrbit) (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ K, WeltFirst n K (scale/2 * warpForeign f + ε) := by
  obtain ⟨C,c⟩ := dahlia_floor
  let X := max 1 (6*C)
  have q : scale/2 ≤ X := silk_small.trans (le_max_left ..)
  have l := warp_plateau p (silk_first p) (half_pos scale_pos) q
  filter_upwards [serge_capped h X (half_pos e),
    l.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos e)))] with n w r K
  rw [cord_gain] at r
  have y := add_nonneg (mul_nonneg (half_pos scale_pos).le (felt_foreign_nn p)) (half_pos e).le
  have a := cord_lift (cord_high p c (le_max_right 1 (6*C)) n) y (half_pos e).le r.le (w K)
  rw [add_assoc,add_halves] at a
  exact a

end CollatzConjecture.Ceiling.OddRankSeparation

namespace CollatzConjecture.Ceiling.OddRankSeparation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower MovingOddLevels OddGenerationRows AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRankInterior
open FourthLevelFlux (scale scale_pos)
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

/-- The extra prefix gain available by opening ranks J through K. -/
def SergeExtra (n J K : ℕ) (d : ℝ) :=
  ∀ r : ℝ, WeltFirst n J r → WeltFirst n K (r+d)

lemma serge_larger (h : WeltFirst n K X) (b : X ≤ Y) : WeltFirst n K Y := by
  intro A g m
  obtain ⟨J,c,k,a⟩ := h A g m
  exact ⟨J,c,k,a.trans (add_le_add_right b _)⟩

lemma serge_nn (h : WeltFirst n K X) : 0 ≤ X := by
  obtain ⟨J,_,l,r⟩ := h ∅ (empty_subset _) (by simp)
  have a : J=∅ := card_eq_zero.mp l
  simpa only [a,sum_empty,zero_add] using r

theorem serge_upper (h : NoDivergentOrbit) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ K, SergeExtra n ((n+2)/2) K ε := by
  obtain ⟨f,p⟩ := density_list
  filter_upwards [serge_all h p (half_pos e),cord_half_limit p (half_pos e)] with n a b K r l
  have t := lt_of_not_ge fun u => b.2 (serge_larger l u)
  exact serge_larger (a K) (by linarith only [t])

variable {μ : (Set ℕ → Prop) → ℝ}

theorem serge_score (p : DensityList f) (w : CommonLaw μ) :
    Tendsto (fun n => feltScore n + warpGain (warpRise 1) (silkSample n) n)
      atTop (𝓝 ((scale/2)^2 * μ Set.Infinite + 2*(scale/2 * warpForeign f))) := by
  have a := (felt_limit p w).add (warp_plateau p (silk_first p) (half_pos scale_pos) silk_small)
  rw [feltValue,add_assoc,← two_mul] at a
  exact a

theorem serge_linear (p : DensityList f) (w : CommonLaw μ) (e : 0 < ε) :
    ∃ q : ℕ, ∀ᶠ n in atTop, ∀ r : ℝ, WeltFirst n (q*(n+1)) r →
      (scale/2)^2 * μ Set.Infinite + 2*(scale/2 * warpForeign f) < 2*r + ε := by
  obtain ⟨C,c,h⟩ := welt_bound
  obtain ⟨x,b,l,a⟩ := welt_tolerance c e
  obtain ⟨q,g⟩ := welt_choose_size b
  refine ⟨q,?_⟩
  have j := (serge_score p w).eventually (lt_mem_nhds (sub_lt_self _ (half_pos e)))
  filter_upwards [h,j] with n v t r u
  have z := welt_head b l (g n) u v
  nlinarith only [t,z,a,e,mul_nonneg (serge_nn u) b.le]

end CollatzConjecture.Ceiling.OddRankSeparation

namespace CollatzConjecture.Ceiling.OddRankSeparation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower MovingOddLevels OddGenerationRows AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRankInterior
open FourthLevelFlux (scale scale_pos)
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

theorem serge_band (w : CommonLaw μ) (e : 0 < ε) :
    ∃ q d : ℕ, ∀ᶠ n in atTop, ∀ J, J < n+2-d →
      ∀ δ, SergeExtra n J (q*(n+1)) δ → (scale/2)^2 * μ Set.Infinite < 2*δ + ε := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨q,h⟩ := serge_linear p w (half_pos e)
  obtain ⟨d,a⟩ := cord_upper p (show 0 < ε/4 by positivity)
  refine ⟨q,d,?_⟩
  filter_upwards [h,a] with n b t J g δ r
  linarith only [b _ (r _ (t J g))]

theorem serge_force (v : ¬NoDivergentOrbit) :
    ∃ (q d : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ᶠ n in atTop, ∀ J, J < n+2-d → ¬SergeExtra n J (q*(n+1)) δ := by
  obtain ⟨μ,w⟩ := common_law
  have g : 0 < μ Set.Infinite :=
    lt_of_le_of_ne (event_nonneg w _) (Ne.symm (mt w.infinite_zero.mp v))
  have b := mul_pos (pow_pos (half_pos scale_pos) 2) g
  obtain ⟨q,d,h⟩ := serge_band w (half_pos b)
  refine ⟨q,d,_,half_pos (half_pos b),?_⟩
  filter_upwards [h] with n a J u r
  linarith only [a J u _ r]

def SergeTest := ∀ q : ℕ, ∀ ε : ℝ, 0 < ε → ∀ N,
  ∃ n ≥ N, SergeExtra n ((n+2)/2) (q*(n+1)) ε

theorem serge_test : SergeTest ↔ NoDivergentOrbit := by
  constructor
  · intro h
    by_contra v
    obtain ⟨q,d,δ,e,t⟩ := serge_force v
    obtain ⟨N,r⟩ := eventually_atTop.1 (t.and (eventually_ge_atTop (2*d)))
    obtain ⟨n,k,g⟩ := h q δ e N
    obtain ⟨a,b⟩ := r n k
    exact a _ (by omega) g
  intro h q ε e N
  obtain ⟨n,t,w⟩ := ((eventually_ge_atTop N).and (serge_upper h e)).exists
  exact ⟨n,t,w _⟩

theorem serge_split :
    CordHalf ∧ SergeTest ↔ ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  rw [cord_test,serge_test]
  exact ⟨fun ⟨a,b⟩ => collatz_of_open_steps a b,open_steps_of_collatz⟩

end CollatzConjecture.Ceiling.OddRankSeparation
