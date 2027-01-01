import Collatz.Community.Ledger.CommonSetClockLaw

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
# Gaussian timing of the signed parent test, using only two observed prefixes

Use CommonSetClockLaw's ordinary clock. Let A be the intersection
of the actual prefixes. At z IN A put delta = 1 minus the number of
ordinary parents in A. Count a head if there is positive delta,
a fork if there is negative delta, and subtract two if 8 is in A.
Even if the target is bounded by K, its parents range over all A.

* dial_score, dial_center. In the average over the N by N square,
  restricting the head and fork to z <= K recovers the full target
  excess T_K times Phi(a) Phi(b), uniformly over K >= 4 at each pair
  of fixed normalized dates a,b. At a=b=0 the multiplier is 1/4.
* dial_read, dial_four. Drop the height cutoff. Four times the
  observed score at the two centers tends to the obstruction.
* dial_components. Two nonnegative, finite tests separately recover
  the two terms, with the same clock factors. On an individual
  finite sample the signed and positive readings may differ.

Key point: on an infinite intersection, once a common point has been
seen, the observed portion already includes the head and all common
ancestors of every visible vertex. On a finite intersection, an
arbitrarily small extra allowance in the normalized clocks reveals
the rest except on a set of arbitrarily small probability.
No effective rate or vanishing of the obstruction is asserted.
-/

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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

/-- Only the intersection actually seen by the two clocks. -/
def dialCore (N : ℕ) (α β : ℝ) (x y : ℕ) : Set ℕ :=
  {z | NoonBy N α z x ∧ NoonBy N β z y}

lemma dial_sub (N : ℕ) (α β : ℝ) (x y : ℕ) : dialCore N α β x y ⊆ Common x y :=
  fun _ h => ⟨noon_reach h.1,noon_reach h.2⟩

lemma dial_empty (u : ¬NoonMeet N α β x y) : dialCore N α β x y = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp u

/-- For N>1 the clock predicate is decidable by truncating the
ordinary trace at a finite integer. The number of steps can be zero. -/
lemma dial_prefix (l : 1 < N) (α : ℝ) :
    ∃ B, ∀ x z, NoonBy N α z x ↔ ∃ i < B, collatzStep^[i] x = z := by
  have g : 0 < noonTick N := by
    have h := Real.log_pos (by exact_mod_cast l : (1:ℝ) < N)
    have b := scale_pos
    exact div_pos (by unfold harborRoot; positivity) noon_ln
  obtain ⟨t,d⟩ := exists_nat_gt ((α-noonPhase N 0)/noonTick N)
  have f : ∃ t, α < noonPhase N t := by
    have u := (div_lt_iff₀ g).mp d
    have q := noon_add N 0 t
    rw [zero_add] at q
    exact ⟨t,by linarith only [u,q]⟩
  refine ⟨Nat.find f,?_⟩
  intro x z
  constructor
  · rintro ⟨i,p,b⟩
    exact ⟨i,lt_of_not_ge (fun v => (Nat.find_spec f).not_ge
      (((noon_mono N) v).trans b)),p⟩
  rintro ⟨i,p,b⟩
  exact ⟨i,b,le_of_not_gt (Nat.find_min f p)⟩

def DialReady (B : ℕ) (s : Set ℕ) :=
  s.Finite → ∀ z ∈ s, NoonNear z B s

lemma dial_ready (x y : ℕ) : ∀ᶠ B in atTop, DialReady B (Common x y) := by
  by_cases a : (Common x y).Finite
  · have g := (eventually_all_finite (l:=atTop) (p:=fun z B => NoonNear z B (Common x y))
      a).mpr (fun z _ => noon_near x y z)
    exact g.mono fun _ h _ => h
  exact Eventually.of_forall fun _ h => (a h).elim

lemma dial_complete (u : NoonMeet N (α-ε) (β-ε) x y)
    (b : ∀ i j : ℕ, j ≤ i+K → noonPhase N j ≤ noonPhase N i + ε)
    (d : DialReady K (Common x y)) (f : (Common x y).Finite) :
    dialCore N α β x y = Common x y := by
  apply Set.Subset.antisymm (dial_sub ..)
  intro z h
  obtain ⟨w,r,s⟩ := u
  have t := d f _ h w ⟨noon_reach r,noon_reach s⟩
  exact ⟨by simpa only [sub_add_cancel] using noon_catch b r h.1 t,
    by simpa only [sub_add_cancel] using noon_catch b s h.2 t⟩

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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

/-- Admissibility is needed only on genuinely infinite paths.
Finite common sets are learned in full away from the boundary. -/
def DialEvent (Q : Set ℕ → Prop) :=
  ¬Q ∅ ∧ ∀ N α β x y, (Common x y).Infinite → NoonMeet N α β x y →
    (Q (dialCore N α β x y) ↔ Q (Common x y))

noncomputable def dialMass (α β : ℝ) (Q : Set ℕ → Prop) (N : ℕ) :=
  pairFraction (fun x y => Q (dialCore N α β x y)) N

noncomputable def dialMeet (α β : ℝ) (N : ℕ) :=
  pairFraction (NoonMeet N α β) N

lemma dial_monotone (e : 0 < ε) (u : NoonMeet N (α-ε) (β-ε) x y) :
    NoonMeet N α β x y := by
  obtain ⟨z,⟨i,p,g⟩,j,q,h⟩ := u
  exact ⟨z,⟨i,p,by linarith only [e,g]⟩,j,q,by linarith only [e,h]⟩

lemma dial_error {Q : Set ℕ → Prop} (d : DialEvent Q) (e : 0 < ε)
    (b : ∀ i j : ℕ, j ≤ i+K → noonPhase N j ≤ noonPhase N i + ε) :
    |flag (Q (dialCore N α β x y)) -
      flag (NoonMeet N α β x y ∧ Q (Common x y))| ≤
      flag (NoonMeet N α β x y) - flag (NoonMeet N (α-ε) (β-ε) x y) +
      flag (¬DialReady K (Common x y)) := by
  have q := (flag_bounds (¬ DialReady K (Common x y))).1
  by_cases a : NoonMeet N α β x y
  · rw [and_iff_right a,flag_yes a]
    have w : |flag (Q (dialCore N α β x y)) - flag (Q (Common x y))| ≤ 1 := by
      obtain ⟨r,s⟩ := flag_bounds (Q (dialCore N α β x y))
      obtain ⟨v,u⟩ := flag_bounds (Q (Common x y))
      rw [abs_le]
      constructor <;> linarith only [r,s,v,u]
    by_cases h : NoonMeet N (α-ε) (β-ε) x y
    · rw [flag_yes h,sub_self,zero_add]
      by_cases p : DialReady K (Common x y)
      · have r : Q (dialCore N α β x y) ↔ Q (Common x y) := by
          rcases (Common x y).finite_or_infinite with u|u
          · rw [dial_complete h b p u]
          exact d.2 _ _ _ _ _ u a
        rw [r,sub_self,abs_zero]
        exact q
      rw [flag_yes p]
      exact w
    rw [flag_no h,sub_zero]
    exact w.trans (le_add_of_nonneg_right q)
  have f : ¬NoonMeet N (α-ε) (β-ε) x y := mt (dial_monotone e) a
  rw [dial_empty a,flag_no d.1,flag_no (show ¬(NoonMeet N α β x y ∧ Q (Common x y)) from fun p => a p.1),flag_no a,flag_no f,sub_self,
    abs_zero,zero_add]
  exact q

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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

lemma dial_diff {Q : Set ℕ → Prop} (d : DialEvent Q) (e : 0 < ε) (α β : ℝ)
    (b : ∀ i j : ℕ, j ≤ i+K → noonPhase N j ≤ noonPhase N i + ε) :
    |dialMass α β Q N - noonMass α β Q N| ≤
      dialMeet α β N - dialMeet (α-ε) (β-ε) N +
      mean N (fun s => flag (¬ DialReady K s)) := by
  simp only [dialMass,noonMass,dialMeet,noon_square,mean,← sub_div,← add_div,
    ← sum_sub_distrib,← sum_add_distrib]
  rw [abs_div,abs_of_nonneg (sq_nonneg (N:ℝ))]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun _ _ => dial_error d e b)) (sq_nonneg _)

variable {μ : (Set ℕ → Prop) → ℝ}

lemma dial_meeting (h : CommonLaw μ) (α β : ℝ) :
    Tendsto (dialMeet α β) atTop (𝓝 (harborPhi α * harborPhi β * μ Set.Nonempty)) := by
  refine (noon_factor h α β (Q:=Set.Nonempty) (by simp)).congr fun N => ?_
  rw [dialMeet,noonMass]
  congr 1
  funext x y
  exact propext (and_iff_left_of_imp (fun ⟨z,a,b⟩ =>
    ⟨z,noon_reach a,noon_reach b⟩))

lemma dial_continuity (α β X : ℝ) :
    Tendsto (fun u : ℝ => harborPhi α * harborPhi β * X -
      harborPhi (α-u) * harborPhi (β-u) * X) (𝓝[>] 0) (𝓝 0) := by
  have g : Continuous harborPhi := continuous_iff_continuousAt.mpr
    fun t => (coast_density t).continuousAt
  have a : Continuous (fun u : ℝ => harborPhi α * harborPhi β * X -
      harborPhi (α-u) * harborPhi (β-u) * X) :=
    continuous_const.sub (((g.comp (continuous_const.sub continuous_id)).mul
      (g.comp (continuous_const.sub continuous_id))).mul_const X)
  simpa only [sub_zero,sub_self] using
    ((a.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))

theorem dial_boundary (α β : ℝ) (e : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N in atTop, dialMeet α β N - dialMeet (α-r) (β-r) N ≤ ε := by
  obtain ⟨μ,h⟩ := common_law
  have w : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨r,p,q⟩ := (w.and ((dial_continuity α β (μ Set.Nonempty)).eventually
    (gt_mem_nhds e))).exists
  have t := (dial_meeting h α β).sub (dial_meeting h (α-r) (β-r))
  exact ⟨r,p,(t.eventually (gt_mem_nhds q)).mono fun _ v => le_of_lt v⟩

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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

/-- Unlike the full common-set label, every observation here is
made on just the two prefixes. The event may vary with N. -/
theorem dial_uniform (h : CommonLaw μ) (α β : ℝ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ Q : Set ℕ → Prop, DialEvent Q →
      |dialMass α β Q N - harborPhi α * harborPhi β * μ Q| ≤ ε := by
  obtain ⟨r,p,q⟩ := dial_boundary α β (by positivity : 0 < ε/4)
  obtain ⟨K,b⟩ := (noon_tight h (Q:=DialReady) dial_ready
    (by positivity : 0 < ε/4)).exists
  filter_upwards [q,b,noon_shift K p,noon_uniform h α β (half_pos e)] with N l a t w
  intro Q d
  refine (abs_sub_le _ (noonMass α β Q N) _).trans ?_
  have f := (dial_diff d p α β t).trans (add_le_add l a)
  exact (add_le_add f (w Q d.1)).trans_eq (by ring)

theorem dial_limit (h : CommonLaw μ) (α β : ℝ) {Q : Set ℕ → Prop} (d : DialEvent Q) :
    Tendsto (dialMass α β Q) atTop (𝓝 (harborPhi α * harborPhi β * μ Q)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [dial_uniform h α β (half_pos e)] with N v
  rw [Real.dist_eq]
  exact (v Q d).trans_lt (half_lt_self e)

theorem dial_quarter (h : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ Q : Set ℕ → Prop, DialEvent Q →
      |dialMass 0 0 Q N - μ Q/4| ≤ ε := by
  filter_upwards [dial_uniform h 0 0 e] with N u
  intro Q d
  have v := u Q d
  rwa [harbor_half,show (1:ℝ)/2*(1/2)*μ Q = μ Q/4 by ring] at v

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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

lemma dial_earlier (b : ¬Bounded x) (q : reachesTarget u x) (h : reachesTarget z u)
    (r : NoonBy N α z x) : NoonBy N α u x := by
  obtain ⟨i,rfl⟩ := q
  obtain ⟨j,rfl⟩ := h
  obtain ⟨k,v,f⟩ := r
  rw [← Function.iterate_add_apply] at v
  have l : i ≤ k := by
    by_contra! p
    exact clock_strict ordinary_clock b (show k < j+i by omega) v
  exact ⟨i,rfl,((noon_mono N) l).trans f⟩

lemma dial_ancestry (p : (Common x y).Infinite) (q : u ∈ Common x y)
    (h : reachesTarget z u) (r : z ∈ dialCore N α β x y) :
    u ∈ dialCore N α β x y :=
  ⟨dial_earlier (both_escape p).1 q.1 h r.1,dial_earlier (both_escape p).2 q.2 h r.2⟩

lemma dial_feed (p : (Common x y).Infinite) (r : z ∈ dialCore N α β x y) :
    feeders (dialCore N α β x y) z = feeders (Common x y) z := by
  ext u
  rw [feeder_iff,feeder_iff]
  exact ⟨fun h => ⟨dial_sub _ _ _ _ _ h.1,h.2⟩,
    fun h => ⟨dial_ancestry p h.1 ⟨1,h.2⟩ r,h.2⟩⟩

lemma dial_delta (p : (Common x y).Infinite) (r : z ∈ dialCore N α β x y) :
    delta (dialCore N α β x y) z = delta (Common x y) z := by
  rw [delta_card,delta_card,dial_feed p r,flag_yes r,flag_yes (dial_sub _ _ _ _ _ r)]

lemma dial_hidden (p : (Common x y).Infinite) (u : NoonMeet N α β x y)
    (v : z ∉ dialCore N α β x y) : delta (Common x y) z = 0 := by
  by_cases a : z ∈ Common x y
  · obtain ⟨g,b,f⟩ := first_common p.nonempty
    obtain ⟨i,rfl⟩ := f z a
    rcases i with _|i
    · obtain ⟨w,d⟩ := u
      exact (v (dial_ancestry p b (f w (dial_sub _ _ _ _ _ d)) d)).elim
    have r : collatzStep^[i] g ∈ Common x y := common_forward b ⟨i,rfl⟩
    exact le_antisymm (delta_nonpos_of_feeder
      ⟨_,feeder_iff.mpr ⟨r,(Function.iterate_succ_apply' ..).symm⟩⟩)
      (delta_injective (infinite_injective p) _)
  exact delta_absent a

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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

/-- Only test a vertex in the observed common set. This guard
prevents charging an unobserved successor at the time boundary. -/
def DialMark (K : ℕ) (P : ℝ → Prop) (s : Set ℕ) :=
  ∃ z ≤ K, z ∈ s ∧ P (delta s z)

def DialHead (K : ℕ) := DialMark K (0 < ·)
def DialFork (K : ℕ) := DialMark K (· < 0)

lemma dial_mark {P : ℝ → Prop} (d : ¬P 0) (K : ℕ) : DialEvent (DialMark K P) := by
  constructor
  · rintro ⟨_,_,p,_⟩
    exact p
  intro N α β x y p u
  constructor
  · rintro ⟨z,l,r,q⟩
    exact ⟨z,l,dial_sub _ _ _ _ _ r,by rwa [← dial_delta p r]⟩
  rintro ⟨z,l,_,q⟩
  by_cases r : z ∈ dialCore N α β x y
  · exact ⟨z,l,r,by rwa [dial_delta p r]⟩
  rw [dial_hidden p u r] at q
  exact (d q).elim

lemma dial_head (K : ℕ) : DialEvent (DialHead K) := dial_mark (lt_irrefl _) K
lemma dial_fork (K : ℕ) : DialEvent (DialFork K) := dial_mark (P:=fun v => v < 0) (lt_irrefl _) K

lemma dial_eight : DialEvent (fun s => 8 ∈ s) := by
  refine ⟨by simp,?_⟩
  intro N α β x y p _
  exact ⟨fun h => dial_sub N α β x y h,
    fun r => (eight_forces_fork r (infinite_injective p)).elim⟩

lemma dial_head_iff (K x y : ℕ) :
    DialHead K (Common x y) ↔
      ((range (K+1)).filter (fun z => 0 < delta (Common x y) z)).Nonempty := by
  constructor
  · rintro ⟨z,l,_,p⟩
    exact ⟨z,mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩⟩
  rintro ⟨z,v⟩
  obtain ⟨l,p⟩ := mem_filter.mp v
  exact ⟨z,Nat.le_of_lt_succ (mem_range.mp l),by
    by_contra r
    rw [delta_absent r] at p
    exact (lt_irrefl _ p),p⟩

lemma dial_fork_iff (K x y : ℕ) :
    DialFork K (Common x y) ↔
      ((range (K+1)).filter (fun z => delta (Common x y) z < 0)).Nonempty := by
  constructor
  · rintro ⟨z,l,_,p⟩
    exact ⟨z,mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩⟩
  rintro ⟨z,v⟩
  obtain ⟨l,p⟩ := mem_filter.mp v
  exact ⟨z,Nat.le_of_lt_succ (mem_range.mp l),by
    by_contra r
    rw [delta_absent r] at p
    exact (lt_irrefl _ p),p⟩

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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

lemma dial_positive (h : 0 < delta (Common x y) z) :
    delta (Common x y) z = 1 := by
  by_cases a : z ∈ Common x y
  · have w : feeders (Common x y) z = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ v => h.not_ge (delta_nonpos_of_feeder ⟨_,v⟩))
    rw [delta_card,w,flag_yes a,card_empty,Nat.cast_zero,sub_zero]
  exact (h.ne' (delta_absent a)).elim

lemma dial_negative (h : delta (Common x y) z < 0) :
    1 ≤ -delta (Common x y) z := by
  by_cases a : z ∈ Common x y
  · rw [delta_card,flag_yes a] at h ⊢
    have d : 1 < (feeders (Common x y) z).card := by
      exact_mod_cast sub_neg.mp h
    have b : (2:ℝ) ≤ (feeders (Common x y) z).card :=
      by exact_mod_cast (show 2 ≤ (feeders (Common x y) z).card by omega)
    linarith only [b]
  exact (h.ne (delta_absent a)).elim

lemma dial_gain (K x y : ℕ) :
    gain K (Common x y) = flag (DialHead K (Common x y)) := by
  rw [dial_head_iff]
  let S := (range (K+1)).filter (fun z => 0 < delta (Common x y) z)
  by_cases h : S.Nonempty
  · rw [flag_yes h]
    refine le_antisymm (gain_bounds K x y).2 ?_
    obtain ⟨z,l⟩ := h
    rw [← dial_positive (mem_filter.mp l).2]
    exact single_le_sum (f:=delta (Common x y)) (fun _ v => (mem_filter.mp v).2.le) l
  have d : S = ∅ := not_nonempty_iff_eq_empty.mp h
  rw [flag_no h]
  change ∑ z ∈ S, delta (Common x y) z = 0
  rw [d,sum_empty]

lemma dial_loss (K x y : ℕ) :
    loss K (Common x y) = flag (DialFork K (Common x y)) := by
  rw [dial_fork_iff]
  let S := (range (K+1)).filter (fun z => delta (Common x y) z < 0)
  by_cases h : S.Nonempty
  · rw [flag_yes h]
    refine le_antisymm (loss_bounds K x y).2 ?_
    obtain ⟨z,l⟩ := h
    rw [loss,← sum_neg_distrib]
    refine (dial_negative (mem_filter.mp l).2).trans ?_
    exact single_le_sum (f:=fun i => -delta (Common x y) i)
      (fun _ v => neg_nonneg.mpr (mem_filter.mp v).2.le) l
  have d : S = ∅ := not_nonempty_iff_eq_empty.mp h
  rw [flag_no h]
  change -(∑ z ∈ S, delta (Common x y) z) = 0
  rw [d,sum_empty,neg_zero]

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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

lemma dial_terms (K N : ℕ) :
    mean N (headSum K) = mean N (fun s => flag (DialHead K s)) +
      mean N (fun s => flag (DialFork K s)) := by
  rw [← mean_add]
  exact congrArg (fun r : ℝ => r / (N:ℝ)^2) (sum_congr rfl fun t _ => by
    rw [headSum_eq,dial_gain,dial_loss])

theorem dial_truth (p : DensityList f) (h : CommonLaw μ) (k : 4 ≤ K) :
    μ (DialHead K) + μ (DialFork K) - 2 * μ (fun s => 8 ∈ s) = targetExcess K f := by
  have v := ((event_limit h (DialHead K)).add (event_limit h (DialFork K))).sub
    ((event_limit h (fun s => 8 ∈ s)).const_mul 2)
  apply tendsto_nhds_unique v
  refine (target_limit p K).congr fun N => ?_
  rw [← dial_terms,mean_head k,mean_visit]
  ring

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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
/-- No orbit beyond the dates a,b enters this statistic. -/
noncomputable def dialScore (α β : ℝ) (K N : ℕ) :=
  dialMass α β (DialHead K) N + dialMass α β (DialFork K) N -
    2 * dialMass α β (fun s => 8 ∈ s) N

theorem dial_score (p : DensityList f) (α β : ℝ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ K ≥ 4, |dialScore α β K N -
      harborPhi α * harborPhi β * targetExcess K f| ≤ ε := by
  obtain ⟨μ,h⟩ := common_law
  filter_upwards [dial_uniform h α β (by positivity : 0 < ε/4)] with N d
  intro K k
  obtain ⟨a,b⟩ := abs_le.mp (d _ (dial_head K))
  obtain ⟨c,r⟩ := abs_le.mp (d _ (dial_fork K))
  obtain ⟨u,v⟩ := abs_le.mp (d _ dial_eight)
  rw [dialScore,← dial_truth p h k,abs_le]
  constructor <;> linarith only [a,b,c,r,u,v]

theorem dial_center (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ K ≥ 4, |4 * dialScore 0 0 K N - targetExcess K f| ≤ ε := by
  filter_upwards [dial_score p 0 0 (by positivity : 0 < ε/4)] with N d
  intro K k
  specialize d K k
  rw [harbor_half,abs_le] at d
  rw [abs_le]
  constructor <;> linarith only [d]

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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

theorem dial_diagonal (h : CommonLaw μ) (α β : ℝ) {D : ℕ → ℕ}
    (t : Tendsto D atTop atTop) :
    Tendsto (fun N => dialScore α β (D N) N) atTop
      (𝓝 (harborPhi α * harborPhi β * obstruction μ)) := by
  obtain ⟨f,p⟩ := density_list
  have v := ((excess_limit p h).comp t).const_mul (harborPhi α * harborPhi β)
  rw [Metric.tendsto_nhds] at v ⊢
  intro ε e
  filter_upwards [t.eventually (eventually_ge_atTop 4),dial_score p α β (half_pos e),
    v _ (half_pos e)] with N k d b
  rw [Real.dist_eq] at b ⊢
  exact (abs_sub_le _ (harborPhi α * harborPhi β * targetExcess (D N) f) _).trans_lt
    ((add_lt_add_of_le_of_lt (d _ k) b).trans_eq (add_halves ε))

theorem dial_magnet (h : CommonLaw μ) {D : ℕ → ℕ} (t : Tendsto D atTop atTop) :
    Tendsto (fun N => dialScore 0 0 (D N) N) atTop (𝓝 (obstruction μ / 4)) := by
  have g := dial_diagonal h 0 0 t
  rwa [harbor_half,show (1:ℝ)/2 * (1/2) * obstruction μ = obstruction μ / 4 by ring] at g

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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
/-- Range all marks over the actually observed vertices. -/
def DialAny (P : ℝ → Prop) (s : Set ℕ) := ∃ z ∈ s, P (delta s z)

noncomputable def dialRead (α β : ℝ) (N : ℕ) :=
  dialMass α β (DialAny (0 < ·)) N + dialMass α β (DialAny (· < 0)) N -
    2 * dialMass α β (fun s => 8 ∈ s) N

lemma dial_cap (n : 1 < N) (α β : ℝ) :
    ∃ K ≥ N, ∀ x ≤ N, ∀ y, ∀ z ∈ dialCore N α β x y, z ≤ K := by
  obtain ⟨B,h⟩ := dial_prefix n α
  let S := (range (N+1)) ×ˢ range B
  let v : ℕ × ℕ → ℕ := fun p => collatzStep^[p.2] p.1
  refine ⟨max N (S.sup v),le_max_left ..,?_⟩
  intro x a y z b
  obtain ⟨i,l,rfl⟩ := (h x z).mp b.1
  have d : (x,i) ∈ S := mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr l⟩
  exact (le_sup (f:=v) d).trans (le_max_right ..)

lemma dial_cut (h : ∀ x ≤ N, ∀ y, ∀ z ∈ dialCore N α β x y, z ≤ K)
    (P : ℝ → Prop) :
    dialMass α β (DialAny P) N = dialMass α β (DialMark K P) N := by
  rw [dialMass,dialMass,noon_square,noon_square]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have l := (mem_Icc.mp (mem_product.mp hp).1).2
  apply congrArg flag
  apply propext
  constructor
  · rintro ⟨z,a,b⟩
    exact ⟨z,h _ l _ _ a,a,b⟩
  rintro ⟨z,_,a,b⟩
  exact ⟨z,a,b⟩

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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

lemma dial_cover (α β : ℝ) :
    ∃ D : ℕ → ℕ, Tendsto D atTop atTop ∧
      ∀ᶠ N in atTop, dialRead α β N = dialScore α β (D N) N := by
  have t : ∀ N, ∃ K ≥ N, 1 < N → dialRead α β N = dialScore α β K N := by
    intro N
    by_cases h : 1 < N
    · obtain ⟨K,k,v⟩ := dial_cap h α β
      refine ⟨K,k,fun _ => ?_⟩
      rw [dialRead,dialScore,dial_cut v,dial_cut v]
      rfl
    exact ⟨N,le_rfl,fun x => (h x).elim⟩
  choose D l s using t
  exact ⟨D,tendsto_atTop_mono l tendsto_id,
    (eventually_gt_atTop 1).mono fun _ d => s _ d⟩

/-- All observed vertices, no height cutoff. -/
theorem dial_read (h : CommonLaw μ) (α β : ℝ) :
    Tendsto (dialRead α β) atTop (𝓝 (harborPhi α * harborPhi β * obstruction μ)) := by
  obtain ⟨D,t,d⟩ := dial_cover α β
  exact (dial_diagonal h α β t).congr' (d.mono fun _ a => a.symm)

theorem dial_four (h : CommonLaw μ) :
    Tendsto (fun N => 4 * dialRead 0 0 N) atTop (𝓝 (obstruction μ)) := by
  have t := (dial_read h 0 0).const_mul 4
  rwa [harbor_half,show (4:ℝ)*(1/2*(1/2)*obstruction μ) = obstruction μ by ring] at t

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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
/-- A head and no collision of successors within the observed set. -/
def DialOpen (s : Set ℕ) := NoFork s ∧ DialAny (0 < ·) s

lemma dial_inj (p : (Common x y).Infinite) (N : ℕ) (α β : ℝ) :
    NoFork (dialCore N α β x y) :=
  (show Set.InjOn collatzStep (Common x y) from infinite_injective p).mono (dial_sub ..)

lemma dial_open_common (x y : ℕ) : DialOpen (Common x y) ↔ (Common x y).Infinite := by
  constructor
  · rintro ⟨i,z,_,v⟩ s
    exact v.ne (finite_no_head s i z).symm
  intro p
  obtain ⟨z,d⟩ := head_exists (Or.inl p)
  have a : z ∈ Common x y := by
    by_contra v
    exact zero_ne_one ((delta_absent v).symm.trans d)
  exact ⟨infinite_injective p,z,a,d ▸ zero_lt_one⟩

lemma dial_open : DialEvent DialOpen := by
  constructor
  · rintro ⟨_,_,a,_⟩
    exact a
  intro N α β x y p u
  rw [dial_open_common,iff_true_intro p,iff_true]
  obtain ⟨z,d⟩ := head_exists (Or.inl p)
  have v : z ∈ dialCore N α β x y := by
    by_contra t
    exact zero_ne_one ((dial_hidden p u t).symm.trans d)
  exact ⟨dial_inj p N α β,z,v,by rw [dial_delta p v,d];exact zero_lt_one⟩

lemma dial_other : DialEvent OtherFork := by
  refine ⟨fun h => h.1 (fun _ m => m.elim),?_⟩
  intro N α β x y p _
  exact iff_of_false (fun h => h.1 (dial_inj p N α β))
    (fun h => h.1 (infinite_injective p))

end CollatzConjecture.Ceiling.ObservedParentClock

namespace CollatzConjecture.Ceiling.ObservedParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonSetClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock both_escape)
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

theorem dial_open_law (h : CommonLaw μ) :
    μ DialOpen = μ Set.Infinite := by
  apply tendsto_nhds_unique (event_limit h DialOpen)
  refine (event_limit h Set.Infinite).congr fun N => ?_
  unfold mean
  congr 1
  refine sum_congr rfl fun p _ => ?_
  simp only [dial_open_common]

/-- Two separate probabilities, both computed from the same
two ordinary finite prefixes for N>1. -/
theorem dial_components (h : CommonLaw μ) (α β : ℝ) :
    Tendsto (dialMass α β DialOpen) atTop
      (𝓝 (harborPhi α * harborPhi β * μ Set.Infinite)) ∧
    Tendsto (dialMass α β OtherFork) atTop
      (𝓝 (harborPhi α * harborPhi β * μ OtherFork)) := by
  rw [← dial_open_law h]
  exact ⟨dial_limit h α β dial_open,dial_limit h α β dial_other⟩

noncomputable def dialPositive (α β : ℝ) (N : ℕ) :=
  dialMass α β DialOpen N + 2 * dialMass α β OtherFork N

theorem dial_positive_limit (h : CommonLaw μ) (α β : ℝ) :
    Tendsto (dialPositive α β) atTop (𝓝 (harborPhi α * harborPhi β * obstruction μ)) := by
  obtain ⟨u,v⟩ := dial_components h α β
  rw [show harborPhi α * harborPhi β * obstruction μ =
    harborPhi α * harborPhi β * μ Set.Infinite +
      2 * (harborPhi α * harborPhi β * μ OtherFork) by unfold obstruction; ring]
  exact u.add (v.const_mul 2)

theorem dial_agree (α β : ℝ) :
    Tendsto (fun N => dialRead α β N - dialPositive α β N) atTop (𝓝 0) := by
  obtain ⟨μ,h⟩ := common_law
  simpa only [sub_self] using (dial_read h α β).sub (dial_positive_limit h α β)

end CollatzConjecture.Ceiling.ObservedParentClock
