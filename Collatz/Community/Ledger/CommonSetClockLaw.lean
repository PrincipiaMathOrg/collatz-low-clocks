import Collatz.Community.Ledger.CentralFirstArrival
import Collatz.Community.Ledger.CommonOrbitPower
import Collatz.Community.Ledger.MovingLandingLaw
import Collatz.Community.Ledger.RayAccounting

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
# Meeting clocks and common-set labels decouple on the Gaussian scale

Use the ORDINARY Collatz map F throughout the observations.
On starts 1,...,N, put u=log N, lambda=log(4/3)/2. Measure an ordinary
date in units log(6)/(2 lambda)*sqrt(u/lambda) from 3u/(2 lambda).
Write Phi for the standard normal distribution function.

* noon_limit. Every fixed positive target z, including even ones,
  has visit probability through normalized date a tending to
  b_z Phi(a). Use FirstHitGaussian on a finite set of odd feeders.
  Missing all feeders by the first hit forces a prescribed high
  double of z on a guarded path. Apply UniformOddTargetLimits.
* noon_uniform. For two independent starts, allow normalized date
  a in the first path and b in the second. Ask for a common vertex
  by those dates, and ask ANY question Q about the entire ordinary
  common set, with Q false on the empty set. The probability is
  Phi(a) Phi(b) mu(Q) + o(1), uniformly over Q.
* noon_quarter. At the two centers this gives exactly one quarter
  of every limiting nonempty event, with all pairs in the denominator.

The clock factorization requires neither a density-one hypothesis
nor independence of the Collatz bits past the binary horizon.
The common intersection and its label still refer to the full orbits.
No conclusion that either obstruction vanishes.
-/

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

/-- The true ordinary date of the first visit to an odd set. -/
noncomputable def noonDate (S : Finset ℕ) (x : ℕ) := cedarTime S x + ashDepth S x

lemma noon_base (s : AshSet S) (p : x ∈ S) :
    AshReach S x ∧ noonDate S x = 0 := by
  obtain ⟨v,a⟩ := (ash_date s 0 x).mp ((ash_base (s x p)).mpr p)
  have f : cedarTime S x = 0 := Nat.eq_zero_of_not_pos
    (fun h => (cedar_first v).2 0 h p)
  exact ⟨v,by rw [noonDate,a,f]⟩

lemma noon_step (x : ℕ) : collatzStep^[1+x%2] x = T x := by
  by_cases e : Even x
  · rw [Nat.even_iff.mp e,Nat.add_zero,Function.iterate_one,T,collatzStep,
      ite_eq_left e,ite_eq_left e]
  have v : Odd x := Nat.not_even_iff_odd.mp e
  have b : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right e,T_odd v]
  rw [Nat.odd_iff.mp v,Function.iterate_add_apply,Function.iterate_one,b]
  simp [collatzStep]

lemma noon_wait (s : AshSet S) (p : x ∉ S) (h : collatzStep^[i] x ∈ S) :
    1+x%2 ≤ i := by
  by_contra! r
  have g : i=0 ∨ i=1 := by omega
  rcases g with rfl|rfl
  · exact p h
  have l : ¬ Even x := by rw [Nat.even_iff];omega
  have u := s _ h
  rw [Function.iterate_one,collatzStep,ite_eq_right l,Nat.odd_iff] at u
  rw [Nat.even_iff] at l
  omega

lemma noon_move (s : AshSet S) (p : x ∉ S) (q : AshReach S x) :
    noonDate S x = noonDate S (T x)+(1+x%2) := by
  rw [noonDate,noonDate,cedar_step p q,elm_date s p ((ash_reach_step p).mpr q)]
  omega

lemma noon_first (s : AshSet S) (h : collatzStep^[i] x ∈ S) :
    AshReach S x ∧ noonDate S x ≤ i := by
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    by_cases p : x ∈ S
    · obtain ⟨q,a⟩ := noon_base s p
      exact ⟨q,by omega⟩
    have d := noon_wait s p h
    obtain ⟨a,b⟩ := ih (i-(1+x%2)) (by omega) (x:=T x) (by
      rw [← noon_step,← Function.iterate_add_apply,Nat.sub_add_cancel d]
      exact h)
    have f := (ash_reach_step p).mp a
    exact ⟨f,by rw [noon_move s p f];omega⟩

lemma noon_lands (s : AshSet S) (q : AshReach S x) :
    collatzStep^[noonDate S x] x ∈ S := by
  suffices v : ∀ i x, AshReach S x → noonDate S x = i → collatzStep^[i] x ∈ S from
    v _ x q rfl
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro x h v
    by_cases p : x ∈ S
    · rw [← v,(noon_base s p).2]
      exact p
    have a := noon_move s p h
    rw [← v,a,Function.iterate_add_apply,noon_step]
    exact ih _ (by omega) _ ((ash_reach_step p).mpr h) rfl

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

/-- For N>1 the date t is centered at (3/2)*log(N)/scale and
measured in units log(6)/(2*scale)*sqrt(log(N)/scale). -/
noncomputable def noonPhase (N t : ℕ) :=
  (2*scale*t - 3*Real.log N) * harborRoot (Real.log N) / (Real.log 3 + Real.log 2)

noncomputable def noonTick (N : ℕ) :=
  2*scale * harborRoot (Real.log N) / (Real.log 3 + Real.log 2)

lemma noon_ln : 0 < Real.log 3 + Real.log 2 :=
  add_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

lemma noon_positive (N : ℕ) : 0 ≤ noonTick N :=
  div_nonneg (mul_nonneg (by have := scale_pos;positivity) (Real.sqrt_nonneg _)) noon_ln.le

lemma noon_add (N i j : ℕ) :
    noonPhase N (i+j) = noonPhase N i + j*noonTick N := by
  rw [noonPhase,noonPhase,noonTick,Nat.cast_add]
  ring

lemma noon_mono (N : ℕ) : Monotone (noonPhase N) := by
  intro i j h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [noon_add]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (noon_positive _))

lemma noon_tick : Tendsto noonTick atTop (𝓝 0) := by
  have b : Tendsto (fun N : ℕ => scale / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  unfold noonTick harborRoot
  simpa only [Real.sqrt_zero,mul_zero,zero_div] using
    ((b.sqrt.const_mul (2*scale)).div_const (Real.log 3 + Real.log 2))

lemma noon_shift (B : ℕ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ i j : ℕ, j ≤ i+B → noonPhase N j ≤ noonPhase N i + ε := by
  have q := noon_tick.const_mul (B:ℝ)
  rw [mul_zero] at q
  filter_upwards [q.eventually (gt_mem_nhds e)] with N n
  intro i j l
  exact ((noon_mono N) l).trans (by rw [noon_add];exact add_le_add le_rfl (le_of_lt n))

lemma noon_clock (S : Finset ℕ) (N x : ℕ) :
    harborClock S (Real.log 3/(Real.log 3+Real.log 2))
      (Real.log 2/(Real.log 3+Real.log 2)) N x = noonPhase N (noonDate S (x+1)) := by
  rw [harborClock,harborTime,harborOdd,harborLeft,noonPhase,noonDate,Nat.cast_add]
  have h := noon_ln
  have p := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have q := Real.log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  ring

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

/-- Odd feeders of z below the high ancestor 2^m*z. -/
noncomputable def noonFeed (m z : ℕ) :=
  (range (2^m*z)).filter (fun x => Odd x ∧ reachesTarget z x)

lemma noon_odd (m z : ℕ) : AshSet (noonFeed m z) :=
  fun _ h => (mem_filter.mp h).2.1

lemma noon_even (u : x < 2^m*z) (p : collatzStep^[i] x = z)
    (h : x ∉ noonFeed m z) :
    Even x := by
  by_contra v
  exact h (mem_filter.mpr ⟨mem_range.mpr u,Nat.not_even_iff_odd.mp v,i,p⟩)

lemma noon_chain (u : x < 2^m*z) (p : collatzStep^[i] x = z)
    (h : ∀ j ≤ i, collatzStep^[j] x ∉ noonFeed m z) : x = 2^i*z := by
  induction i generalizing x with
  | zero => simpa using p
  | succ i ih =>
    have e := noon_even u p (h 0 (Nat.zero_le _))
    have g : 2*collatzStep x = x := by
      rw [collatzStep,ite_eq_left e]
      have := Nat.even_iff.mp e
      omega
    rw [Function.iterate_succ_apply] at p
    have r := ih (x:=collatzStep x) (by omega) p (fun j l => by
      rw [← Function.iterate_succ_apply]
      exact h (j+1) (by omega))
    rw [pow_succ',mul_assoc,← r,g]

lemma noon_guard (v : z < 2^m*z) (u : 2^m*z ≤ x) (p : collatzStep^[i] x = z)
    (h : ∀ j ≤ i, collatzStep^[j] x ∉ noonFeed m z) : Guarded (2^m*z-1) (2^m*z) x := by
  induction i generalizing x with
  | zero =>
    change x=z at p
    omega
  | succ i ih =>
    rcases u.eq_or_lt with rfl|a
    · refine ⟨0,rfl,fun j l => ?_⟩
      obtain rfl : j=0 := by omega
      change 2^m*z-1 < 2^m*z
      omega
    rw [Function.iterate_succ_apply] at p
    have b : ∀ j ≤ i, collatzStep^[j] (collatzStep x) ∉ noonFeed m z := by
      intro j l
      rw [← Function.iterate_succ_apply]
      exact h (j+1) (by omega)
    have w : 2^m*z ≤ collatzStep x := by
      by_contra! q
      have g := noon_chain q p b
      have c : i < m := by
        by_contra! f
        have := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) f)
        omega
      have d := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i+1 ≤ m by omega))
      rw [pow_succ',mul_assoc,← g] at d
      have e : x ≤ 2*collatzStep x := by
        rw [collatzStep]
        split
        · rename_i f
          have := Nat.even_iff.mp f
          omega
        omega
      omega
    obtain ⟨t,f,l⟩ := ih w p b
    refine ⟨t+1,by rwa [Function.iterate_succ_apply],?_⟩
    rintro (_|j) r
    · simpa using (show 2^m*z-1 < x by omega)
    rw [Function.iterate_succ_apply]
    exact l _ (by omega)

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

def NoonView (N : ℕ) (α : ℝ) (P : ℕ → Prop) (x : ℕ) :=
  ∃ i : ℕ, P (collatzStep^[i] x) ∧ noonPhase N i ≤ α

def NoonBy (N : ℕ) (α : ℝ) (z x : ℕ) := NoonView N α (· = z) x

lemma noon_seeing (s : AshSet S) (N x : ℕ) (α : ℝ) :
    NoonView N α (· ∈ S) x ↔ AshReach S x ∧ noonPhase N (noonDate S x) ≤ α := by
  constructor
  · rintro ⟨i,p,h⟩
    obtain ⟨v,q⟩ := noon_first s p
    exact ⟨v,((noon_mono N) q).trans h⟩
  rintro ⟨v,q⟩
  exact ⟨_,noon_lands s v,q⟩

lemma noon_view_odd (s : AshSet S)
    (a : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (α : ℝ) :
    Tendsto (fun N => positiveStartsFraction (NoonView N α (· ∈ S)) N)
      atTop (𝓝 (ρ * harborPhi α)) := by
  have b : Real.log 3/(Real.log 3+Real.log 2)+Real.log 2/(Real.log 3+Real.log 2) = 1 :=
    by rw [← add_div,div_self noon_ln.ne']
  refine (harbor_fraction s a b α).congr fun N => ?_
  simp only [harborFraction,harborHits,positiveStartsFraction,filter_filter,noon_clock,
    noon_seeing s]

lemma noon_feed_later (m z : ℕ) :
    ∃ B, ∀ x ∈ noonFeed m z, ∃ i ≤ B, collatzStep^[i] x = z := by
  have a : ∀ᶠ B : ℕ in atTop, ∀ x ∈ noonFeed m z, ∃ i ≤ B, collatzStep^[i] x = z := by
    refine (eventually_all_finset _).mpr ?_
    intro x h
    obtain ⟨i,e⟩ := (mem_filter.mp h).2.2
    exact (eventually_ge_atTop i).mono (fun _ f => ⟨i,f,e⟩)
  exact a.exists

lemma noon_feed_by (e : 0 < ε) (m z : ℕ) (α : ℝ) :
    ∀ᶠ N in atTop, ∀ x, NoonView N (α-ε) (· ∈ noonFeed m z) x → NoonBy N α z x := by
  obtain ⟨B,h⟩ := noon_feed_later m z
  filter_upwards [noon_shift B e] with N g
  rintro x ⟨i,v,u⟩
  obtain ⟨j,l,q⟩ := h _ v
  exact ⟨j+i,by rwa [Function.iterate_add_apply],(g i _ (by omega)).trans
    (by linarith only [u])⟩

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

def NoonException (K x : ℕ) := x < K ∨ Guarded (K-1) K x

lemma noon_previous (v : z < 2^m*z) (p : collatzStep^[i] x = z)
    (u : ¬NoonException (2^m*z) x) :
    ∃ j ≤ i, collatzStep^[j] x ∈ noonFeed m z := by
  by_contra! h
  have b := not_or.mp u
  exact b.2 (noon_guard v (le_of_not_gt b.1) p h)

lemma noon_monotone {Q : ℕ → Prop} (d : ∀ x, P x → Q x) (N : ℕ) :
    positiveStartsFraction P N ≤ positiveStartsFraction Q N := by
  unfold positiveStartsFraction
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  intro x a
  exact mem_filter.mpr ⟨(mem_filter.mp a).1,d _ (mem_filter.mp a).2⟩

lemma noon_union {Q V : ℕ → Prop} (d : ∀ x, P x → ¬Q x → V x) (N : ℕ) :
    positiveStartsFraction P N ≤ positiveStartsFraction Q N + positiveStartsFraction V N := by
  rw [positiveStartsFraction,positiveStartsFraction,positiveStartsFraction,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_add,Nat.cast_le]
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro x a
  obtain ⟨l,p⟩ := mem_filter.mp a
  by_cases q : Q (x+1)
  · exact mem_union_left _ (mem_filter.mpr ⟨l,q⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨l,d _ p q⟩)

lemma noon_rare (e : 0 < ε) (p : 0 < z) :
    ∃ m : ℕ, z < 2^m*z ∧ ∀ᶠ N in atTop,
      positiveStartsFraction (NoonException (2^m*z)) N ≤ ε := by
  obtain ⟨R,h⟩ := guarded_all (ε/2) (half_pos e)
  let m := R+z
  let K := 2^m*z
  have l : R+z < K :=
    Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ p)
  refine ⟨m,by change z < K;omega,?_⟩
  have f : Tendsto (fun N : ℕ => (K:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [f.eventually (gt_mem_nhds (half_pos e)),eventually_gt_atTop 0] with N g n
  refine (noon_union (Q:=fun x => x<K) (V:=Guarded (K-1) K)
    (fun _ a b => Or.resolve_left a b) N).trans ?_
  have u := total_supported N K (fun x => x<K) (fun _ t => t.le)
  have w := h (K-1) (by omega) K (by omega) N
  rw [← total_norm,← total_norm]
  refine (add_le_add ((div_le_div_of_nonneg_right u (Nat.cast_nonneg N)).trans
    (le_of_lt g)) ?_).trans_eq (add_halves ε)
  rw [total_card,div_le_iff₀ (by positivity)]
  exact w

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

lemma noon_lift (d : z < 2^m*z) (p : reachesTarget z x)
    (u : ¬NoonException (2^m*z) x) : AshReach (noonFeed m z) x := by
  obtain ⟨i,r⟩ := p
  obtain ⟨j,_,v⟩ := noon_previous d r u
  exact (noon_first (noon_odd m z) v).1

lemma noon_project (p : AshReach (noonFeed m z) x) : reachesTarget z x := by
  have v := noon_lands (noon_odd m z) p
  exact follows ⟨_,rfl⟩ (mem_filter.mp v).2.2

lemma noon_seen_lift (d : z < 2^m*z) (p : NoonBy N α z x)
    (u : ¬NoonException (2^m*z) x) : NoonView N α (· ∈ noonFeed m z) x := by
  obtain ⟨i,r,b⟩ := p
  obtain ⟨j,l,v⟩ := noon_previous d r u
  exact ⟨j,v,((noon_mono N) l).trans b⟩

noncomputable def noonShare (z : ℕ) (α : ℝ) (N : ℕ) :=
  positiveStartsFraction (NoonBy N α z) N

/-- Sandwich with one fixed odd set of feeders. The error concerns
initial height and is paid uniformly over the allowed dates. -/
theorem noon_band (p : 0 < z) (q : DensityList f) (e : 0 < ε) (α : ℝ) :
    ∃ (ρ : ℝ) (g : ℝ → ℕ → ℝ), ρ ≤ f z ∧ f z ≤ ρ + ε ∧
      (∀ a, Tendsto (g a) atTop (𝓝 (ρ * harborPhi a))) ∧
      ∀ᶠ N in atTop, g (α-ε) N ≤ noonShare z α N ∧ noonShare z α N ≤ ε + g α N := by
  obtain ⟨m,d,h⟩ := noon_rare e p
  let S := noonFeed m z
  obtain ⟨ρ,a,_⟩ := harmonic_law (noon_odd m z)
  have w : Tendsto (positiveStartsFraction (reachesTarget z)) atTop (𝓝 (f z)) := q z
  refine ⟨ρ,fun t N => positiveStartsFraction (NoonView N t (· ∈ S)) N,
    le_of_tendsto_of_tendsto' a w (noon_monotone (fun _ => noon_project)),?_,
    noon_view_odd (noon_odd m z) a,?_⟩
  · apply le_of_tendsto_of_tendsto w (a.add_const ε)
    filter_upwards [h] with N l
    exact (noon_union (fun _ r u => noon_lift d r u) N).trans
      ((add_le_add l le_rfl).trans_eq (add_comm ..))
  filter_upwards [h,noon_feed_by e m z α] with N l b
  exact ⟨noon_monotone b N,(noon_union (fun _ r u => noon_seen_lift d r u) N).trans
    (add_le_add l le_rfl)⟩

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

lemma noon_phi_nonneg (α : ℝ) : 0 ≤ harborPhi α := ENNReal.toReal_nonneg

lemma noon_phi_le (α : ℝ) : harborPhi α ≤ 1 := by
  unfold harborPhi
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by
    rw [ENNReal.ofReal_one]
    exact MeasureTheory.prob_le_one)

lemma noon_lower (X α : ℝ) :
    Tendsto (fun u : ℝ => (X-u)*harborPhi (α-u)) (𝓝[>] 0) (𝓝 (X*harborPhi α)) := by
  have g : ContinuousAt (fun u : ℝ => (X-u)*harborPhi (α-u)) 0 :=
    (continuousAt_const.sub continuousAt_id).mul
      ((coast_density (α-0)).continuousAt.comp (continuousAt_const.sub continuousAt_id))
  simpa only [sub_zero] using (g.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))

/-- At the ordinary clock, every fixed positive target has the same
normalized date distribution. The total mass equals its visit density. -/
theorem noon_limit (q : DensityList f) (p : 0 < z) (α : ℝ) :
    Tendsto (noonShare z α) atTop (𝓝 (f z * harborPhi α)) := by
  rw [tendsto_order]
  constructor
  · intro l b
    have h : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
    obtain ⟨ε,e,r⟩ := (h.and
      ((noon_lower (f z) α).eventually (lt_mem_nhds b))).exists
    obtain ⟨ρ,g,_,v,t,u⟩ := noon_band p q (show 0 < ε from e) α
    have d : l < ρ * harborPhi (α-ε) :=
      lt_of_lt_of_le r (mul_le_mul_of_nonneg_right (by linarith only [v]) (noon_phi_nonneg _))
    filter_upwards [u,(t _).eventually (lt_mem_nhds d)] with N h a
    exact lt_of_lt_of_le a h.1
  intro l b
  let ε := (l-f z*harborPhi α)/2
  obtain ⟨ρ,g,v,_,t,u⟩ := noon_band p q (show 0 < ε by unfold ε;linarith) α
  have d : ε + ρ * harborPhi α < l := by
    unfold ε
    linarith only [b,mul_le_mul_of_nonneg_right v (noon_phi_nonneg α)]
  filter_upwards [u,((t _).const_add ε).eventually (gt_mem_nhds d)] with N h a
  exact lt_of_le_of_lt h.2 a

theorem noon_median (q : DensityList f) (p : 0 < z) :
    Tendsto (noonShare z 0) atTop (𝓝 (f z/2)) := by
  simpa only [harbor_half,mul_one_div] using noon_limit q p 0

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

/-- A fixed target cannot be arbitrarily far ahead of points
lying on both this particular orbit and a path to the target. -/
def NoonNear (z B : ℕ) (s : Set ℕ) :=
  ∀ w ∈ s, reachesTarget z w → ∃ j ≤ B, collatzStep^[j] w = z

lemma noon_near (x y z : ℕ) :
    ∀ᶠ B in atTop, NoonNear z B (Common x y) := by
  by_cases b : Bounded x
  · obtain ⟨H,d⟩ := b
    have t : ∀ᶠ B : ℕ in atTop, ∀ w ∈ range (H+1), reachesTarget z w →
        ∃ j ≤ B, collatzStep^[j] w = z := by
      refine (eventually_all_finset _).mpr ?_
      intro w _
      by_cases a : reachesTarget z w
      · obtain ⟨j,q⟩ := a
        exact (eventually_ge_atTop j).mono (fun _ f _ => ⟨j,f,q⟩)
      exact Eventually.of_forall fun _ p => (a p).elim
    filter_upwards [t] with B l
    intro w h v
    obtain ⟨i,rfl⟩ := h.1
    exact l _ (mem_range.mpr (Nat.lt_succ_of_le (d i))) v
  by_cases p : reachesTarget z x
  · obtain ⟨t,rfl⟩ := p
    filter_upwards [eventually_ge_atTop t] with B l
    intro w h v
    obtain ⟨i,rfl⟩ := h.1
    obtain ⟨j,a⟩ := v
    refine ⟨j,?_,a⟩
    rw [← Function.iterate_add_apply] at a
    by_contra! r
    exact clock_strict ordinary_clock b (show t < j+i by omega) a.symm
  exact Eventually.of_forall fun _ _ h v => (p (follows h.1 v)).elim

variable {μ : (Set ℕ → Prop) → ℝ}

/-- The uniform community law upgrades any eventually valid
property of each realized common orbit to a common finite allowance. -/
lemma noon_tight (h : CommonLaw μ) {Q : ℕ → Set ℕ → Prop}
    (a : ∀ x y, ∀ᶠ B in atTop, Q B (Common x y)) (e : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ N in atTop,
      mean N (fun s => flag (¬ Q B s)) ≤ ε := by
  obtain ⟨M,p⟩ := h (ε/2) (half_pos e)
  have f : ∀ᶠ B : ℕ in atTop, ∀ t ∈ square M, Q B (Common t.1 t.2) :=
    (eventually_all_finset _).mpr (fun t _ => a t.1 t.2)
  filter_upwards [f] with B l
  let V := fun s => ¬ Q B s
  have v : observation M V = 0 := by
    rw [← mean_event,mean,sum_eq_zero,zero_div]
    exact fun t r => flag_no (not_not.mpr (l t r))
  have b := p M le_rfl V
  rw [v] at b
  filter_upwards [eventually_ge_atTop M] with N n
  rw [mean_event]
  change observation N V ≤ ε
  linarith only [(abs_le.mp b).1,(abs_le.mp (p N n V)).2]

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

/-- The two paths have their own clocks. A meeting need not be
synchronous. The label is computed on the true intersection. -/
def NoonMeet (N : ℕ) (α β : ℝ) (x y : ℕ) :=
  ∃ w, NoonBy N α w x ∧ NoonBy N β w y

noncomputable def noonMass (α β : ℝ) (Q : Set ℕ → Prop) (N : ℕ) :=
  pairFraction (fun x y => NoonMeet N α β x y ∧ Q (Common x y)) N

lemma noon_reach (a : NoonBy N α z x) : reachesTarget z x := by
  obtain ⟨i,f,_⟩ := a
  exact ⟨i,f⟩

lemma noon_pairs {A B : ℕ → ℕ → Prop} (d : ∀ x y, A x y → B x y) (N : ℕ) :
    pairFraction A N ≤ pairFraction B N := by
  unfold pairFraction
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ =>
    noon_monotone (d (i+1)) N)) (Nat.cast_nonneg _)

lemma noon_pair_lower (N z : ℕ) (α β : ℝ) :
    noonShare z α N * noonShare z β N ≤ noonMass α β (fun s => z ∈ s) N := by
  rw [noonShare,noonShare,← pairFraction_rect]
  exact noon_pairs (fun _ _ h => ⟨⟨z,h⟩,noon_reach h.1,noon_reach h.2⟩) N

lemma noon_catch (b : ∀ i j : ℕ, j ≤ i+K → noonPhase N j ≤ noonPhase N i + ε)
    (a : NoonBy N α u x) (g : reachesTarget z x)
    (p : reachesTarget z u → ∃ j ≤ K, collatzStep^[j] u = z) :
    NoonBy N (α+ε) z x := by
  obtain ⟨i,v,w⟩ := a
  obtain ⟨t,l⟩ := g
  rcases le_total t i with e|e
  · exact ⟨t,l,(b i t (by omega)).trans (by linarith only [w])⟩
  have q : reachesTarget z u := ⟨t-i,by
    rw [← v,← Function.iterate_add_apply,Nat.sub_add_cancel e,l]⟩
  obtain ⟨j,r,h⟩ := p q
  exact ⟨j+i,by rwa [Function.iterate_add_apply,v],(b i _ (by omega)).trans
    (by linarith only [w])⟩

lemma noon_pair_upper (α β : ℝ) (z : ℕ) (e : 0 < ε) :
    ∀ᶠ N in atTop, noonMass α β (fun s => z ∈ s) N ≤
      noonShare z (α+ε) N * noonShare z (β+ε) N + ε := by
  obtain ⟨μ,h⟩ := common_law
  obtain ⟨K,d⟩ := (noon_tight h (Q:=NoonNear z) (fun x y => noon_near x y z) e).exists
  filter_upwards [d,noon_shift K e] with N u v
  rw [mean_event,observation] at u
  rw [noonShare,noonShare,← pairFraction_rect]
  refine le_trans ?_ (add_le_add le_rfl u)
  apply pairFraction_le_add_of_or
  rintro x y ⟨⟨w,a,b⟩,r,s⟩
  by_cases f : NoonNear z K (Common x y)
  · have l := f w ⟨noon_reach a,noon_reach b⟩
    exact Or.inl ⟨noon_catch v a r l,noon_catch v b s l⟩
  exact Or.inr f

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

lemma noon_not_zero (x i : ℕ) : 0 < collatzStep^[i] (x+1) := by
  induction i with
  | zero => exact Nat.succ_pos _
  | succ i ih =>
    rw [Function.iterate_succ_apply',collatzStep]
    split
    · rename_i h
      have := Nat.even_iff.mp h
      omega
    omega

lemma noon_none (N : ℕ) (u : ∀ x, P x → reachesTarget 0 x) :
    positiveStartsFraction P N = 0 := by
  have v : ∀ x, ¬ P (x+1) := by
    intro x h
    obtain ⟨i,p⟩ := u _ h
    exact (noon_not_zero x i).ne' p
  simp [positiveStartsFraction,v]

lemma noon_all (q : DensityList f) (z : ℕ) (α : ℝ) :
    Tendsto (noonShare z α) atTop (𝓝 (f z * harborPhi α)) := by
  rcases Nat.eq_zero_or_pos z with rfl|p
  · have a : f 0 = 0 := tendsto_nhds_unique (q 0)
      (tendsto_const_nhds.congr (fun N => (noon_none N (P:=reachesTarget 0)
        (fun _ h => h)).symm))
    rw [a,zero_mul]
    exact tendsto_const_nhds.congr fun N =>
      (noon_none N (P:=NoonBy N α 0) (fun _ => noon_reach)).symm
  exact noon_limit q p α

lemma noon_from_right (X α β : ℝ) :
    Tendsto (fun u : ℝ => X*harborPhi (α+u)*(X*harborPhi (β+u))+u) (𝓝[>] 0)
      (𝓝 (X*harborPhi α*(X*harborPhi β))) := by
  have a : Continuous harborPhi := continuous_iff_continuousAt.mpr
    fun t => (coast_density t).continuousAt
  have b : Continuous (fun u : ℝ => X*harborPhi (α+u)*(X*harborPhi (β+u))+u) :=
    (((a.comp (continuous_const.add continuous_id)).const_mul X).mul
      ((a.comp (continuous_const.add continuous_id)).const_mul X)).add continuous_id
  simpa only [add_zero] using ((b.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))

/-- The probability of a meeting by the two clocks, among pairs
whose full intersection contains z. The denominator is N squared. -/
theorem noon_cylinder (q : DensityList f) (z : ℕ) (α β : ℝ) :
    Tendsto (noonMass α β (fun s => z ∈ s)) atTop
      (𝓝 (f z * harborPhi α * (f z * harborPhi β))) := by
  rw [tendsto_order]
  constructor
  · intro l b
    filter_upwards [((noon_all q z α).mul (noon_all q z β)).eventually
      (lt_mem_nhds b)] with N h
    exact lt_of_lt_of_le h (noon_pair_lower N z α β)
  intro l b
  have h : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨ε,e,r⟩ := (h.and ((noon_from_right (f z) α β).eventually (gt_mem_nhds b))).exists
  have d := ((noon_all q z (α+ε)).mul (noon_all q z (β+ε))).add_const ε
  filter_upwards [noon_pair_upper α β z e,d.eventually (gt_mem_nhds r)] with N u v
  exact lt_of_le_of_lt u v

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

noncomputable def noonGap (α β : ℝ) (Q : Set ℕ → Prop) (N : ℕ) :=
  noonMass α β Q N - harborPhi α * harborPhi β * observation N Q

noncomputable def noonWeight (N : ℕ) (α β : ℝ) (x y : ℕ) :=
  flag (NoonMeet N α β x y) - harborPhi α * harborPhi β

lemma noon_weight (N x y : ℕ) (α β : ℝ) :
    |noonWeight N α β x y| ≤ 1 := by
  obtain ⟨u,v⟩ := flag_bounds (NoonMeet N α β x y)
  have l := mul_nonneg (noon_phi_nonneg α) (noon_phi_nonneg β)
  have h := (mul_le_of_le_one_left (noon_phi_nonneg β) (noon_phi_le α)).trans (noon_phi_le β)
  rw [noonWeight,abs_le]
  constructor <;> linarith only [u,v,l,h]

lemma noon_square (P : ℕ → ℕ → Prop) (N : ℕ) :
    pairFraction P N = (∑ p ∈ square N, flag (P p.1 p.2))/(N:ℝ)^2 := by
  have d : Icc 1 N = Ico 1 (N+1) := by
    ext x
    simp only [mem_Icc,mem_Ico]
    omega
  rw [pair_sum,square,sum_product,sum_product,d]
  simp only [sum_Ico_eq_sum_range,Nat.add_sub_cancel,add_comm 1]
  rfl

lemma noon_sum (α β : ℝ) (Q : Set ℕ → Prop) (N : ℕ) :
    noonGap α β Q N =
      (∑ p ∈ square N, noonWeight N α β p.1 p.2 * flag (Q (Common p.1 p.2)))/(N:ℝ)^2 := by
  rw [noonGap,noonMass,observation,noon_square,noon_square,← mul_div_assoc,
    ← sub_div,mul_sum,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  by_cases h : Q (Common p.1 p.2)
  · simp only [h,and_true,flag_yes True.intro,mul_one,noonWeight]
  simp only [h,and_false,flag_no (id : ¬ False),mul_zero,sub_zero]

lemma noon_single (α β : ℝ) (z : ℕ) :
    Tendsto (noonGap α β (fun s => z ∈ s)) atTop (𝓝 0) := by
  obtain ⟨f,q⟩ := density_list
  have v := ((q z).pow 2).const_mul (harborPhi α * harborPhi β)
  have a := (noon_cylinder q z α β).sub v
  rw [show f z * harborPhi α * (f z * harborPhi β) -
    harborPhi α * harborPhi β * f z ^ 2 = 0 by ring] at a
  exact a.congr fun N => by rw [noonGap,← mean_event,mean_visit,densitiesAt]

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

def NoonCell (S V : Finset ℕ) (s : Set ℕ) :=
  (∀ a ∈ S, a ∈ s) ∧ (∀ b ∈ V, b ∉ s)

lemma noon_first_label (p : S.Nonempty) (h : ∀ a ∈ S, reachesTarget a x) :
    ∃ z ∈ S, ∀ a ∈ S, reachesTarget a z := by
  obtain ⟨z,v⟩ := p
  obtain ⟨t,q⟩ := h z v
  have b : ∃ i : ℕ, collatzStep^[i] x ∈ S := ⟨t,q.symm ▸ v⟩
  refine ⟨_,Nat.find_spec b,?_⟩
  intro u m
  obtain ⟨i,rfl⟩ := h u m
  exact ⟨i-Nat.find b,by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (Nat.find_min' b m)]⟩

lemma noon_all_cell (α β : ℝ) (p : S.Nonempty) :
    Tendsto (noonGap α β (NoonCell S ∅)) atTop (𝓝 0) := by
  by_cases a : ∃ x, ∀ z ∈ S, reachesTarget z x
  · obtain ⟨x,h⟩ := a
    obtain ⟨z,v,q⟩ := noon_first_label p h
    refine (noon_single α β z).congr fun N => ?_
    rw [noon_sum,noon_sum]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    have e : NoonCell S ∅ (Common r.1 r.2) ↔ z ∈ Common r.1 r.2 :=
      ⟨fun u => u.1 _ v,fun u => ⟨fun i l => common_forward u (q i l),by simp⟩⟩
    rw [e]
  refine tendsto_const_nhds.congr fun N => ?_
  rw [noon_sum,sum_eq_zero,zero_div]
  intro r _
  have g : ¬NoonCell S ∅ (Common r.1 r.2) :=
    fun h => a ⟨r.1,fun i l => (h.1 i l).1⟩
  rw [flag_no g,mul_zero]

lemma noon_cell_split (S V : Finset ℕ) (z : ℕ) (s : Set ℕ) :
    flag (NoonCell S (insert z V) s) =
      flag (NoonCell S V s) - flag (NoonCell (insert z S) V s) := by
  by_cases h : z ∈ s
  · have u : ¬ NoonCell S (insert z V) s := fun r => r.2 _ (mem_insert_self ..) h
    have v : NoonCell (insert z S) V s ↔ NoonCell S V s := by simp [NoonCell,h]
    rw [flag_no u,v,sub_self]
  have u : ¬ NoonCell (insert z S) V s := fun r => h (r.1 _ (mem_insert_self ..))
  have v : NoonCell S (insert z V) s ↔ NoonCell S V s := by simp [NoonCell,h]
  rw [flag_no u,v,sub_zero]

theorem noon_cell (α β : ℝ) (p : S.Nonempty) (V : Finset ℕ) :
    Tendsto (noonGap α β (NoonCell S V)) atTop (𝓝 0) := by
  induction V using Finset.induction_on generalizing S with
  | empty => exact noon_all_cell α β p
  | @insert z V _ ih =>
    have d := (ih p).sub (ih (S:=insert z S) (insert_nonempty ..))
    rw [sub_zero] at d
    refine d.congr fun N => ?_
    simp only [noon_sum,noon_cell_split,mul_sub,sum_sub_distrib,sub_div]

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

noncomputable def noonSlice (K : ℕ) (s : Set ℕ) := (range K).filter (· ∈ s)

def noonGrow (S : Finset ℕ) := {z | ∃ u ∈ S, reachesTarget z u}

def noonSets (K : ℕ) := (range K).powerset.erase ∅

lemma noon_grow_empty : noonGrow ∅ = ∅ := by ext; simp [noonGrow]

lemma noon_grows (x y : ℕ) :
    ∀ᶠ K in atTop, noonGrow (noonSlice K (Common x y)) = Common x y := by
  by_cases a : (Common x y).Nonempty
  · obtain ⟨z,p,u⟩ := first_common a
    filter_upwards [eventually_gt_atTop z] with K l
    apply Set.Subset.antisymm
    · rintro w ⟨i,r,h⟩
      exact common_forward (mem_filter.mp r).2 h
    exact fun w h => ⟨z,mem_filter.mpr ⟨mem_range.mpr l,p⟩,u _ h⟩
  have b : Common x y = ∅ := Set.not_nonempty_iff_eq_empty.mp a
  exact Eventually.of_forall fun _ => by simp [b,noonSlice,noon_grow_empty]

lemma noon_slice (h : S ⊆ range K) (s : Set ℕ) :
    NoonCell S (range K \ S) s ↔ S = noonSlice K s := by
  constructor
  · intro p
    apply Finset.Subset.antisymm
    · exact fun a r => mem_filter.mpr ⟨h r,p.1 _ r⟩
    intro b m
    by_contra v
    exact p.2 b (mem_sdiff.mpr ⟨(mem_filter.mp m).1,v⟩) (mem_filter.mp m).2
  rintro rfl
  refine ⟨fun _ r => (mem_filter.mp r).2,?_⟩
  intro b r v
  obtain ⟨a,d⟩ := mem_sdiff.mp r
  exact d (mem_filter.mpr ⟨a,v⟩)

lemma noon_partition (K : ℕ) (s : Set ℕ) (A : Finset ℕ → Prop) (a : ¬A ∅) :
    flag (A (noonSlice K s)) = ∑ S ∈ noonSets K,
      flag (A S) * flag (NoonCell S (range K \ S) s) := by
  rw [sum_eq_single (noonSlice K s)]
  · rw [noon_slice (S:=noonSlice K s) (filter_subset _ _) s,flag_yes rfl,mul_one]
  · intro S h q
    rw [noon_slice (mem_powerset.mp (mem_erase.mp h).2),flag_no q,mul_zero]
  intro d
  have b : noonSlice K s = ∅ := by
    by_contra v
    exact d (mem_erase.mpr ⟨v,mem_powerset.mpr (filter_subset ..)⟩)
  rw [b,flag_no a,zero_mul]

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

noncomputable def noonVariation (α β : ℝ) (K N : ℕ) :=
  ∑ S ∈ noonSets K, |noonGap α β (NoonCell S (range K \ S)) N|

lemma noon_variation (α β : ℝ) (K : ℕ) :
    Tendsto (noonVariation α β K) atTop (𝓝 0) := by
  have v : ∀ S ∈ noonSets K, Tendsto (fun N =>
      |noonGap α β (NoonCell S (range K \ S)) N|) atTop (𝓝 0) := by
    intro S h
    have q : S.Nonempty := nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
    simpa only [abs_zero] using (noon_cell α β q (range K \ S)).abs
  unfold noonVariation
  simpa only [sum_const_zero] using (tendsto_finsetSum
    (f:=fun S N => |noonGap α β (NoonCell S (range K \ S)) N|) (a:=fun _ => (0:ℝ))
    (noonSets K) v)

lemma noon_expansion (K N : ℕ) (α β : ℝ) (A : Finset ℕ → Prop) (a : ¬A ∅) :
    noonGap α β (fun s => A (noonSlice K s)) N =
      ∑ S ∈ noonSets K, flag (A S) * noonGap α β (NoonCell S (range K \ S)) N := by
  simp only [noon_sum,noon_partition K _ A a,mul_sum,← mul_div_assoc,← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  exact sum_congr rfl fun _ _ => mul_left_comm .. 

lemma noon_variation_bound (K N : ℕ) (α β : ℝ) (A : Finset ℕ → Prop) (a : ¬A ∅) :
    |noonGap α β (fun s => A (noonSlice K s)) N| ≤ noonVariation α β K N := by
  rw [noon_expansion K N α β A a]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro S _
  rw [abs_mul,abs_of_nonneg (flag_bounds _).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (flag_bounds _).2

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

lemma noon_truncate (K N : ℕ) (α β : ℝ) (Q : Set ℕ → Prop) :
    |noonGap α β Q N - noonGap α β (fun s => Q (noonGrow (noonSlice K s))) N| ≤
      mean N (fun s => flag (noonGrow (noonSlice K s) ≠ s)) := by
  rw [noon_sum,noon_sum,mean,← sub_div,← sum_sub_distrib,
    abs_div,abs_of_nonneg (sq_nonneg (N:ℝ))]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum ?_)) (sq_nonneg _)
  intro p _
  let s := Common p.1 p.2
  by_cases a : noonGrow (noonSlice K s) = s
  · have u := show noonGrow (noonSlice K (Common p.1 p.2)) = Common p.1 p.2 from a
    rw [u,sub_self,abs_zero]
    exact (flag_bounds _).1
  rw [flag_yes a,← mul_sub,abs_mul]
  have v : |flag (Q s) - flag (Q (noonGrow (noonSlice K s)))| ≤ 1 := by
    obtain ⟨l,r⟩ := flag_bounds (Q s)
    obtain ⟨b,t⟩ := flag_bounds (Q (noonGrow (noonSlice K s)))
    rw [abs_le]
    constructor <;> linarith only [l,r,b,t]
  exact (mul_le_of_le_one_left (abs_nonneg _) (noon_weight ..)).trans v

variable {μ : (Set ℕ → Prop) → ℝ}

theorem noon_independent (α β : ℝ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ Q : Set ℕ → Prop, ¬Q ∅ → |noonGap α β Q N| ≤ ε := by
  obtain ⟨μ,h⟩ := common_law
  obtain ⟨K,b⟩ := (noon_tight h (Q:=fun K s => noonGrow (noonSlice K s) = s)
    noon_grows (half_pos e)).exists
  filter_upwards [b,(noon_variation α β K).eventually (gt_mem_nhds (half_pos e))]
    with N l r
  intro Q q
  let A := fun S => Q (noonGrow S)
  have f : ¬A ∅ := by simpa only [A,noon_grow_empty] using q
  have t := (noon_truncate K N α β Q).trans l
  have v := (noon_variation_bound K N α β A f).trans (le_of_lt r)
  have g := (abs_sub_abs_le_abs_sub _ _).trans t
  unfold A at v
  linarith only [v,g]

end CollatzConjecture.Ceiling.CommonSetClockLaw

namespace CollatzConjecture.Ceiling.CommonSetClockLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower HarmonicLevels HarmonicResidues HarmonicClockLaw FirstHitGaussian
open CentralFirstArrival (coast_density)
open FourthLevelFlux (scale scale_pos)
open RayAccounting (clock_strict ordinary_clock)
open MovingLanding (total_norm total_card total_supported)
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

/-- The two Gaussian factors multiply the entire nonempty
common-set law, with a uniform error over its events. -/
theorem noon_uniform (h : CommonLaw μ) (α β : ℝ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ Q : Set ℕ → Prop, ¬Q ∅ →
      |noonMass α β Q N - harborPhi α * harborPhi β * μ Q| ≤ ε := by
  obtain ⟨M,p⟩ := h (ε/2) (half_pos e)
  filter_upwards [eventually_ge_atTop M,noon_independent α β (half_pos e)] with N l a
  intro Q q
  have b : |harborPhi α * harborPhi β| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (noon_phi_nonneg _) (noon_phi_nonneg _))]
    exact (mul_le_of_le_one_left (noon_phi_nonneg β) (noon_phi_le α)).trans (noon_phi_le β)
  refine (abs_sub_le _ (harborPhi α * harborPhi β * observation N Q) _).trans ?_
  refine (add_le_add (a Q q) ?_).trans_eq (add_halves ε)
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) b).trans (p N l Q)

theorem noon_factor (h : CommonLaw μ) (α β : ℝ) {Q : Set ℕ → Prop} (q : ¬Q ∅) :
    Tendsto (noonMass α β Q) atTop (𝓝 (harborPhi α * harborPhi β * μ Q)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [noon_uniform h α β (half_pos e)] with N v
  rw [Real.dist_eq]
  exact (v Q q).trans_lt (half_lt_self e)

theorem noon_quarter (h : CommonLaw μ) {Q : Set ℕ → Prop} (q : ¬Q ∅) :
    Tendsto (noonMass 0 0 Q) atTop (𝓝 (μ Q/4)) := by
  have g := noon_factor h 0 0 q
  rwa [harbor_half,show (1:ℝ)/2*(1/2)*μ Q = μ Q/4 by ring] at g

end CollatzConjecture.Ceiling.CommonSetClockLaw
