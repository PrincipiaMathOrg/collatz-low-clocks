import Collatz.Community.Ledger.SharedArrowThreshold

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
# Exact recording depth from a single ordinary interval

Pool the first n ordinary arrows before hitting 8 from each
integer in [N,2N). Reuse those arrows freely. Count the starts
connected to 8, with arbitrary length in this finite graph.

* onyx_returns. For any fixed target and 16*2^n >= 2N,
  allowing only sources below 2N after date n loses o(N)
  true visits, uniformly in n. Use the community timed fall
  estimate and an eventual bound on continuations from a finite set.
* onyx_clock. The marked fraction is uniformly within o(1) of
  0 for 2N > 16*2^n, b(32) for 5*2^n < 2N <= 16*2^n and
  b(8) for 2N <= 5*2^n. No dyadic restriction on N.
* onyx_sharp. For every sufficiently large fixed K, then
  all sufficiently large N depending on K, for every n, the
  marked count c satisfies K*(N-c)^2 < c^2 iff 2N <= 5*2^n
  and Collatz holds. No claim that such large tests pass.
* onyx_scan. The finite count is executable. A shortest walk
  to 8 uses at most the number of sources, even with other cycles.
* onyx_integer. It suffices to use N=5*2^m and n=m+1.
  The quantifiers still require arbitrarily large successes.

Uses the project's ordinary predecessor densities, Mazur positivity,
timed descent and the entry restrictions of SharedArrowThreshold.
-/

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

/-- Use n ordinary arrows per start on exactly one octave. -/
def OnyxArrow (N n z : ℕ) :=
  ∃ x ∈ Ico N (2*N), ∃ i < n, collatzStep^[i] x = z ∧ ∀ j ≤ i, collatzStep^[j] x ≠ 8

def OnyxRead (N n z x : ℕ) :=
  ∃ i, collatzStep^[i] x = z ∧ ∀ j < i, j < n ∨ collatzStep^[j] x < 2*N

lemma onyx_low (g : TimedFall h L k x) (q : 2^h ≤ H) (u : x ≤ H) :
    ∃ j ≤ 2*(k+1), Low H (2^h) (collatzStep^[j] x) := by
  obtain ⟨t,_,e,b⟩ := g
  rcases le_or_gt t (k+1) with r|r
  · obtain ⟨i,s,w⟩ := visible_clock x t
    exact ⟨i,by omega,_,e.le,by rw [w]; exact Inside.refl (e.le.trans q)⟩
  obtain ⟨i,s,w⟩ := visible_clock x (k+1)
  refine ⟨i,s,T^[t] x,e.le,?_⟩
  rw [w]
  suffices ∀ j ≥ k+1, j ≤ t → Inside H (T^[k+1] x) (T^[j] x) from this t r.le le_rfl
  intro j a
  induction j, a using Nat.le_induction with
  | base =>
    have v := b (k+1) (by omega) r.le
    exact fun _ => Inside.refl (by omega)
  | succ j m ih =>
    intro d
    have z := ih (by omega)
    have v := b _ (show k < j+1 by omega) d
    rw [Function.iterate_succ_apply' T j] at v ⊢
    exact z.trans (inside_step_of_peak (inside_end z) (v.trans u))

lemma onyx_read (u : x < 2*N) (q : 2^h < 2*N) (v : 2*(k+1) ≤ n)
    (b : ∀ a ≤ 2^h, reachesTarget z a → Inside (2*N-1) a z)
    (d : TimedFall h L k x) (p : reachesTarget z x) : OnyxRead N n z x := by
  obtain ⟨i,g,l⟩ := onyx_low d (show 2^h ≤ 2*N-1 by omega) (by omega)
  obtain ⟨j,e⟩ := p
  rcases le_or_gt j i with a|a
  · exact ⟨j,e,fun k r => Or.inl (by omega)⟩
  obtain ⟨m,f,r⟩ := low_hit l b (topaz_later e a.le)
  refine ⟨m+i,by rw [Function.iterate_add_apply,f],?_⟩
  intro j w
  rcases lt_or_ge j i with y|y
  · exact Or.inl (by omega)
  have o := r (j-i) (by omega)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel y] at o
  exact Or.inr (by omega)

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma onyx_halves (a : 4 < z) (b : z ≠ 8) (l : z < 2*N)
    (p : 2*N ≤ z*2^n) : OnyxArrow N n z := by
  by_cases v : n = 0
  · rw [v,pow_zero,mul_one] at p
    omega
  have g : N ≤ 2^(n-1)*z := by
    rw [show n=n-1+1 by omega,pow_succ',mul_comm z, mul_assoc] at p
    omega
  have h : ∃ j : ℕ, N ≤ 2^j*z := ⟨_,g⟩
  let i := Nat.find h
  have u : i ≤ n-1 := Nat.find_min' h g
  have w : 2^i*z < 2*N := by
    by_cases q : i=0
    · simpa only [q,pow_zero,one_mul] using l
    have d : 2^(i-1)*z < N := lt_of_not_ge (Nat.find_min h (show i-1 < i by omega))
    rw [show i=i-1+1 by omega,pow_succ',mul_assoc]
    omega
  exact ⟨_,mem_Ico.mpr ⟨Nat.find_spec h,w⟩,i,by omega,topaz_halves z a b i⟩

lemma onyx_source (a : OnyxArrow N n z) : 2*N ≤ z*2^n := by
  obtain ⟨x,h,i,u,rfl,_⟩ := a
  have g : x ≤ 2^i * collatzStep^[i] x := by
    clear * - x i
    induction i generalizing x with
    | zero => simp
    | succ i e =>
      have a : x ≤ 2*collatzStep x := by
        rw [collatzStep]
        split
        · rename_i f
          have := Nat.even_iff.mp f
          omega
        omega
      rw [pow_succ',mul_assoc,Function.iterate_succ_apply]
      exact a.trans (Nat.mul_le_mul_left _ (e _))
  have b := Nat.mul_le_mul_left 2 ((mem_Ico.mp h).1.trans g)
  rw [← mul_assoc,← pow_succ',mul_comm ((2:ℕ)^(i+1))] at b
  exact b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+1 ≤ n)))

lemma onyx_path (v : x ∈ Ico N (2*N)) (b : i < j)
    (p : i < n ∨ collatzStep^[i] x < 2*N) (d : ∀ a < j, collatzStep^[a] x ≠ 8)
    (u : 4 < collatzStep^[i] x) (q : 2*N ≤ collatzStep^[i] x*2^n) :
    OnyxArrow N n (collatzStep^[i] x) := by
  rcases p with s|s
  · exact ⟨x,v,i,s,rfl,fun _ e => d _ (e.trans_lt b)⟩
  exact onyx_halves u (d i b) s q

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma onyx_mid (u : x ∈ Ico N (2*N)) (l : 16 < N) (q : 2*N ≤ 16*2^n)
    (b : OnyxRead N n 32 x) :
    quartzEnd (topazRank (OnyxArrow N n)) x = 8 := by
  obtain ⟨i,w,a⟩ := b
  have v := mem_Ico.mp u
  have s (j : ℕ) (g : j ≤ i) := topaz_low (topaz_later w g)
  have f := s i le_rfl
  refine (topaz_accept _ _).mpr ⟨2+i,by rw [Function.iterate_add_apply,w];decide,?_⟩
  intro j c
  rcases lt_or_ge j i with g|g
  · have m := s j g.le
    exact onyx_path u g (a j g) (fun d y => by have := s d y.le;omega) (by omega)
      (q.trans (Nat.mul_le_mul_right _ m))
  rcases g.eq_or_lt with rfl|e
  · rw [w]
    exact onyx_halves (by decide) (by decide) (by omega) (by omega)
  rw [show j=1+i by omega,Function.iterate_add_apply,w,show collatzStep^[1] 32=16 by decide]
  exact onyx_halves (by decide) (by decide) (by omega) q

lemma onyx_all (u : x ∈ Ico N (2*N)) (q : 2*N ≤ 5*2^n)
    (v : ¬ reachesTarget 3 x) (b : OnyxRead N n 8 x) :
    quartzEnd (topazRank (OnyxArrow N n)) x = 8 := by
  obtain ⟨i,w,a⟩ := b
  have r : ∃ j, collatzStep^[j] x = 8 := ⟨_,w⟩
  have e := Nat.find_min' r w
  refine (topaz_accept _ _).mpr ⟨Nat.find r,Nat.find_spec r,?_⟩
  intro j c
  have m := topaz_tiny (topaz_later w (c.le.trans e)) (fun d => v ⟨_,d⟩)
  exact onyx_path u c (a j (c.trans_le e)) (fun _ g => Nat.find_min r g) m
    (q.trans (Nat.mul_le_mul_right _ m))

def OnyxMark (N n x : ℕ) := quartzEnd (topazRank (OnyxArrow N n)) x = 8

lemma onyx_gate (u : 16 < x) (v : OnyxMark N n x) :
    2*N ≤ 16*2^n ∧ (2*N ≤ 5*2^n ∨ reachesTarget 32 x) := by
  obtain ⟨i,w⟩ := (topaz_accept _ x).mp v
  obtain ⟨a,b⟩ := topaz_into u w
  exact ⟨onyx_source a,b.imp_left onyx_source⟩

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

noncomputable def onyxMean (N : ℕ) (P : ℕ → Prop) :=
  (∑ x ∈ Ico N (2*N), flag (P x))/(N:ℝ)

lemma onyx_order {Q : ℕ → Prop} (d : ∀ x ∈ Ico N (2*N), P x → Q x) :
    onyxMean N P ≤ onyxMean N Q := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun x u => ?_) (by positivity)
  by_cases a : P x
  · rw [flag_yes a,flag_yes (d x u a)]
  rw [flag_no a]
  exact (flag_bounds _).1

lemma onyx_combine {Q R : ℕ → Prop} (d : ∀ x ∈ Ico N (2*N), P x → Q x ∨ R x) :
    onyxMean N P ≤ onyxMean N Q + onyxMean N R := by
  unfold onyxMean
  rw [← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x u => ?_) (by positivity)
  by_cases a : P x
  · rw [flag_yes a]
    rcases d x u a with h|h
    · rw [flag_yes h]
      exact le_add_of_nonneg_right (flag_bounds _).1
    rw [flag_yes h]
    exact le_add_of_nonneg_left (flag_bounds _).1
  rw [flag_no a]
  exact add_nonneg (flag_bounds _).1 (flag_bounds _).1

lemma onyx_density (p : DensityList f) (z : ℕ) :
    Tendsto (fun N => onyxMean N (reachesTarget z)) atTop (𝓝 (f z)) := by
  have v : Tendsto (Av (fun x => flag (reachesTarget z x))) atTop (𝓝 (f z)) := by
    unfold Av
    simpa only [flag,sum_boole] using (calm_density (target_calm z) (p z)).2.2
  have u : Tendsto (fun N : ℕ => 2*N) atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [eventually_ge_atTop A] with N h
    omega
  have g := ((v.comp u).const_mul 2).sub v
  rw [show 2*f z-f z=f z by ring] at g
  refine g.congr fun N => ?_
  simp only [Function.comp_apply,Av,onyxMean,Nat.cast_mul,Nat.cast_ofNat]
  rw [sum_Ico_eq_sub _ (by omega : N ≤ 2*N),sub_div,← mul_div_assoc]
  congr 1
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma onyx_population (p : 0 < N) (P : ℕ → Prop) :
    onyxMean N P ≤ ((population P (2*N)).card:ℝ)/N := by
  rw [onyxMean]
  simp only [flag,sum_boole]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card (show (Ico N (2*N)).filter P ⊆ population P (2*N) from by
    intro x h
    obtain ⟨a,b⟩ := mem_filter.mp h
    have := mem_Ico.mp a
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,b⟩)

theorem onyx_late (e : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ N > 0,
      onyxMean N (fun x => ¬TimedFall (350*k) (2*N) k x) ≤ ε := by
  obtain ⟨B,h,v⟩ := timed_fall_power
  have g : Tendsto (fun k : ℕ => B/(2:ℝ)^(5*k)) atTop (𝓝 0) := by
    simp only [pow_mul]
    exact tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2^5))
  have a := ((crest_ratio_zero.const_mul 480).add g).const_mul 2
  rw [mul_zero,add_zero,mul_zero] at a
  obtain ⟨k,d,b⟩ := ((eventually_gt_atTop 0).and
    (a.eventually (gt_mem_nhds e))).exists
  refine ⟨k,d,?_⟩
  intro N p
  have u := v (350*k) (2*N) k (2*N) (by omega) (Nat.lt_two_pow_self)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 350),Nat.cast_mul,Nat.cast_ofNat] at u
  change 2*(480*crestRatio^k+B/2^(5*k)) < ε at b
  refine (onyx_population p _).trans ((div_le_iff₀ (by positivity)).mpr (u.trans ?_))
  linarith only [mul_le_mul_of_nonneg_right b.le (Nat.cast_nonneg (α:=ℝ) N)]

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

/-- For nonvanishing access to the site 16 the recording depth has
already grown far enough to retain fixed-target visits. All the
later arrows in use come from the original interval or below it. -/
theorem onyx_returns (z : ℕ) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 2*N ≤ 16*2^n →
      onyxMean N (reachesTarget z) ≤ onyxMean N (OnyxRead N n z) + ε := by
  obtain ⟨k,g,b⟩ := onyx_late e
  obtain ⟨M,a⟩ := eventually_atTop.1 (all_low_hits (2^(350*k)) z)
  filter_upwards [eventually_gt_atTop M,eventually_gt_atTop (2^(350*k)),
    eventually_gt_atTop (16*2^(2*(k+1)))] with N l q y n h
  have v : 2*(k+1) ≤ n := by
    by_contra! p
    have := Nat.pow_le_pow_right (by decide : 0 < 2) p.le
    omega
  have u := a (2*N-1) (by omega)
  refine le_trans (onyx_combine ?_) (add_le_add le_rfl (b N (by omega)))
  intro x r w
  exact or_iff_not_imp_right.mpr fun t =>
    onyx_read (mem_Ico.mp r).2 (by omega) v u (not_not.mp t) w

theorem onyx_lower (p : DensityList f) (z : ℕ) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 2*N ≤ 16*2^n →
      f z-ε ≤ onyxMean N (OnyxRead N n z) := by
  filter_upwards [onyx_returns z (half_pos e),
    (onyx_density p z).eventually (lt_mem_nhds (show f z - ε/2 < f z by linarith))]
    with N r q n h
  change f z-ε/2 < onyxMean N (reachesTarget z) at q
  linarith only [r n h,q]

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

noncomputable def onyxCurve (f : ℕ → ℝ) (N n : ℕ) :=
  if 2*N ≤ 16*2^n then if 2*N ≤ 5*2^n then f 8 else f 32 else 0

noncomputable def onyxMass (N n : ℕ) := onyxMean N (OnyxMark N n)

lemma onyx_high (p : DensityList f) (z : ℕ) (e : 0 < ε) :
    ∀ᶠ N in atTop, onyxMean N (reachesTarget z) ≤ f z + ε := by
  filter_upwards [(onyx_density p z).eventually
    (gt_mem_nhds (show f z < f z+ε by linarith))] with N h
  exact le_of_lt h

lemma onyx_last (q : 2*N ≤ 5*2^n) :
    onyxMean N (OnyxRead N n 8) ≤ onyxMass N n + onyxMean N (reachesTarget 3) := by
  refine onyx_combine ?_
  intro x a b
  exact or_iff_not_imp_right.mpr fun c => onyx_all a q c b

theorem onyx_clock (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, |onyxMass N n-onyxCurve f N n| ≤ ε := by
  filter_upwards [eventually_gt_atTop 16,onyx_lower p 32 e,onyx_lower p 8 (half_pos e),
    onyx_high p 32 e,onyx_high p 8 e,onyx_high p 3 (half_pos e)]
    with N l a b c d g n
  have v (x : ℕ) (u : x ∈ Ico N (2*N)) := l.trans_le (mem_Ico.mp u).1
  unfold onyxCurve
  split
  · rename_i h
    rw [abs_le]
    split
    · rename_i q
      have u : onyxMass N n ≤ onyxMean N (reachesTarget 8) :=
        onyx_order fun _ _ i => ⟨_,i⟩
      rw [topaz_three p] at g
      constructor <;> linarith only [u,d,g,b n h,onyx_last q]
    rename_i q
    have u : onyxMass N n ≤ onyxMean N (reachesTarget 32) :=
      onyx_order fun x j i => (onyx_gate (v x j) i).2.resolve_left q
    have w : onyxMean N (OnyxRead N n 32) ≤ onyxMass N n :=
      onyx_order fun _ j t => onyx_mid j l h t
    constructor <;> linarith only [u,c,w,a n h]
  rename_i h
  have w : onyxMass N n = 0 := by
    rw [onyxMass,onyxMean,sum_eq_zero,zero_div]
    exact fun x u => flag_no fun i => h (onyx_gate (v x u) i).1
  rw [w,sub_zero,abs_zero]
  exact e.le

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

noncomputable def onyxCount (N n : ℕ) := ((Ico N (2*N)).filter (OnyxMark N n)).card

/-- A test in integers. K can be arbitrarily large but must
be fixed before taking the limit in N. -/
def OnyxWin (N n K : ℕ) := K*(N-onyxCount N n)^2 < (onyxCount N n)^2

lemma onyx_count (N n : ℕ) : onyxCount N n ≤ N :=
  (card_le_card (filter_subset _ (Ico N (2*N)))).trans (by rw [Nat.card_Ico];omega)

lemma onyx_fraction (N n : ℕ) : onyxMass N n = (onyxCount N n:ℝ)/N := by
  simp only [onyxMass,onyxMean,flag,sum_boole,onyxCount]

lemma onyx_bounds (N n : ℕ) : 0 ≤ onyxMass N n ∧ onyxMass N n ≤ 1 := by
  rw [onyx_fraction]
  refine ⟨by positivity,?_⟩
  rcases Nat.eq_zero_or_pos N with v|v
  · rw [v,Nat.cast_zero,div_zero];exact zero_le_one
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast onyx_count N n

lemma onyx_win (u : 0 < N) (n K : ℕ) :
    OnyxWin N n K ↔ (K:ℝ)*(1-onyxMass N n)^2 < onyxMass N n^2 := by
  have v : ((N-onyxCount N n:ℕ):ℝ) = N-(onyxCount N n:ℝ) := Nat.cast_sub (onyx_count N n)
  rw [onyx_fraction,one_sub_div (by positivity : (N:ℝ) ≠ 0),← v,
    div_pow,div_pow,← mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)]
  unfold OnyxWin
  norm_cast

lemma onyx_one (p : DensityList f) :
    f 8 = 1 ↔ ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  rw [CertifiedTargetMargin.same_density p]
  constructor
  · intro y
    apply collatz_of_badStartFraction_tendsto_zero positiveUnitPredecessorMass_fromMazur
    have d : Tendsto basinOneFraction atTop (𝓝 (1:ℝ)) := y ▸ p 1
    have v := d.const_sub 1
    rw [sub_self] at v
    refine v.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N l
    linarith only [basinOneFraction_add_badStartFraction l]
  intro v
  refine tendsto_nhds_unique (p 1) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with k a
  have g : ∀ i : ℕ, reachesTarget 1 (i+1) := fun i => v _ (by omega)
  simp [predecessorFraction,positiveStartsFraction,g,a.ne']

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma onyx_pass (b : 1 ≤ K) (z : 0 < N)
    (w : 1-onyxMass N n < 1/((K:ℝ)+1)) : OnyxWin N n K := by
  let G := onyxMass N n
  have f : 1 ≤ (K:ℝ) := by exact_mod_cast b
  have g : (K:ℝ)*(1-G) < G := by
    change 1-G < 1/((K:ℝ)+1) at w
    rw [lt_div_iff₀ (by positivity)] at w
    linarith only [w]
  have v : 0 ≤ 1-G := sub_nonneg.mpr (onyx_bounds N n).2
  have j := mul_self_lt_mul_self (mul_nonneg (Nat.cast_nonneg K) v) g
  have q : (K:ℝ)*(1-G)^2 ≤ (K:ℝ)*(1-G)*((K:ℝ)*(1-G)) := by
    have m := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (K:ℝ)*(1-G)^2)
    linarith only [m]
  rw [onyx_win z]
  exact (q.trans_lt j).trans_eq (sq G).symm

lemma onyx_failure (p : DensityList f) {Y : ℝ} (y : Y < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ N in atTop, ∀ n : ℕ, onyxCurve f N n ≤ Y →
      ¬ OnyxWin N n K := by
  let δ := (1-Y)/2
  have e : 0 < δ := half_pos (sub_pos.mpr y)
  have w : Tendsto (fun K : ℕ => (K:ℝ)*δ^2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [w.eventually (eventually_ge_atTop 1)] with K k
  filter_upwards [onyx_clock p e,eventually_gt_atTop 0] with N u v n q g
  have a : δ ≤ 1-onyxMass N n := by
    have b := (abs_le.mp (u n)).2
    unfold δ at b ⊢
    linarith only [b,q]
  have b := (onyx_win v n K).mp g
  have d := pow_le_pow_left₀ (onyx_bounds N n).1 (onyx_bounds N n).2 2
  rw [one_pow] at d
  exact (not_lt_of_ge (le_trans k (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ e.le a 2) (Nat.cast_nonneg K)))) (b.trans_le d)

lemma onyx_true (p : DensityList f) (y : f 8 = 1) (k : 1 ≤ K) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n → OnyxWin N n K := by
  have e : 0 < 1/((K:ℝ)+1) := by positivity
  filter_upwards [onyx_clock p (half_pos e),eventually_gt_atTop 0] with N b l n g
  have v := (abs_le.mp (b n)).1
  rw [onyxCurve,ite_eq_left (show 2*N ≤ 16*2^n by omega),ite_eq_left g,y] at v
  exact onyx_pass k l (by linarith only [e,v])

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

/-- For every sufficiently large fixed K, and then every
sufficiently large N, simultaneously for *all* recording depths.
There is no second sample parameter and N need not be dyadic. -/
theorem onyx_sharp :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ N in atTop, ∀ n : ℕ, OnyxWin N n K ↔
      2*N ≤ 5*2^n ∧ (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨u,v,_⟩ := topaz_jump p
  have a := (unit_bounds p 8).2
  rcases a.eq_or_lt with y|y
  · filter_upwards [onyx_failure p (v.trans_le a),eventually_ge_atTop 1] with K i k
    filter_upwards [i,onyx_true p y k] with N h e n
    refine ⟨fun g => ⟨?_,(onyx_one p).mp y⟩,fun d => e n d.1⟩
    by_contra b
    have d : onyxCurve f N n ≤ f 32 := by
      rw [onyxCurve,ite_eq_right b]
      split <;> first | exact u.le | exact le_rfl
    exact h n d g
  filter_upwards [onyx_failure p y] with K i
  filter_upwards [i] with N h n
  have d : onyxCurve f N n ≤ f 8 := by
    unfold onyxCurve
    split
    · split <;> first | exact le_rfl | exact v.le
    exact u.le.trans v.le
  exact ⟨fun g => (h n d g).elim,fun b => (y.ne ((onyx_one p).mpr b.2)).elim⟩

theorem onyx_test :
    (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ↔
      ∀ A : ℕ, ∃ K ≥ A, ∀ B : ℕ, ∃ N ≥ B, ∃ n : ℕ, 2*N ≤ 5*2^n ∧ OnyxWin N n K := by
  constructor
  · intro p A
    obtain ⟨K,k,w⟩ := ((eventually_ge_atTop A).and onyx_sharp).exists
    refine ⟨K,k,?_⟩
    intro B
    obtain ⟨N,l,b⟩ := ((eventually_ge_atTop B).and w).exists
    have q : N < 2^N := Nat.lt_two_pow_self
    have g : 2*N ≤ 5*2^N := by omega
    exact ⟨N,l,N,g,(b N).mpr ⟨g,p⟩⟩
  intro p
  obtain ⟨A,a⟩ := eventually_atTop.1 onyx_sharp
  obtain ⟨K,k,w⟩ := p A
  obtain ⟨B,b⟩ := eventually_atTop.1 (a K k)
  obtain ⟨N,l,n,_,g⟩ := w B
  exact ((b N l n).mp g).2

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

/-- Record sources before the first visit to 8. -/
def onyxRow (n x : ℕ) :=
  ((range n).filter (fun i => (List.range (i+1)).all (fun j => decide (collatzStep^[j] x ≠ 8)) = true)).image
    (fun i => collatzStep^[i] x)

def onyxSources (N n : ℕ) := (Ico N (2*N)).biUnion (onyxRow n)

lemma onyx_sources (N n z : ℕ) : z ∈ onyxSources N n ↔ OnyxArrow N n z := by
  simp only [onyxSources,onyxRow,mem_biUnion,mem_image,mem_filter,mem_range,
    List.all_eq_true,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff,OnyxArrow]
  exact ⟨fun ⟨x,h,i,⟨a,b⟩,c⟩ => ⟨x,h,i,a,c,b⟩,fun ⟨x,h,i,a,b,c⟩ => ⟨x,h,i,⟨a,c⟩,b⟩⟩

/-- Bounded reachability through a finite set of recorded sources. -/
def onyxBurn (S : Finset ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x = 8)
  | j+1, x => if x = 8 then true else if x ∈ S then onyxBurn S j (collatzStep x) else false

lemma onyx_burn (S : Finset ℕ) (n x : ℕ) :
    onyxBurn S n x = true ↔ ∃ i ≤ n, TopazWalk (· ∈ S) x i := by
  induction n generalizing x with
  | zero => simp [onyxBurn,TopazWalk]
  | succ n ih =>
    rw [onyxBurn]
    by_cases v : x = 8
    · exact ⟨fun _ => ⟨0,Nat.zero_le _,v,fun _ h => (Nat.not_lt_zero _ h).elim⟩,
        fun _ => ite_eq_left v⟩
    rw [ite_eq_right v]
    constructor
    · intro p
      by_cases b : x ∈ S
      · rw [ite_eq_left b] at p
        obtain ⟨i,u,a,w⟩ := (ih _).mp p
        refine ⟨i+1,Nat.succ_le_succ u,a,?_⟩
        rintro (_|j) e
        · exact b
        exact w j (Nat.succ_lt_succ_iff.mp e)
      simp [b] at p
    rintro ⟨_|i,u,a,w⟩
    · exact (v a).elim
    have d : x ∈ S := w 0 (Nat.zero_lt_succ _)
    rw [ite_eq_left d,ih]
    exact ⟨i,Nat.succ_le_succ_iff.mp u,a,fun j e => w (j+1) (Nat.succ_lt_succ e)⟩

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

lemma onyx_rank_bound (b : ∃ i, TopazWalk (· ∈ S) x i) :
    topazRank (· ∈ S) x ≤ S.card := by
  let r := topazRank (· ∈ S)
  change r x ≤ S.card
  calc
    _ = (range (r x)).card := (card_range _).symm
    _ ≤ _ := by
      refine card_le_card_of_injOn (fun i => collatzStep^[i] x)
        (fun i hi => (topaz_spec b).1.2 i (mem_range.mp hi)) ?_
      intro i hi j hj f
      have u := quartz_rank (topaz_table (· ∈ S)) (x:=x) (mem_range.mp hi).le
      have v := quartz_rank (topaz_table (· ∈ S)) (x:=x) (mem_range.mp hj).le
      change collatzStep^[i] x = collatzStep^[j] x at f
      rw [f] at u
      exact Nat.add_left_cancel (u.trans v.symm)

/-- Executable all-integer count. No cycle or termination hypothesis. -/
def onyxScan (N n : ℕ) :=
  let S := onyxSources N n
  ((Ico N (2*N)).filter (fun x => onyxBurn S S.card x = true)).card

theorem onyx_scan (N n : ℕ) : onyxScan N n = onyxCount N n := by
  have g : (· ∈ onyxSources N n) = OnyxArrow N n := by
    funext z
    exact propext (onyx_sources N n z)
  simp only [onyxScan,onyxCount]
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  rw [OnyxMark,topaz_accept,onyx_burn,← g]
  exact ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,
    fun b => ⟨_,onyx_rank_bound b,(topaz_spec b).1⟩⟩

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold

namespace CollatzConjecture.Ceiling.OrdinaryArrowThreshold
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveFluxSampler ParentBalanceRate CertifiedPrefixBalance ObservedMeetingCredit PositiveParentTest SharedArrowTable SharedArrowThreshold DiagonalVisibility RayAccounting EndpointVariation ComponentContrast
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

variable {r₀ : ℕ → ℕ} {h : ℕ}

/-- Only one finite count at the exact opening depth for each m. -/
def onyxCheck (m K : ℕ) : Bool :=
  let N := 5*2^m
  let c := onyxScan N (m+1)
  decide (K*(N-c)^2 < c^2)

theorem onyx_edge :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ m : ℕ in atTop, onyxCheck m K = true ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  filter_upwards [onyx_sharp] with K h
  obtain ⟨N,v⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N] with m a
  have b : m < 2^m := Nat.lt_two_pow_self
  have w := v (5*2^m) (by omega) (m+1)
  have p : 2*(5*2^m) ≤ 5*2^(m+1) := by rw [pow_succ];omega
  simp only [onyxCheck,onyx_scan,decide_eq_true_eq]
  exact w.trans (and_iff_right p)

theorem onyx_integer :
    (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ↔
      ∀ A : ℕ, ∃ K ≥ A, ∀ B : ℕ, ∃ m ≥ B, onyxCheck m K = true := by
  constructor
  · intro p A
    obtain ⟨K,k,w⟩ := ((eventually_ge_atTop A).and onyx_edge).exists
    refine ⟨K,k,?_⟩
    intro B
    obtain ⟨m,l,b⟩ := ((eventually_ge_atTop B).and w).exists
    exact ⟨m,l,b.mpr p⟩
  intro p
  obtain ⟨A,a⟩ := eventually_atTop.1 onyx_edge
  obtain ⟨K,k,w⟩ := p A
  obtain ⟨B,b⟩ := eventually_atTop.1 (a K k)
  obtain ⟨m,l,g⟩ := w B
  exact (b m l).mp g

end CollatzConjecture.Ceiling.OrdinaryArrowThreshold
