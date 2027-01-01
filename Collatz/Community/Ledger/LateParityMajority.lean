import Collatz.Community.Ledger.UniformSurvivalClock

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
# A single late parity count for the visit inequality

Let L be the bit length of N. For each x from 1 through N choose any
s >= 8L and count q_s(x), the odd inputs in the first s shortcut steps.
Let C count the x for which 2*q_s <= s.

* crocus_margin. If 1 has not occurred in the first s inputs,
  2*q_s - s > s/256, including for any other cycle.
* crocus_uniform. For scale = log(4/3)/2 the empirical CDF of
  (2*q_s-s)*sqrt(scale/log N) differs by o(1) from b_1 times the
  standard normal CDF. This holds uniformly over all choices of s,
  even start-dependent, and all thresholds up to
  (L/32)*sqrt(scale/log N), which tends to infinity.
* crocus_half, crocus_fixed, crocus_test. C/N tends to b_1/2.
  At s = 8L a cofinal lower bound 1/2-o(1) is equivalent to Collatz.
* crocus_sign. For fixed K >= 16 put B = branches K. It suffices that
  2*B*(N-2*C)^2 <= N^2 for arbitrarily large N to obtain the sign
  of the original absolute target balance through K.
* crocus_magnet. The last condition for every K is equivalent to
  the full conjecture, allowing fresh observation lengths each time.

The combination of the two first-arrival clocks in FirstHitGaussian
has coefficients -log(3)/(2*scale) and log(2)/scale. A visit to 1
leaves the signed gap constant up to one bit. UniformSurvivalClock
handles the small shift of the CDF. The required lower bound on
an unbounded sequence remains open.
-/

namespace CollatzConjecture.Ceiling.LateParityMajority
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le excess_mono_list)
open StoppingDateMargin (certified_by_density)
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


/-- The imbalance of the observed shortcut inputs, with the initial
input included and the terminal point excluded. -/
def crocusBits (N : ℕ) := Nat.log 2 N + 1

noncomputable def crocusGap (x s : ℕ) : ℝ :=
  2 * (shortcutOddCount s x : ℝ) - s

def CrocusMiss (x s : ℕ) := ∀ j < s, T^[j] x ≠ 1

lemma crocus_step (p : 0 < x) (q : x ≠ 1) :
    2*(T x:ℝ) ≤ (x:ℝ)*(10/3:ℝ)^(x%2) := by
  rcases Nat.even_or_odd x with e|e
  · have u : 2*T x=x := by simp only [T,ite_eq_left e];have := Nat.even_iff.mp e;omega
    rw [Nat.even_iff.mp e,pow_zero,mul_one]
    exact_mod_cast u.le
  rw [Nat.odd_iff.mp e,pow_one]
  have z : 2*(T x:ℝ) = 3*x+1 := by exact_mod_cast T_odd e
  have b : (3:ℝ) ≤ x := by exact_mod_cast (show 3 ≤ x by have := Nat.odd_iff.mp e;omega)
  linarith

lemma crocus_grow (p : 0 < x) (h : CrocusMiss x s) :
    (2:ℝ)^s * (T^[s] x : ℝ) ≤ (x:ℝ)*(10/3:ℝ)^(shortcutOddCount s x) := by
  induction s generalizing x with
  | zero => change (2:ℝ)^0 * (x:ℝ) ≤ (x:ℝ)*(10/3:ℝ)^0;simp
  | succ s ih =>
    have l : CrocusMiss (T x) s := fun j u => by
      rw [← Function.iterate_succ_apply];exact h _ (by omega)
    have w : 0 < T x := shortcutIterate_pos p 1
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc,shortcutOddCount_succ_mod,
      pow_add]
    change _ ≤ (x:ℝ)*((10/3:ℝ)^(shortcutOddCount s (T x)) * _)
    refine (mul_le_mul_of_nonneg_left (ih w l) (by norm_num : (0:ℝ)≤2)).trans ?_
    have t := mul_le_mul_of_nonneg_right (crocus_step p (h 0 (by omega)))
      (by positivity : 0 ≤ (10/3:ℝ)^(shortcutOddCount s (T x)))
    linarith only [t]

lemma crocus_log (p : 0 < x) (h : CrocusMiss x s) :
    (s:ℝ)*Real.log 2 ≤ Real.log x + (shortcutOddCount s x:ℝ)*Real.log (10/3) := by
  have b : (1:ℝ) ≤ T^[s] x := by exact_mod_cast (show 1 ≤ T^[s] x from shortcutIterate_pos p s)
  have f := (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2^s) b).trans (crocus_grow p h)
  simpa only [Real.log_pow,Real.log_mul (by positivity : (x:ℝ) ≠ 0)
    (by positivity : (10/3:ℝ)^(shortcutOddCount s x) ≠ 0)] using
      Real.log_le_log (by positivity) f

end CollatzConjecture.Ceiling.LateParityMajority

namespace CollatzConjecture.Ceiling.LateParityMajority
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le excess_mono_list)
open StoppingDateMargin (certified_by_density)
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


lemma crocus_const :
    64 * Real.log 2 + Real.log (10/3) < 256 * Real.log (6/5) := by
  have v := Real.log_lt_log
    (by positivity : (0:ℝ) < 2^64 * (10/3))
    (by norm_num : (2:ℝ)^64 * (10/3) < (6/5)^256)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at v
  norm_num at v
  exact v

lemma crocus_height (p : 0 < x) (h : x ≤ N) :
    Real.log x ≤ (crocusBits N : ℝ) * Real.log 2 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast (h.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le))

/-- Before reaching 1, any sufficiently long observation has strictly
more odd than even inputs, with an explicit linear margin. This includes
a path that would lie on a different cycle. -/
theorem crocus_margin (p : 0 < x) (h : x ≤ N)
    (l : 8*crocusBits N ≤ s) (v : CrocusMiss x s) :
    (s:ℝ)/256 < crocusGap x s := by
  have u : 0 < s := by unfold crocusBits at l;omega
  have k := mul_lt_mul_of_pos_left crocus_const (by positivity : (0:ℝ) < s)
  rw [show (6:ℝ)/5 = 2^2/(10/3) by norm_num,Real.log_div (by positivity : (2:ℝ)^2 ≠ 0) (by positivity),
    Real.log_pow] at k
  push_cast at k
  have b := mul_le_mul_of_nonneg_right
    (by exact_mod_cast l : (8:ℝ) * crocusBits N ≤ s) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  apply lt_of_mul_lt_mul_right _ (Real.log_pos (by norm_num : (1:ℝ)<10/3)).le
  rw [crocusGap]
  linarith only [k,b,crocus_height p h,crocus_log p v]

end CollatzConjecture.Ceiling.LateParityMajority

namespace CollatzConjecture.Ceiling.LateParityMajority
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le excess_mono_list)
open StoppingDateMargin (certified_by_density)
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


lemma crocus_ones (n : ℕ) : shortcutOddCount n 1 = (n+1)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h _ =>
    rw [add_comm,shortcutOddCount_iterate_add,
      show shortcutOddCount 2 1 = 1 by decide,show shortcutStep^[2] 1 = 1 by decide,h]
    omega

lemma crocus_loop (u : T^[j] x = 1) (l : j ≤ s) :
    crocusGap x j ≤ crocusGap x s ∧ crocusGap x s ≤ crocusGap x j + 1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  have g : shortcutStep^[j] x = 1 := u
  rw [crocusGap,crocusGap,shortcutOddCount_iterate_add,g,crocus_ones]
  have b : (r:ℝ) ≤ 2*((((r+1)/2):ℕ):ℝ) := by exact_mod_cast (show r ≤ 2*((r+1)/2) by omega)
  have f : 2*((((r+1)/2):ℕ):ℝ) ≤ (r:ℝ)+1 :=
    by exact_mod_cast (show 2*((r+1)/2) ≤ r+1 by omega)
  push_cast
  constructor <;> linarith only [b,f]

lemma crocus_visits (p : 0 < x) (h : x ≤ N)
    (l : 8*crocusBits N ≤ s) (b : crocusGap x s ≤ (crocusBits N:ℝ)/32) :
    AshReach {1} x ∧ cedarTime {1} x ≤ s := by
  have f : ¬CrocusMiss x s := by
    intro w
    have q := crocus_margin p h l w
    linarith only [q,b,(show (8:ℝ)*crocusBits N ≤ s by exact_mod_cast l)]
  unfold CrocusMiss at f
  push Not at f
  obtain ⟨i,u,v⟩ := f
  have a : T^[i] x ∈ ({1}:Finset ℕ) := mem_singleton.mpr v
  have e : AshReach {1} x := ⟨i,a⟩
  exact ⟨e,le_of_not_gt fun t => (cedar_first e).2 i (by omega) a⟩

lemma crocus_arrived (p : 0 < x) (h : x ≤ N) (v : AshReach {1} x)
    (l : 8*crocusBits N ≤ s)
    (b : crocusGap x (cedarTime {1} x) ≤ (crocusBits N:ℝ)/32) :
    cedarTime {1} x ≤ s := by
  by_contra! r
  have w : CrocusMiss x (cedarTime {1} x) := fun j u g =>
    (cedar_first v).2 j u (mem_singleton.mpr g)
  have q := crocus_margin p h (l.trans r.le) w
  linarith only [q,b,(show (8:ℝ)*crocusBits N ≤ cedarTime {1} x by exact_mod_cast l.trans r.le)]

end CollatzConjecture.Ceiling.LateParityMajority

namespace CollatzConjecture.Ceiling.LateParityMajority
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le excess_mono_list)
open StoppingDateMargin (certified_by_density)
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


noncomputable def crocusTime := -(Real.log 3/2)/scale
noncomputable def crocusOdd := harborLeft/scale
noncomputable def crocusRoot (N : ℕ) := harborRoot (Real.log N)

lemma crocus_coefficients : crocusTime + crocusOdd = 1 := by
  have g := harbor_slopes.2.2
  rw [harborRight,harborLeft] at g
  rw [crocusTime,crocusOdd,← add_div,div_eq_iff scale_pos.ne',harborLeft]
  linarith only [g]

lemma crocus_pos (h : 1 < N) : 0 < crocusRoot N := by
  have p := Real.log_pos (show (1:ℝ) < N by exact_mod_cast h)
  exact Real.sqrt_pos.mpr (div_pos scale_pos p)

lemma crocus_root_limit : Tendsto crocusRoot atTop (𝓝 0) :=
  harbor_root_limit.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- The signed difference of the two first-arrival clocks already
has precisely the coefficients of the observed parity imbalance. -/
theorem crocus_clock (v : AshReach {1} (x+1)) (N : ℕ) :
    harborClock {1} crocusTime crocusOdd N x =
      crocusGap (x+1) (cedarTime {1} (x+1)) * crocusRoot N := by
  have b := scale_pos
  have l := harbor_slopes.1
  have r := Real.log_pos (by norm_num : (1:ℝ) < 3)
  rw [harborClock,crocusTime,crocusOdd,harborTime,show ∀ u n, harborOdd u n = (2*scale*n-u)*harborRoot u/harborLeft from fun _ _ => rfl,crocusGap,
    fir_dates ash_one v,crocusRoot]
  field_simp
  ring

/-- At every fixed real cutoff, and uniformly up to the moving bound below. -/
noncomputable def crocusCap (N : ℕ) := (crocusBits N:ℝ)/32 * crocusRoot N

lemma crocus_cap (q : 1 < N) (b : α*crocusRoot N ≤ crocusCap N) :
    α ≤ (crocusBits N:ℝ)/32 :=
  le_of_mul_le_mul_right b (crocus_pos q)

end CollatzConjecture.Ceiling.LateParityMajority

namespace CollatzConjecture.Ceiling.LateParityMajority
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le excess_mono_list)
open StoppingDateMargin (certified_by_density)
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


lemma crocus_scale (p : 1 < N) : Real.log N * crocusRoot N ^ 2 = scale := by
  have v := Real.log_pos (show (1:ℝ) < N by exact_mod_cast p)
  rw [crocusRoot,harborRoot,Real.sq_sqrt (div_pos scale_pos v).le]
  field_simp

lemma crocus_barrier (p : 1 < N) : scale/32 ≤ crocusCap N * crocusRoot N := by
  have l := crocus_height (show 0 < N by omega) le_rfl
  have w : Real.log N ≤ crocusBits N :=
    l.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [Real.log_two_lt_d9]))
  have q := mul_le_mul_of_nonneg_right w (sq_nonneg (crocusRoot N))
  rw [crocus_scale p] at q
  rw [crocusCap]
  linarith only [q]

theorem crocus_unbounded : Tendsto crocusCap atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have h := crocus_root_limit.const_mul b
  rw [mul_zero] at h
  have g : 0 < scale/32 := div_pos scale_pos (by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds g),eventually_gt_atTop 1] with N l p
  exact le_of_mul_le_mul_right (l.le.trans (crocus_barrier p)) (crocus_pos p)

def CrocusLong (N : ℕ) (D : ℕ → ℕ) :=
  ∀ x : ℕ, 0 < x → x ≤ N → 8*crocusBits N ≤ D x

noncomputable def crocusLaw (N : ℕ) (D : ℕ → ℕ) (z : ℝ) :=
  ((((range N).filter fun x =>
    crocusGap (x+1) (D (x+1))*crocusRoot N ≤ z).card:ℝ)/N)

noncomputable def crocusHits (z : ℝ) (N : ℕ) :=
  harborFraction {1} crocusTime crocusOdd z N

end CollatzConjecture.Ceiling.LateParityMajority

namespace CollatzConjecture.Ceiling.LateParityMajority
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le excess_mono_list)
open StoppingDateMargin (certified_by_density)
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


variable {dates : ℕ → ℕ}

lemma crocus_above (p : 1 < N) (d : CrocusLong N dates) (b : α ≤ crocusCap N) :
    crocusLaw N dates α ≤ crocusHits α N := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  intro x h
  obtain ⟨l,w⟩ := mem_filter.mp h
  have q : x+1 ≤ N := mem_range.mp l
  obtain ⟨v,e⟩ := crocus_visits (Nat.succ_pos x) q (d _ (Nat.succ_pos x) q)
    (crocus_cap p (w.trans b))
  have g := (crocus_loop (mem_singleton.mp (cedar_first v).1) e).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨l,v⟩,?_⟩
  rw [crocus_clock v]
  exact (mul_le_mul_of_nonneg_right g (crocus_pos p).le).trans w

lemma crocus_below (p : 1 < N) (d : CrocusLong N dates) (b : α ≤ crocusCap N) :
    crocusHits (α + -crocusRoot N) N ≤ crocusLaw N dates α := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  intro x h
  obtain ⟨t,w⟩ := mem_filter.mp h
  obtain ⟨l,v⟩ := mem_filter.mp t
  rw [crocus_clock v] at w
  have z := crocus_pos p
  have q : x+1 ≤ N := mem_range.mp l
  have e := crocus_arrived (Nat.succ_pos x) q v (d _ (Nat.succ_pos x) q)
    (crocus_cap p (w.trans (by linarith only [z,b])))
  have g := (crocus_loop (mem_singleton.mp (cedar_first v).1) e).2
  refine mem_filter.mpr ⟨l,?_⟩
  exact (mul_le_mul_of_nonneg_right g z.le).trans (by linarith only [w])

theorem crocus_bracket (p : 1 < N) (d : CrocusLong N dates) (b : α ≤ crocusCap N) :
    crocusHits (α + -crocusRoot N) N ≤ crocusLaw N dates α ∧
    crocusLaw N dates α ≤ crocusHits α N :=
  ⟨crocus_below p d b,crocus_above p d b⟩

end CollatzConjecture.Ceiling.LateParityMajority

namespace CollatzConjecture.Ceiling.LateParityMajority
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le excess_mono_list)
open StoppingDateMargin (certified_by_density)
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


lemma crocus_visiting (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ t, |crocusHits t N - ρ * harborPhi t| ≤ ε := by
  have v : Tendsto (positiveStartsFraction (AshReach {1})) atTop (𝓝 ρ) := by
    rw [ash_home];exact a
  have h : 0 ≤ ρ := ge_of_tendsto' v fun n => by unfold positiveStartsFraction;positivity
  refine gauge_uniform (V:=crocusHits) h v (harbor_fraction ash_one v crocus_coefficients)
    (fun t N => ?_) (fun x y p N => ?_) e
  · constructor
    · unfold crocusHits harborFraction
      positivity
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  intro x hx
  obtain ⟨g,f⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨g,f.trans p⟩

/-- All signed thresholds up to the moving cap, uniformly over
observations of any length at least eight times the bit length. -/
theorem crocus_uniform (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ dates : ℕ → ℕ, CrocusLong N dates →
      ∀ z ≤ crocusCap N, |crocusLaw N dates z - ρ*harborPhi z| ≤ ε := by
  have p : 0 ≤ ρ := ge_of_tendsto' a fun i => by
    unfold basinOneFraction positiveStartsFraction
    positivity
  have t := crocus_root_limit.neg
  rw [neg_zero] at t
  filter_upwards [eventually_gt_atTop 1,crocus_visiting a (half_pos e),
    gauge_shift t p (half_pos e)] with N h l v
  intro dates d z b
  obtain ⟨w,r⟩ := crocus_bracket h d b
  have f := (abs_le.mp (l (z + -crocusRoot N))).1
  have g := (abs_le.mp (v z)).1
  have q := (abs_le.mp (l z)).2
  rw [abs_le]
  constructor
  · linarith only [w,f,g]
  linarith only [r,q,e]

theorem crocus_limit (a : Tendsto basinOneFraction atTop (𝓝 ρ))
    (dates : ℕ → ℕ → ℕ) (d : ∀ᶠ N : ℕ in atTop, CrocusLong N (dates N)) (z : ℝ) :
    Tendsto (fun N => crocusLaw N (dates N) z) atTop (𝓝 (ρ * harborPhi z)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [d,crocus_uniform a (half_pos e),
    crocus_unbounded.eventually (eventually_ge_atTop z)] with N h f b
  rw [Real.dist_eq]
  exact (f _ h z b).trans_lt (half_lt_self e)

end CollatzConjecture.Ceiling.LateParityMajority

namespace CollatzConjecture.Ceiling.LateParityMajority
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le excess_mono_list)
open StoppingDateMargin (certified_by_density)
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


/-- The integer test counts input words with at least as many even as
odd shortcut departures. An equality counts. -/
def crocusCount (N : ℕ) (dates : ℕ → ℕ) :=
  ((range N).filter fun x =>
    2 * shortcutOddCount (dates (x+1)) (x+1) ≤ dates (x+1)).card

noncomputable def crocusScore (N : ℕ) (dates : ℕ → ℕ) :=
  2*((crocusCount N dates:ℝ)/N)

lemma crocus_match (q : 1 < N) (dates : ℕ → ℕ) :
    crocusLaw N dates 0 = (crocusCount N dates:ℝ)/N := by
  rw [crocusLaw,crocusCount]
  congr 3
  apply filter_congr
  intro x _
  rw [crocusGap,show (0:ℝ) = 0*crocusRoot N from (zero_mul _).symm,
    mul_le_mul_iff_left₀ (crocus_pos q),sub_nonpos]
  norm_cast

theorem crocus_half (a : Tendsto basinOneFraction atTop (𝓝 ρ))
    (dates : ℕ → ℕ → ℕ) (d : ∀ᶠ N : ℕ in atTop, CrocusLong N (dates N)) :
    Tendsto (fun N => (crocusCount N (dates N):ℝ)/N) atTop (𝓝 (ρ/2)) := by
  have g := crocus_limit a dates d 0
  rw [harbor_half,← mul_div_assoc,mul_one] at g
  exact g.congr' ((eventually_gt_atTop 1).mono (fun _ q => crocus_match q _))

theorem crocus_score (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ dates : ℕ → ℕ, CrocusLong N dates →
      |crocusScore N dates-ρ| < ε := by
  have t := half_pos (half_pos e)
  filter_upwards [eventually_gt_atTop 1,crocus_uniform a t,
    crocus_unbounded.eventually (eventually_ge_atTop 0)] with N h g b
  intro dates d
  have r := g dates d 0 b
  rw [crocus_match h,harbor_half,abs_le] at r
  rw [crocusScore,abs_lt]
  constructor <;> linarith only [r.1,r.2,e]

def crocusFixed (N : ℕ) := crocusCount N (fun _ => 8*crocusBits N)

theorem crocus_fixed (a : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto (fun N => (crocusFixed N:ℝ)/N) atTop (𝓝 (ρ/2)) :=
  crocus_half a (fun N _ => 8*crocusBits N) (Eventually.of_forall fun _ _ _ _ => le_rfl)

end CollatzConjecture.Ceiling.LateParityMajority

namespace CollatzConjecture.Ceiling.LateParityMajority
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le excess_mono_list)
open StoppingDateMargin (certified_by_density)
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


/-- Every sample may choose fresh lengths for its starts. -/
def CrocusLower (δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ N ≥ A, ∃ dates : ℕ → ℕ, CrocusLong N dates ∧
    1-δ-ε < crocusScore N dates

lemma crocus_lower (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (δ : ℝ) :
    CrocusLower δ ↔ 1-ρ ≤ δ := by
  constructor
  · intro p
    by_contra! h
    have e : 0 < (1-δ-ρ)/2 := by linarith only [h]
    obtain ⟨A,u⟩ := eventually_atTop.mp (crocus_score a e)
    obtain ⟨n,l,d,f,g⟩ := p _ e A
    linarith only [(abs_lt.mp (u n l d f)).2,g]
  intro p ε e A
  obtain ⟨N,l,h⟩ := ((eventually_ge_atTop A).and (crocus_score a e)).exists
  have b : CrocusLong N (fun _ => 8*crocusBits N) := fun _ _ _ => le_rfl
  exact ⟨N,l,_,b,by linarith only [p,(abs_lt.mp (h _ b)).1]⟩

lemma crocus_plain (a : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ N ≥ A, 1/2-ε < (crocusFixed N:ℝ)/N) ↔
      1-ρ ≤ 0 := by
  constructor
  · intro p
    by_contra! h
    have e : 0 < (1-ρ)/4 := by linarith only [h]
    obtain ⟨A,u⟩ := eventually_atTop.mp ((crocus_fixed a).eventually
      (gt_mem_nhds (show ρ/2 < 1/2-(1-ρ)/4 by linarith only [h])))
    obtain ⟨n,l,g⟩ := p _ e A
    exact g.not_ge (u n l).le
  intro p ε e A
  exact ((eventually_ge_atTop A).and
    ((crocus_fixed a).eventually (lt_mem_nhds (by linarith only [p,e])))).exists

theorem crocus_test :
    (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ N ≥ A, 1/2-ε < (crocusFixed N:ℝ)/N) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨ρ,p,_⟩ := harmonic_law ash_one
  rw [ash_home] at p
  have a : Tendsto basinOneFraction atTop (𝓝 ρ) := p
  rw [crocus_plain a,← harbor_floor_iff a 0,sub_zero,harbor_test_iff]

theorem crocus_flexible :
    CrocusLower 0 ↔ ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨ρ,p,_⟩ := harmonic_law ash_one
  rw [ash_home] at p
  have a : Tendsto basinOneFraction atTop (𝓝 ρ) := p
  rw [crocus_lower a,← crocus_plain a,crocus_test]

end CollatzConjecture.Ceiling.LateParityMajority

namespace CollatzConjecture.Ceiling.LateParityMajority
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le excess_mono_list)
open StoppingDateMargin (certified_by_density)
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


/-- Only integers, including on samples with more than half of the words
on the selected side. -/
def CrocusPass (K N : ℕ) (dates : ℕ → ℕ) :=
  2 * (branches K : ℤ) * ((N:ℤ)-2*(crocusCount N dates:ℤ))^2 ≤ (N:ℤ)^2

lemma crocus_pass (p : 0 < N) (K : ℕ) (dates : ℕ → ℕ) :
    CrocusPass K N dates ↔ 2 * (branches K:ℝ) * (1-crocusScore N dates)^2 ≤ 1 := by
  have v : (0:ℝ) < N := by exact_mod_cast p
  have b : 1-crocusScore N dates = ((N:ℝ)-2*crocusCount N dates)/N := by
    rw [crocusScore,sub_div,div_self v.ne',mul_div_assoc]
  rw [b,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,CrocusPass]
  norm_cast

lemma crocus_subsequence (p : DensityList f)
    {D : ℕ → ℕ} (u : Tendsto D atTop atTop)
    {dates : ℕ → ℕ → ℕ} (h : ∀ i, CrocusLong (D i) (dates i)) :
    Tendsto (fun i => crocusScore (D i) (dates i)) atTop (𝓝 (f 1)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have t := crocus_score (ρ:=f 1) (p 1) e
  filter_upwards [u.eventually t] with i b
  rw [Real.dist_eq]
  exact b _ (h i)

theorem crocus_sign (p : DensityList f) (k : 16 ≤ K)
    (w : ∀ A : ℕ, ∃ N ≥ A, ∃ dates : ℕ → ℕ, CrocusLong N dates ∧ CrocusPass K N dates) :
    targetExcess K f ≤ 0 := by
  choose D l dates h q using w
  have u : Tendsto D atTop atTop := tendsto_atTop_mono l tendsto_id
  have t := ((crocus_subsequence p u h).const_sub 1).pow 2
  apply certified_by_density p k
  apply le_of_tendsto (t.const_mul (2*(branches K:ℝ)))
  filter_upwards [u.eventually (eventually_gt_atTop 0)] with i hi
  exact (crocus_pass hi _ _).mp (q i)

end CollatzConjecture.Ceiling.LateParityMajority

namespace CollatzConjecture.Ceiling.LateParityMajority
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock
open HarmonicCentral (fir_dates)
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le excess_mono_list)
open StoppingDateMargin (certified_by_density)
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


lemma crocus_reverse (p : DensityList f)
    (q : ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1) (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, CrocusPass K N (fun _ => 8*crocusBits N) := by
  have a : Tendsto basinOneFraction atTop (𝓝 (f 1)) := p 1
  have e : f 1 = 1 := by
    have g := (crocus_lower a 0).mp (crocus_flexible.mpr q)
    have h := le_of_tendsto' a fun n => prob_le n _
    linarith only [g,h]
  have v := crocus_subsequence (D:=id) p tendsto_id
    (dates:=fun N _ => 8*crocusBits N) (fun _ _ _ _ => le_rfl)
  rw [e] at v
  have z := ((v.const_sub 1).pow 2).const_mul (2*(branches K:ℝ))
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at z
  filter_upwards [eventually_gt_atTop 0,z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with N l h
  exact (crocus_pass l _ _).mpr h.le

theorem crocus_magnet :
    (∀ K ≥ 16, ∀ A : ℕ, ∃ N ≥ A, ∃ dates : ℕ → ℕ,
      CrocusLong N dates ∧ CrocusPass K N dates) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨f,p⟩ := density_list
  constructor
  · intro h
    apply (target_test p).mp
    intro K
    have b := le_max_left 16 K
    exact sub_nonpos.mp ((excess_mono_list f (le_max_right 16 K)).trans
      (crocus_sign p b (h _ b)))
  intro h K _ A
  obtain ⟨N,l,v⟩ := ((eventually_ge_atTop A).and (crocus_reverse p h K)).exists
  exact ⟨N,l,_,fun _ _ _ => le_rfl,v⟩

end CollatzConjecture.Ceiling.LateParityMajority
