import Collatz.Community.Ledger.FreeDeletionReserve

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
# Summable powers above 19/20 for actual merger fractions

Continue Anton Shakov's component savings program (n-9dee0c0f3f).
Use FreeDeletionReserve, LinearCallerSavings and the unconditional
sesame_tail bound from FreeLabelSavings.

* salsify_power. Every real power p > 19/20 of the maximum one-step
  deletion fraction is summable.
* salsify_series. So are the p-th powers of the newly closed caller
  fractions, with arbitrary samples and nondecreasing resolutions.
* burnet_cap and burnet_count. For all natural m and l the sum of
  the prices capped at 2^(-20(m+2)l) is at most B(m)*2^(-ml).
  In particular at most B(m)*2^((19m+40)l) reach the cap.

Separate the steps that lose a minimum below 2^(20j), j=(m+2)l.
Count the low minima at their first eligible stage. For other steps
mark only high classes that double or cross the threshold. In prefix
bands up to D=2^l use the rarity of the high minimum locally. From
D on, transfer the whole remaining count from a common arbitrarily
large prefix, compare it at D in reverse, then use the summable
link argument with inverse power m+4. The resulting total charge
above the threshold is at most a constant times 2^(-ml).

No claim at 19/20 or about the needed supply of actual mergers.
-/

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- A low minimum already inside this ceiling disappears. -/
def LindenLow (j k : ℕ) :=
  ∃ x < cragH j, x < 2^k ∧ cardamomRoot k x = x ∧ cardamomRoot (k+1) x ≠ x

/-- Charge a high opening class if it doubles in mass or enters
the low set. Entry into the low set occurs at most once. -/
def LindenMark (j k x : ℕ) :=
  SesameHigh k j x ∧ (CicelyMark k (k+1) x ∨ ¬ SesameHigh (k+1) j x)

lemma linden_mono (h : k ≤ i) (x : ℕ) : cardamomRoot i x ≤ cardamomRoot k x :=
  cardamom_le (cardamom_mono h (cardamom_true k x))

lemma linden_high (h : k ≤ i) (u : SesameHigh i j x) : SesameHigh k j x :=
  le_trans u (linden_mono h x)

lemma linden_free (j k : ℕ) : CarobFree k (LindenMark j k) := by
  intro x y g
  simp only [LindenMark,SesameHigh,cardamom_eq g,cardamom_eq (cardamom_mono (Nat.le_succ k) g),
    cicely_free (Nat.le_succ k) _ _ g]

lemma linden_keep (l : ¬LindenLow j k) (v : x < 2^k) (e : ¬ SesameHigh k j x) :
    cardamomRoot (k+1) x = cardamomRoot k x := by
  have t := cardamom_fixed k x
  have z : cardamomRoot (k+1) (cardamomRoot k x) = cardamomRoot k x := by
    by_contra g
    exact l ⟨_,lt_of_not_ge e,(cardamom_self k x).trans_lt v,t,g⟩
  exact (endive_older (Nat.le_succ k) t).symm.trans z

lemma linden_cover (l : ¬LindenLow j k) (b : N < 2^k) :
    endiveMin k (k+1) N ≤ (population (LindenMark j k) N).card := by
  refine endive_le (fun _ z => (crest_pop.mp z).1) ?_
  intro x a b₁ y c b₂ e
  have u := ((mem_Icc.mp a).2).trans_lt b
  have v := ((mem_Icc.mp c).2).trans_lt b
  have m : ¬LindenMark j k x := fun t => b₁ (crest_pop.mpr ⟨a,t⟩)
  have n : ¬LindenMark j k y := fun t => b₂ (crest_pop.mpr ⟨c,t⟩)
  by_contra f
  by_cases z : SesameHigh (k+1) j x
  · have w : SesameHigh (k+1) j y := by unfold SesameHigh;rw [← e];exact z
    rcases cicely_split (Nat.le_succ k) f e with p|p
    · exact m ⟨linden_high (Nat.le_succ k) z,Or.inl p⟩
    exact n ⟨linden_high (Nat.le_succ k) w,Or.inl p⟩
  have w : ¬SesameHigh (k+1) j y := by unfold SesameHigh;rw [← e];exact z
  exact f ((linden_keep l u (fun h => m ⟨h,Or.inr z⟩)).symm.trans
    (e.trans (linden_keep l v (fun h => n ⟨h,Or.inr w⟩))))

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

noncomputable def lindenFlag (j k x : ℕ) : ℕ :=
  if LindenMark j k x then 1 else 0

noncomputable def lindenCount (j : ℕ) (S : Finset ℕ) (x : ℕ) :=
  ∑ k ∈ S, lindenFlag j k x

lemma linden_once (j x : ℕ) (S : Finset ℕ) :
    (S.filter fun i => SesameHigh i j x ∧ ¬SesameHigh (i+1) j x).card ≤ 1 := by
  apply card_le_one.mpr
  intro i e k t
  obtain ⟨_,u,v⟩ := mem_filter.mp e
  obtain ⟨_,a,b⟩ := mem_filter.mp t
  rcases lt_trichotomy i k with l|l|l
  · exact (v (linden_high l a)).elim
  · exact l
  exact (b (linden_high l u)).elim

lemma linden_cap (h : x < 2^d) (j : ℕ) (S : Finset ℕ) :
    lindenCount j S x ≤ 2*(d+1)+1 := by
  refine le_trans ?_ (Nat.add_le_add (cicely_cap monotone_id h S) (linden_once j x S))
  rw [card_filter,cicelyCount,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold lindenFlag cicelyFlag
  simp only [id_eq]
  split
  · rename_i e
    unfold LindenMark at e
    rcases e.2 with z|z
    · simp [z]
    simp [e.1,z]
  exact Nat.zero_le _

lemma linden_read (l : ∀ i ∈ S, k ≤ i) (g : CardamomFree k x y) (j : ℕ) :
    lindenCount j S x = lindenCount j S y := by
  apply sum_congr rfl
  intro i r
  have h := linden_free j i _ _ (cardamom_mono (l i r) g)
  simp only [lindenFlag,h]

lemma linden_low (l : ∀ i ∈ S, k ≤ i) (g : ¬ SesameHigh k j x) :
    lindenCount j S x = 0 := by
  apply sum_eq_zero
  intro i r
  exact ite_eq_right fun e => g (linden_high (l i r) e.1)

lemma linden_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ j k N : ℕ, N < 2^k →
      positiveStartsFraction (SesameHigh k j) N ≤ B/2^j := by
  obtain ⟨B,h,v⟩ := sesame_tail
  refine ⟨B,h,?_⟩
  intro j k N s
  rcases le_total (20*j) k with a|a
  · exact v j k N a s
  have t : population (SesameHigh k j) N = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x e
    obtain ⟨m,l⟩ := crest_pop.mp e
    exact ((mem_Icc.mp m).2.trans_lt s).not_ge ((Nat.pow_le_pow_right (by decide)
      a).trans (l.trans (cardamom_self k x)))
  rw [← population_rate,t,card_empty,Nat.cast_zero,zero_div]
  positivity

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

theorem linden_uniform (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℕ, PurslaneCompare d (B/((d:ℝ)+1)^(m+4)) := by
  obtain ⟨B,h,t⟩ := purslane_transfer (m+4)
  obtain ⟨D,s⟩ := eventually_atTop.mp (t.and (eventually_ge_atTop 1))
  let C := (240*((D:ℝ)+1))^(m+4)
  have p : 0 < C := by unfold C;positivity
  refine ⟨C+B*480^(m+4),by positivity,?_⟩
  intro d
  let j := d/240
  by_cases a : D ≤ j
  · have l := (s j a).2
    have e : (d:ℝ)+1 ≤ 480*j := by
      exact_mod_cast (show d+1 ≤ 480*j by dsimp [j] at *;omega)
    apply purslane_more ((s j a).1 d rfl)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ B*(480*(j:ℝ))^(m+4) := by gcongr
      _ = B*480^(m+4)*(j:ℝ)^(m+4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left p.le) (by positivity)
  have e : (d:ℝ)+1 ≤ 240*((D:ℝ)+1) := by
    exact_mod_cast (show d+1 ≤ 240*(D+1) by dsimp [j] at a;omega)
  apply purslane_more (purslane_one d)
  rw [le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_left₀ (by positivity) e _).trans (le_add_of_nonneg_right (by positivity))

lemma linden_scale (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ l d : ℕ, 2^l ≤ d →
      PurslaneCompare d (purslaneError (B/2^(m*l)) d) := by
  obtain ⟨B,h,v⟩ := linden_uniform m
  refine ⟨B,h,?_⟩
  intro l d s
  apply purslane_more (v d)
  have f : (2:ℝ)^l ≤ (d:ℝ)+1 := by exact_mod_cast s.trans (Nat.le_succ d)
  rw [purslaneError,pow_add,← div_div]
  rw [Nat.mul_comm m l,pow_mul]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left h.le (by positivity) (pow_le_pow_left₀ (by positivity) f _))
    (by positivity)

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma linden_local {C : ℝ} (p : positiveStartsFraction (SesameHigh (d+1) j) (purslaneX d) ≤ C)
    (l : ∀ i ∈ S, d+1 ≤ i) :
    purslaneAvg (lindenCount j S) (purslaneX d) ≤ 2*purslaneCap d*C := by
  let f (x) := if SesameHigh (d+1) j x then 2*purslaneCap d else 0
  have t : purslaneAvg (lindenCount j S) (purslaneX d) ≤ purslaneAvg f (purslaneX d) := by
    refine div_le_div_of_nonneg_right (sum_le_sum (fun x e => Nat.cast_le.mpr ?_)) (by positivity)
    unfold f
    split
    · exact (linden_cap ((mem_Icc.mp e).2.trans_lt (purslane_size d).2) j S).trans
        (by unfold purslaneCap;omega)
    rename_i h
    exact (linden_low l h).le
  refine t.trans ?_
  rw [show purslaneAvg f _ = _ from purslane_freq (SesameHigh (d+1) j) _ (purslaneX d)]
  push_cast
  exact mul_le_mul_of_nonneg_left p (by positivity)

lemma linden_law (j : ℕ) (l : ∀ i ∈ S, d+1 ≤ i)
    (h : PurslaneCompare d (purslaneError B d)) (s : 2^d ≤ M) :
    purslaneAvg (lindenCount j S) (purslaneX d) ≤
      2*purslaneAvg (fun x => lindenCount j S (purslaneY d x)) M + 2*purslaneFee B d ∧
    purslaneAvg (fun x => lindenCount j S (purslaneY d x)) M ≤
      2*purslaneAvg (lindenCount j S) (purslaneX d) + 2*purslaneFee B d := by
  let f := lindenCount j S
  let r := 2*purslaneCap d
  have v (x) (a : x ∈ Icc 1 (purslaneX d)) : f x ≤ r :=
    (linden_cap ((mem_Icc.mp a).2.trans_lt (purslane_size d).2) j S).trans
      (by unfold r purslaneCap;omega)
  have w (x) (_ : x ∈ Icc 1 M) : f (purslaneY d x) ≤ r :=
    (linden_cap (purslane_small d x) j S).trans (by unfold r purslaneCap;omega)
  let a i := positiveStartsFraction (fun x => i < f x) (purslaneX d)
  let b i := positiveStartsFraction (fun x => i < f (purslaneY d x)) M
  have e (i : ℕ) : a i ≤ 2*b i + purslaneError B d ∧ b i ≤ 2*a i + purslaneError B d := by
    refine h M s _ _ ?_ ?_
    · intro x z
      simp only [purslaneY,purslane_step ((purslane_bounds d).2.2.trans z)]
    intro x z u
    rw [show f x = f (purslaneY d x) from linden_read l (purslane_free z u).1 j]
  have z := sum_le_sum (s:=range r) fun i _ => (e i).1
  have q := sum_le_sum (s:=range r) fun i _ => (e i).2
  have t : ∑ i ∈ range r, a i = purslaneAvg f (purslaneX d) := purslane_levels _ v
  have y : ∑ i ∈ range r, b i = purslaneAvg (fun x => f (purslaneY d x)) M :=
    purslane_levels _ w
  have c : (r:ℝ)*purslaneError B d = 2*purslaneFee B d := by
    unfold r purslaneFee
    push_cast
    ring
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,t,y,c] at z q
  exact ⟨z,q⟩

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma linden_shift (j : ℕ) (l : ∀ i ∈ S, d+1 ≤ i)
    (h : PurslaneCompare d (purslaneError B d)) (s : 2^d ≤ M) :
    purslaneAvg (fun x => lindenCount j S (purslaneY (d+1) x)) M ≤
      purslaneAvg (fun x => lindenCount j S (purslaneY d x)) M + 2*purslaneFee B d := by
  let f := lindenCount j S
  let r (x : ℕ) := if PurslaneBreak d x then 2*purslaneCap d else 0
  have t (x : ℕ) : f (purslaneY (d+1) x) ≤ f (purslaneY d x) + r x := by
    unfold r
    split
    · refine (linden_cap (purslane_small (d+1) x) j S).trans ?_
      unfold purslaneCap
      omega
    rename_i e
    have q := linden_read l (not_not.mp e) j
    exact le_of_eq (by rw [add_zero];exact q.symm)
  refine (purslane_le t M).trans ?_
  rw [purslane_add _ r]
  apply add_le_add le_rfl
  rw [show purslaneAvg r M = _ from purslane_freq (PurslaneBreak d) _ M,purslaneFee,
    ← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_left (purslane_link h s) (by positivity)

lemma linden_band {v : ℕ → ℕ} (a : ∀ i ∈ S, 0 < v i) (j d : ℕ) :
    ∑ i ∈ fenugreekBand v S d, positiveStartsFraction (LindenMark j i) (v i) ≤
      2*purslaneAvg (lindenCount j (fenugreekBand v S d)) (purslaneX d) := by
  have t (i : ℕ) (e : i ∈ fenugreekBand v S d) :
      positiveStartsFraction (LindenMark j i) (v i) ≤
        2*positiveStartsFraction (LindenMark j i) (purslaneX d) := by
    obtain ⟨z,r⟩ := mem_filter.mp e
    have p := a i z
    have l : 2^d ≤ v i := by rw [← r,Nat.log2_eq_log_two];exact Nat.pow_log_le_self _ p.ne'
    have h := Nat.lt_log2_self (n:=v i)
    rw [r] at h
    let P := LindenMark j i
    have g : population P (v i) ⊆ population P (purslaneX d) := by
      intro x w
      obtain ⟨m,u⟩ := crest_pop.mp w
      exact crest_pop.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp m).1,(mem_Icc.mp m).2.trans
        (by unfold purslaneX;omega)⟩,u⟩
    have y : 0 < purslaneX d := lt_of_lt_of_le (by positivity) (purslane_size d).1
    have b : (purslaneX d:ℝ) ≤ 2*v i := by
      have := (purslane_size d).2
      rw [pow_succ] at this
      exact_mod_cast (show purslaneX d ≤ 2*v i by omega)
    rw [← population_rate,← population_rate,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ ((population P (purslaneX d)).card:ℝ)*(2*v i) :=
        mul_le_mul (by exact_mod_cast card_le_card g) b (by positivity) (by positivity)
      _ = _ := by unfold P;ring
  refine (sum_le_sum t).trans_eq ?_
  rw [← mul_sum]
  simp_rw [← purslane_ind]
  exact congrArg (fun z : ℝ => 2*z)
    (purslane_swap (lindenFlag j) (fenugreekBand v S d) (purslaneX d))

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

noncomputable def lindenGroup (j : ℕ) (v : ℕ → ℕ) (S : Finset ℕ) (d : ℕ) :=
  ∑ i ∈ fenugreekBand v S d, positiveStartsFraction (LindenMark j i) (v i)

noncomputable def lindenFuture (j : ℕ) (v : ℕ → ℕ) (S : Finset ℕ) (M d : ℕ) :=
  purslaneAvg (fun x => lindenCount j (fenugreekTail v S d) (purslaneY d x)) M

lemma linden_split {v : ℕ → ℕ} (j : ℕ) (S : Finset ℕ) (d x : ℕ) :
    lindenCount j (fenugreekBand v S d) x + lindenCount j (fenugreekTail v S (d+1)) x =
      lindenCount j (fenugreekTail v S d) x := by
  unfold lindenCount fenugreekBand fenugreekTail
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : (v i).log2 = d
  · simp [e]
  have t : d+1 ≤ (v i).log2 ↔ d ≤ (v i).log2 := by omega
  simp [e,t]

lemma linden_band_bound {v : ℕ → ℕ} (a : ∀ i ∈ S, 0 < v i) (b : ∀ i ∈ S, v i < 2^i) (d : ℕ) :
    ∀ i ∈ fenugreekBand v S d, d+1 ≤ i := by
  intro i r
  obtain ⟨e,z⟩ := mem_filter.mp r
  rw [← z]
  exact (Nat.log2_lt (a i e).ne').mpr (b i e)

lemma linden_tail_bound {v : ℕ → ℕ} (a : ∀ i ∈ S, 0 < v i) (b : ∀ i ∈ S, v i < 2^i) (d : ℕ) :
    ∀ i ∈ fenugreekTail v S d, d+1 ≤ i := by
  intro i r
  obtain ⟨e,z⟩ := mem_filter.mp r
  exact Nat.succ_le_of_lt (z.trans_lt ((Nat.log2_lt (a i e).ne').mpr (b i e)))

lemma linden_small {v : ℕ → ℕ} (a : ∀ i ∈ S, 0 < v i) (b : ∀ i ∈ S, v i < 2^i)
    (t : positiveStartsFraction (SesameHigh (d+1) j) (purslaneX d) ≤ C) :
    lindenGroup j v S d ≤ 4*purslaneCap d*C := by
  have u := linden_band a j d
  have r := linden_local t (linden_band_bound a b d)
  unfold lindenGroup
  linarith only [u,r]

lemma linden_start {v : ℕ → ℕ} (a : ∀ i ∈ S, 0 < v i) (b : ∀ i ∈ S, v i < 2^i)
    (t : positiveStartsFraction (SesameHigh (d+1) j) (purslaneX d) ≤ C)
    (h : PurslaneCompare d (purslaneError B d)) (s : 2^d ≤ M) :
    lindenFuture j v S M d ≤ 4*purslaneCap d*C+2*purslaneFee B d := by
  have r := linden_local t (linden_tail_bound a b d)
  have f := (linden_law j (linden_tail_bound a b d) h s).2
  unfold lindenFuture
  linarith only [r,f]

lemma linden_step {v : ℕ → ℕ} (a : ∀ i ∈ S, 0 < v i) (b : ∀ i ∈ S, v i < 2^i)
    (h : PurslaneCompare d (purslaneError B d)) (s : 2^d ≤ M) (j : ℕ) :
    lindenGroup j v S d ≤
      4*(lindenFuture j v S M d - lindenFuture j v S M (d+1)) + 12*purslaneFee B d := by
  have v₁ := linden_band a j d
  have v₂ := (linden_law j (linden_band_bound a b d) h s).1
  have v₃ := linden_shift j (S:=fenugreekTail v S (d+1))
    (fun i r => (Nat.le_succ _).trans (linden_tail_bound a b (d+1) i r)) h s
  have r := purslane_add
    (fun x => lindenCount j (fenugreekBand v S d) (purslaneY d x))
    (fun x => lindenCount j (fenugreekTail v S (d+1)) (purslaneY d x)) M
  simp only [linden_split] at r
  unfold lindenFuture lindenGroup
  linarith only [v₁,v₂,v₃,r]

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

noncomputable def lindenSum := ∑' d, purslaneFee 1 d

lemma linden_sum : 0 ≤ lindenSum :=
  tsum_nonneg (purslane_fee zero_le_one).1

lemma linden_charge (h : 0 ≤ B) (S : Finset ℕ) :
    ∑ d ∈ S, purslaneFee B d ≤ B*lindenSum := by
  obtain ⟨p,t⟩ := purslane_fee zero_le_one
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (t.sum_le_tsum S (fun i _ => p i)) h)
  rw [mul_sum]
  exact sum_le_sum fun i _ => le_of_eq (by unfold purslaneFee purslaneError;ring)

lemma linden_high_sum {v : ℕ → ℕ} (a : ∀ i ∈ S, 0 < v i) (b : ∀ i ∈ S, v i < 2^i)
    (t : ∀ d, positiveStartsFraction (SesameHigh (d+1) j) (purslaneX d) ≤ C)
    (h : ∀ d ≥ D, PurslaneCompare d (purslaneError B d)) (e : 0 ≤ B) (L : ℕ) :
    ∑ d ∈ range L, lindenGroup j v S (D+d) ≤
      16*purslaneCap D*C + 20*B*lindenSum := by
  let M := (2:ℕ)^(D+L)
  let F (i : ℕ) := lindenFuture j v S M (D+i)
  have f : F 0 ≤ 4*purslaneCap D*C+2*purslaneFee B D :=
    linden_start a b (t D) (h D le_rfl) (Nat.pow_le_pow_right (by decide) (by omega))
  have g : 0 ≤ F L := purslane_pos _ _
  have q : ∑ d ∈ range L, purslaneFee B (D+d) ≤ B*lindenSum := by
    have r := linden_charge e ((range L).image (fun i => D+i))
    rwa [sum_image (by intro i _ k _ z;dsimp at z;omega)] at r
  have z : purslaneFee B D ≤ B*lindenSum := by simpa using linden_charge e {D}
  calc
    _ ≤ ∑ d ∈ range L, (4*(F d-F (d+1)) + 12*purslaneFee B (D+d)) := by
      apply sum_le_sum
      intro i w
      exact linden_step a b (h _ (Nat.le_add_right ..))
        (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (mem_range.mp w).le D)) j
    _ = 4*(F 0-F L) + 12*∑ d ∈ range L, purslaneFee B (D+d) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,sum_range_sub']
    _ ≤ _ := by linarith only [f,g,q,z]

lemma linden_window {v : ℕ → ℕ} (a : ∀ i ∈ S, 0 < v i) (b : ∀ i ∈ S, v i < 2^i)
    (t : ∀ d, positiveStartsFraction (SesameHigh (d+1) j) (purslaneX d) ≤ C)
    (h : ∀ d ≥ D, PurslaneCompare d (purslaneError B d)) (e : 0 ≤ B)
    (p : 0 ≤ C) (z : 1 ≤ D) :
    ∑ i ∈ S, positiveStartsFraction (LindenMark j i) (v i) ≤
      120*(D:ℝ)^2*C + 20*B*lindenSum := by
  let L := S.sup (fun i => (v i).log2) + 1
  have f (i) (w : i ∈ S) : (v i).log2 ∈ range (D+L) := by
    have : (v i).log2 < L := Nat.lt_succ_of_le (le_sup (f:=fun i => (v i).log2) w)
    exact mem_range.mpr (by omega)
  have l : ∑ d ∈ range D, lindenGroup j v S d ≤ (D:ℝ)*(4*purslaneCap D*C) := by
    have w (d) (u : d ∈ range D) : lindenGroup j v S d ≤ 4*purslaneCap D*C := by
      have l : purslaneCap d ≤ purslaneCap D := by
        have := mem_range.mp u
        unfold purslaneCap
        omega
      exact (linden_small a b (t d)).trans (by gcongr)
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum w
  have u := linden_high_sum a b t h e L
  have r : 1 ≤ (D:ℝ) := by exact_mod_cast z
  have w : (purslaneCap D:ℝ) ≤ 6*(D:ℝ) := by
    unfold purslaneCap
    push_cast
    linarith
  calc
    _ = ∑ d ∈ range (D+L), lindenGroup j v S d :=
      (sum_fiberwise_of_maps_to f _).symm
    _ ≤ _ := by
      rw [sum_range_add]
      refine (add_le_add l u).trans ?_
      have y := mul_le_mul_of_nonneg_right w p
      linarith only [y,mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (D:ℝ)),
        mul_le_mul_of_nonneg_right (show (D:ℝ) ≤ (D:ℝ)^2 by nlinarith) p]

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma linden_estimate (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ l : ℕ, ∀ v : ℕ → ℕ, ∀ S : Finset ℕ,
      (∀ i ∈ S, 0 < v i) → (∀ i ∈ S, v i < 2^i) →
      ∑ i ∈ S, positiveStartsFraction (LindenMark ((m+2)*l) i) (v i) ≤ B/2^(m*l) := by
  obtain ⟨B,h,u⟩ := linden_scale m
  obtain ⟨C,c,t⟩ := linden_tail
  have := linden_sum
  refine ⟨120*C+20*B*lindenSum,by positivity,?_⟩
  intro l v S a b
  have w (d) := t ((m+2)*l) _ _ (purslane_size d).2
  refine (linden_window a b w (u l) (by positivity) (by positivity)
    (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))).trans_eq ?_
  push_cast
  rw [Nat.add_mul,pow_add,Nat.mul_comm 2 l,pow_mul]
  field_simp
  ring

/-- Drop every step which loses a low eligible minimum. The sum of
the remaining worst deletion prices has a power tail. -/
theorem linden_savings (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ l : ℕ, ∀ S : Finset ℕ,
      (∀ i ∈ S, ¬LindenLow ((m+2)*l) i) → ∑ i ∈ S, endivePrice i ≤ B/2^(m*l) := by
  obtain ⟨B,h,t⟩ := linden_estimate m
  refine ⟨B,h,?_⟩
  intro l S a
  have f (i : ℕ) : ∃ n < 2^i, endivePrice i = endiveRatio i (i+1) n := by
    obtain ⟨N,z,w⟩ := exists_mem_eq_sup' (endive_nonempty i) (endiveRatio i (i+1))
    exact ⟨N,mem_range.mp z,w⟩
  choose v r w using f
  let A := S.filter fun i => 0 < v i
  have q : ∑ i ∈ S, endivePrice i = ∑ i ∈ A, endivePrice i := by
    symm
    refine sum_subset (filter_subset ..) ?_
    intro i e z
    have d : v i = 0 := Nat.eq_zero_of_not_pos fun s => z (mem_filter.mpr ⟨e,s⟩)
    simp [w i,endiveRatio,d]
  rw [q]
  refine le_trans ?_ (t l v A (fun _ z => (mem_filter.mp z).2) (fun i _ => r i))
  refine sum_le_sum ?_
  intro i e
  rw [w i,endiveRatio,← population_rate]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (linden_cover (a i (mem_filter.mp e).1) (r i))) (by positivity)

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- Old labels fixed at the ceiling whose exponent is exactly 20j.
Include zero in this count to simplify the first band. -/
noncomputable def burnetHeads (j : ℕ) :=
  (range (cragH j)).filter fun x => cardamomRoot (20*j) x = x

lemma burnet_split (j : ℕ) :
    burnetHeads (j+1) ⊆ burnetHeads j ∪
      population (SesameHigh (20*(j+1)) j) (cragH (j+1)-1) := by
  intro x e
  obtain ⟨h,t⟩ := mem_filter.mp e
  have v := mem_range.mp h
  by_cases a : x < cragH j
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr a,cardamom_low (by omega) t⟩)
  have w : 0 < cragH j := by unfold cragH;positivity
  exact mem_union_right _ (crest_pop.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by
    unfold SesameHigh
    rw [t]
    exact le_of_not_gt a⟩)

lemma burnet_power (j : ℕ) :
    (cragH (j+1):ℝ) = 2^(19*j)*2^j*2^20 := by
  unfold cragH
  push_cast
  rw [← pow_add,← pow_add,show 20*(j+1)=19*j+j+20 by omega]

lemma burnet_heads :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, ((burnetHeads j).card:ℝ) ≤ B*2^(19*j) := by
  obtain ⟨B,h,t⟩ := linden_tail
  let C := B*2^20 + 1
  have u : 0 < C := by unfold C;positivity
  refine ⟨C,u,?_⟩
  intro j
  induction j with
  | zero =>
    have q := card_filter_le (s:=range (cragH 0)) (fun x => cardamomRoot (20*0) x = x)
    rw [card_range,cragH] at q
    have d : (burnetHeads 0).card ≤ 1 := by simpa [burnetHeads,cragH] using q
    have z : ((burnetHeads 0).card:ℝ) ≤ 1 := by exact_mod_cast d
    simp only [Nat.mul_zero,pow_zero,mul_one]
    unfold C
    linarith
  | succ j ih =>
    let N := cragH (j+1)-1
    let P := SesameHigh (20*(j+1)) j
    have e : 1 < cragH (j+1) := one_lt_pow₀ (by decide : (1:ℕ) < 2) (by omega)
    have f : ((population P N).card:ℝ) ≤ B*2^20*2^(19*j) := by
      have z := t j (20*(j+1)) N (show N < cragH (j+1) by unfold N;omega)
      have v : 0 < N := by unfold N;omega
      rw [← population_rate,div_le_iff₀ (by positivity)] at z
      refine z.trans ?_
      calc
        _ ≤ B/(2:ℝ)^j*(cragH (j+1):ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity)
        _ = _ := by rw [burnet_power];field_simp
    have a : ((burnetHeads (j+1)).card:ℝ) ≤
        (burnetHeads j).card + ((population P N).card:ℝ) := by
      exact_mod_cast (card_le_card (burnet_split j)).trans (card_union_le ..)
    rw [Nat.mul_succ,pow_add]
    have z := mul_le_mul_of_nonneg_right (show B*2^20 ≤ C by unfold C;linarith)
      (by positivity : 0 ≤ (2:ℝ)^(19*j))
    linarith only [a,ih,f,z,mul_pos u (by positivity : 0 < (2:ℝ)^(19*j))]

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma burnet_unique {i : ℕ} (a : cardamomRoot i x = x)
    (b : cardamomRoot (i+1) x ≠ x) (c : cardamomRoot k x = x)
    (d : cardamomRoot (k+1) x ≠ x) : i = k := by
  rcases lt_trichotomy i k with l|l|l
  · exact (b (cardamom_low l c)).elim
  · exact l
  exact (d (cardamom_low l a)).elim

lemma burnet_inj (a : ∀ i ∈ S, LindenLow j i) (h : ∀ i ∈ S, 20*j ≤ i) :
    S.card ≤ (burnetHeads j).card := by
  have t : ∀ i ∈ S, ∃ x ∈ burnetHeads j,
      cardamomRoot i x = x ∧ cardamomRoot (i+1) x ≠ x := by
    intro i e
    obtain ⟨x,b,_,l,r⟩ := a i e
    exact ⟨x,mem_filter.mpr ⟨mem_range.mpr b,cardamom_low (h i e) l⟩,l,r⟩
  choose! f g using t
  refine card_le_card_of_injOn f (fun i e => (g i e).1) ?_
  intro i e k m l
  obtain ⟨p,q⟩ := (g i e).2
  rw [l] at p q
  exact burnet_unique p q (g k m).2.1 (g k m).2.2

theorem burnet_low :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, ∀ S : Finset ℕ,
      (∀ i ∈ S, LindenLow j i) → (S.card:ℝ) ≤ B*2^(19*j) := by
  obtain ⟨B,h,v⟩ := burnet_heads
  refine ⟨B+20,by positivity,?_⟩
  intro j S a
  let R := S.filter fun i => 20*j ≤ i
  have d : R.card ≤ (burnetHeads j).card :=
    burnet_inj (fun i e => a i (mem_filter.mp e).1) (fun i e => (mem_filter.mp e).2)
  have f : (S \ R).card ≤ 20*j := by
    rw [← card_range (20*j)]
    apply card_le_card
    intro i z
    obtain ⟨e,l⟩ := mem_sdiff.mp z
    exact mem_range.mpr (lt_of_not_ge (fun u => l (mem_filter.mpr ⟨e,u⟩)))
  have l : (S \ R).card + R.card = S.card := card_sdiff_add_card_eq_card (filter_subset ..)
  have t : (S.card:ℝ) ≤ (burnetHeads j).card+20*(j:ℝ) := by
    exact_mod_cast (show S.card ≤ (burnetHeads j).card+20*j by omega)
  have p : (j:ℝ) ≤ 2^(19*j) := by
    exact_mod_cast (show j ≤ 2^(19*j) from (Nat.lt_two_pow_self (n:=j)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  linarith only [v j,t,p]

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- A bound for the sum after applying the same small cap to
each price. The exceptional steps use the cap, the remaining ones
use the high-minimum estimate. -/
theorem burnet_cap (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ l : ℕ, ∀ S : Finset ℕ,
      ∑ i ∈ S, min (endivePrice i) (1/(2:ℝ)^(20*((m+2)*l))) ≤ B/2^(m*l) := by
  obtain ⟨B,h,v⟩ := linden_savings m
  obtain ⟨C,c,w⟩ := burnet_low
  refine ⟨B+C,by positivity,?_⟩
  intro l S
  let j := (m+2)*l
  let t := 1/(2:ℝ)^(20*j)
  let A := S.filter (LindenLow j)
  have f : ∑ i ∈ S \ A, min (endivePrice i) t ≤ B/2^(m*l) := by
    refine le_trans (sum_le_sum (fun _ _ => min_le_left _ _)) (v l _ ?_)
    intro i e d
    obtain ⟨g,u⟩ := mem_sdiff.mp e
    exact u (mem_filter.mpr ⟨g,d⟩)
  have b : ∑ i ∈ A, min (endivePrice i) t ≤ C/2^(m*l) := by
    have d := w j A (fun _ e => (mem_filter.mp e).2)
    calc
      _ ≤ ∑ _i ∈ A, t := sum_le_sum (fun _ _ => min_le_right _ _)
      _ = (A.card:ℝ)*t := by rw [sum_const,nsmul_eq_mul]
      _ ≤ C*2^(19*j)*t := mul_le_mul_of_nonneg_right d (by unfold t;positivity)
      _ = C/2^j := by
        unfold t
        rw [show 20*j=19*j+j by omega,pow_add]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_left c.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by unfold j;nlinarith))
  rw [← sum_sdiff (show A ⊆ S from filter_subset ..),add_div]
  exact add_le_add f b

theorem burnet_count (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ l : ℕ, ∀ S : Finset ℕ,
      (∀ i ∈ S, 1/(2:ℝ)^(20*((m+2)*l)) ≤ endivePrice i) →
        (S.card:ℝ) ≤ B*2^((19*m+40)*l) := by
  obtain ⟨B,h,v⟩ := burnet_cap m
  refine ⟨B,h,?_⟩
  intro l S t
  have g := v l S
  rw [sum_congr rfl (fun i e => min_eq_right (t i e)),sum_const,nsmul_eq_mul,
    mul_one_div,div_le_iff₀ (by positivity)] at g
  refine g.trans_eq ?_
  rw [show 20*((m+2)*l)=m*l+(19*m+40)*l by ring,pow_add,← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma salsify_unit (k : ℕ) : endivePrice k ≤ 1 := by
  obtain ⟨N,z,a⟩ := exists_mem_eq_sup' (endive_nonempty k) (endiveRatio k (k+1))
  rw [endivePrice,a,endiveRatio]
  refine le_trans ?_ (purslane_rate (CicelyMark k (k+1)) N).2
  rw [← population_rate]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (endive_mark (Nat.le_succ k) N))
    (by positivity)

lemma salsify_exponent {p : ℝ} (h : 19/20 < p) :
    ∃ m : ℕ, (2:ℝ)^(20*(m+2)) / ((2:ℝ)^(20*(m+2)))^p / 2^m < 1 := by
  obtain ⟨m,l⟩ := exists_nat_gt (40/(20*p-19))
  have g : 40 < (m:ℝ)*(20*p-19) := (div_lt_iff₀ (by linarith)).mp l
  have t : (2:ℝ)^(19*m+40) < ((2:ℝ)^(20*(m+2)))^p := by
    rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast (2:ℝ) (19*m+40)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    push_cast
    nlinarith
  refine ⟨m,?_⟩
  rw [div_lt_iff₀ (by positivity),one_mul,div_lt_iff₀ (by positivity)]
  have w := mul_lt_mul_of_pos_left t (by positivity : 0 < (2:ℝ)^m)
  rw [← pow_add,show m+(19*m+40)=20*(m+2) by ring] at w
  exact w

/-- Dominate a power by a finite sum of capped linear tests plus
one residual term, even when the input is zero. -/
lemma salsify_scale {p x U : ℝ} (h : 0 ≤ p) (e : 1 < U) (s : 0 ≤ x) (t : x ≤ 1)
    (n : ℕ) :
    x^p ≤ (∑ l ∈ range n, U*(U/U^p)^l*min x (1/U^l)) + ((U^p)⁻¹)^n := by
  have u : 0 < U := by linarith
  induction n with
  | zero =>
    simpa using Real.rpow_le_rpow s t h
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_or_gt x (1/U^(n+1)) with a|a
    · have f := Real.rpow_le_rpow s a h
      rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul u.le,
        mul_comm _ p,Real.rpow_mul_natCast u.le,← inv_pow] at f
      exact f.trans (le_add_of_nonneg_left (add_nonneg
        (sum_nonneg fun _ _ => by positivity) (by positivity)))
    have g : 1/U^(n+1) ≤ min x (1/U^n) :=
      le_min a.le (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ e.le (Nat.le_succ _)))
    have q : ((U^p)⁻¹)^n ≤ U*(U/U^p)^n*min x (1/U^n) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ U*(U/U^p)^n))
      rw [inv_pow,div_pow,pow_succ]
      field_simp
      exact le_rfl
    linarith only [ih,q,show 0 ≤ ((U^p)⁻¹)^(n+1) by positivity]

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma salsify_total {p U : ℝ} (h : 0 < p) (e : 1 < U)
    (l : U/U^p/2^m < 1) (c : 0 < B)
    (a : ∀ i : ℕ, ∀ S : Finset ℕ,
      ∑ k ∈ S, min (endivePrice k) (1/U^i) ≤ B/2^(m*i)) :
    Summable fun k => (endivePrice k)^p := by
  let r := U/U^p/2^m
  have t : 0 < U := by linarith
  have z : 0 ≤ r := by unfold r;positivity
  have w := summable_geometric_of_lt_one z l
  let C := U*B*∑' i : ℕ, r^i
  have f (i : ℕ) (S : Finset ℕ) :
      ∑ k ∈ S, U*(U/U^p)^i*min (endivePrice k) (1/U^i) ≤ U*B*r^i := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (a i S)
      (by positivity : 0 ≤ U*(U/U^p)^i)).trans_eq ?_
    unfold r
    rw [div_pow,pow_mul]
    ring
  refine summable_of_sum_range_le (c:=C) (fun k => Real.rpow_nonneg (endive_pos k) p) ?_
  intro n
  have u (N : ℕ) : ∑ k ∈ range n, (endivePrice k)^p ≤ C + (n:ℝ)*((U^p)⁻¹)^N := by
    refine le_trans (sum_le_sum (s:=range n)
      (fun i _ => salsify_scale h.le e (endive_pos i) (salsify_unit i) N)) ?_
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm]
    refine add_le_add ?_ le_rfl
    refine (sum_le_sum (s:=range N) fun i _ => f i (range n)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (w.sum_le_tsum (range N) (fun i _ => pow_nonneg z i))
      (by positivity)
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (U^p)⁻¹) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow e h))
  have g : Tendsto (fun N : ℕ => C + (n:ℝ)*((U^p)⁻¹)^N) atTop (𝓝 C) := by
    simpa using (v.const_mul (n:ℝ)).const_add C
  exact ge_of_tendsto' g u

/-- All powers strictly above 19/20 of the worst one-step deletion
fractions are summable, without any extra count hypothesis. -/
theorem salsify_power {p : ℝ} (h : 19/20 < p) :
    Summable fun k => (endivePrice k)^p := by
  obtain ⟨m,l⟩ := salsify_exponent h
  obtain ⟨B,c,v⟩ := burnet_cap m
  refine salsify_total (by linarith : 0 < p) (one_lt_pow₀ (by norm_num) (by omega)) l c ?_
  intro i S
  rw [← pow_mul,Nat.mul_assoc]
  exact v i S

end CollatzConjecture.Ceiling.SublinearMergerPowers

namespace CollatzConjecture.Ceiling.SublinearMergerPowers
open Finset Filter Topology InvariantDensity TaoDensity CommonOrbitTwentieth FreeDeletionReserve LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma salsify_drop (h : k ≤ j) : 0 ≤ endiveReserve k - endiveReserve j := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih => linarith only [ih,endive_cost j,endive_pos j]

noncomputable def salsifySpent (p : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, (endivePrice k)^p

lemma salsify_block {p : ℝ} (a : 0 < p) (b : p ≤ 1) (h : k ≤ j) :
    (endiveReserve k - endiveReserve j)^p ≤ salsifySpent p j - salsifySpent p k := by
  induction j, h using Nat.le_induction with
  | base =>
    simp [Real.zero_rpow a.ne']
  | succ j l ih =>
    have w : salsifySpent p (j+1) = salsifySpent p j + (endivePrice j)^p := sum_range_succ _ _
    have e : endiveReserve k - endiveReserve (j+1) =
        endiveReserve k - endiveReserve j + endivePrice j := by linarith only [endive_cost j]
    rw [e,w]
    exact (Real.rpow_add_le_add_rpow (salsify_drop l) (endive_pos j) a.le b).trans
      (by linarith only [ih])

theorem salsify_uniform {p : ℝ} (a : 19/20 < p) (b : p ≤ 1)
    {u : ℕ → ℕ} (h : Monotone u) (n : ℕ) :
    ∑ i ∈ range n, (endiveReserve (u i)-endiveReserve (u (i+1)))^p ≤
      ∑' k, (endivePrice k)^p := by
  refine le_trans (sum_le_sum (s:=range n) (fun i _ =>
    salsify_block (by linarith : 0 < p) b (h (Nat.le_succ i)))) ?_
  rw [sum_range_sub (fun i => salsifySpent p (u i))]
  have e (k) : 0 ≤ (endivePrice k)^p := Real.rpow_nonneg (endive_pos k) p
  exact (sub_le_self _ (sum_nonneg (fun k _ => e k))).trans
    ((salsify_power a).sum_le_tsum (range (u n)) (fun k _ => e k))

theorem salsify_series {p : ℝ} (a : 19/20 < p) {u v : ℕ → ℕ}
    (h : Monotone u) (b : ∀ i, 9*v i ≤ 2^u i) :
    Summable fun i => (positiveStartsFraction (NigellaClosed (u i) (u (i+1))) (v i))^p := by
  rcases le_total p 1 with l|l
  · have e : 0 ≤ p := by linarith
    refine summable_of_sum_range_le (c:=(8:ℝ)^p*∑' k, (endivePrice k)^p)
      (fun i => Real.rpow_nonneg (purslane_rate ..).1 p) ?_
    intro n
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (salsify_uniform a l h n)
      (by positivity : 0 ≤ (8:ℝ)^p))
    rw [mul_sum]
    refine sum_le_sum ?_
    intro i _
    have t := h (Nat.le_succ i)
    rw [← Real.mul_rpow (by norm_num) (salsify_drop t)]
    exact Real.rpow_le_rpow (purslane_rate ..).1 (endive_credit t (b i)) e
  refine (fenugreek_series h b).of_nonneg_of_le (fun _ =>
    Real.rpow_nonneg (purslane_rate ..).1 _) ?_
  intro i
  obtain ⟨r,s⟩ := purslane_rate (NigellaClosed (u i) (u (i+1))) (v i)
  exact Real.rpow_le_self_of_le_one r s l

end CollatzConjecture.Ceiling.SublinearMergerPowers
