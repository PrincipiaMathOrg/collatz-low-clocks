import Collatz.Community.Ledger.PermanentComponentFees
import Collatz.Community.Ledger.MovingArrowThreshold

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
# Caller counts pay for component savings, with the twentieth power

Anton, Findings n-9dee0c0f3f and n-2f8cc9159b. Use the same free
graph as CallerMinimumCharge. Reuses MovingArrowThreshold (record
minima, Beryl price and pullback), DiagonalVisibility (TimedFall)
and the CommonOrbitTwentieth transfer. Replaces the preliminary
70th power in the 27 December #general discussion by the 20th.

* sesame_high. For every N < 2^k the fraction of inputs through N
  whose free minimum is at least a>1 is at most B*a^(-1/20).
  From each record y, all 20s steps are free when 20s<=k. Either
  the new record is at most y/2, or we meet a rare parity block.
  For large samples use the first entry below 2^(80s).
* nigella_saving. If 9*(N+1)<=4*2^L and L<=k<=j, a fraction p of
  changed labels among the first N starts gives
            p^20 <= B*(C(L,k)-C(L,j)).
* nigella_credit. For any N with 9N<=2^L the same estimate up to a
  constant holds for the fraction of n=1,...,N whose n versus 9n-1
  comparison becomes a loop between k and j. All callers count.
  There is no matching, and no restriction on multiplicities.
* nigella_series. Along monotone stages, for any allowed sequence
  of initial intervals the 20th powers of these fractions sum.
* nigella_vanish. A fixed positive fraction (depending on the fee
  threshold) of newly closed callers arbitrarily late whenever
  appreciable fees remain would settle vanishing of the permanent
  charge. This arithmetic opportunity is open.
-/

namespace CollatzConjecture.Ceiling.FreeLabelSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge MovingArrowThreshold CommonOrbitTwentieth OrdinaryArrowSparsity DiagonalVisibility ComponentContrast
open CertifiedTargetMargin (prob_le)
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

variable {h : ℕ}

/-- Adapt the record-minimum argument of MovingArrowThreshold.
The entire block from a low record is free in the shortcut graph. -/
structure SesameRecord (k x i : ℕ) : Prop where
  walk : CardamomFree k x (T^[i] x)
  low : ∀ s ≤ i, T^[i] x ≤ T^[s] x

lemma SesameRecord.le (r : SesameRecord k x i) : T^[i] x ≤ x := r.low 0 (Nat.zero_le _)

def SesameHigh (k j x : ℕ) := cragH j ≤ cardamomRoot k x

lemma SesameHigh.le (g : SesameHigh k j x) (q : CardamomFree k x y) : cragH j ≤ y :=
  Nat.le_trans g (cardamom_le q)

lemma sesame_next (q : 20*j ≤ k) (a : x < 2^k) (g : SesameHigh k j x)
    (r : SesameRecord k x i) (f : ¬JasperRare j (T^[i] x)) :
    ∃ d ≤ i+20*j, SesameRecord k x d ∧ 2*T^[d] x ≤ T^[i] x := by
  let y := T^[i] x
  have d := beryl_drop (g.le r.walk) f
  obtain ⟨l,v,w⟩ := beryl_min y (20*j)
  have e := cardamom_segment (r.le.trans_lt a) (v.trans q)
  have z : T^[i+l] x = T^[l] y := by rw [add_comm,Function.iterate_add_apply]
  refine ⟨i+l,by omega,⟨?_,?_⟩,?_⟩
  · rw [z]
    exact (cardamom_equiv k).trans r.walk e
  · intro h t
    rw [z]
    rcases le_or_gt h i with s|s
    · exact (w 0 (Nat.zero_le _)).trans (r.low h s)
    have m : T^[h] x = T^[h-i] y := by
      unfold y
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel s.le]
    rw [m]
    exact w _ (by omega)
  rw [z]
  exact (Nat.mul_le_mul_left 2 (w _ le_rfl)).trans d

lemma sesame_rare (b : 1 ≤ j) (q : 20*j ≤ k) (a : x < 2^k) (g : SesameHigh k j x)
    (v : x < 2^h) :
    ∃ i ≤ 20*j*h, SesameRecord k x i ∧ JasperRare j (T^[i] x) := by
  by_contra! y
  have f (m : ℕ) (u : m ≤ h) :
      ∃ i ≤ 20*j*m, SesameRecord k x i ∧ 2^m*T^[i] x ≤ x := by
    induction m with
    | zero =>
      exact ⟨0,by simp,⟨(cardamom_equiv k).refl _,fun i t => by rw [Nat.eq_zero_of_le_zero t]⟩,by simp⟩
    | succ m ih =>
      obtain ⟨i,d,r,e⟩ := ih (by omega)
      have p : i ≤ 20*j*h := d.trans (Nat.mul_le_mul_left _ (by omega))
      obtain ⟨z,t,o,w⟩ := sesame_next q a g r (y _ p r)
      refine ⟨z,?_,o,?_⟩
      · rw [Nat.mul_succ]
        omega
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ w).trans e
  obtain ⟨i,_,r,e⟩ := f h le_rfl
  have s := g.le r.walk
  have t := beryl_eight b
  exact v.not_ge ((Nat.le_mul_of_pos_right _ (by omega : 0 < T^[i] x)).trans e)

end CollatzConjecture.Ceiling.FreeLabelSavings

namespace CollatzConjecture.Ceiling.FreeLabelSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge MovingArrowThreshold CommonOrbitTwentieth OrdinaryArrowSparsity DiagonalVisibility ComponentContrast
open CertifiedTargetMargin (prob_le)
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

variable {h : ℕ}

lemma sesame_cover (b : 1 ≤ j) (q : 20*j ≤ k) (a : M < 2^k) (w : M < 2^h) :
    population (SesameHigh k j) M ⊆
      (Ico (20*j) h).biUnion (fun k => berylLayer M j k (20*j*h)) := by
  intro x f
  obtain ⟨v,g⟩ := mem_filter.mp f
  have y := (mem_Icc.mp v).2
  obtain ⟨i,u,r,s⟩ := sesame_rare b q (y.trans_lt a) g (y.trans_lt w)
  let z := T^[i] x
  let u₀ := Nat.log 2 z
  have d : 2^(20*j) ≤ z := g.le r.walk
  have e : 20*j ≤ u₀ := by
    have := Nat.log_mono_right (b:=2) d
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  have h₁ : u₀ < h := Nat.log_lt_of_lt_pow
    (lt_of_lt_of_le (by positivity) d).ne' (r.le.trans_lt (y.trans_lt w))
  refine mem_biUnion.mpr ⟨u₀,mem_Ico.mpr ⟨e,h₁⟩,mem_filter.mpr ⟨v,i,u,?_,?_⟩⟩
  · have c : z < 2^(u₀+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) z
    rw [pow_succ'] at c
    exact mem_filter.mpr ⟨mem_range.mpr c,s⟩
  intro t m
  have : z ≠ 0 := (lt_of_lt_of_le (by positivity) d).ne'
  exact (Nat.pow_log_le_self 2 this).trans (r.low t m)

theorem sesame_bound (b : 1 ≤ j) (q : 20*j ≤ k) (a : M < 2^k) (w : M < 2^h) :
    ((population (SesameHigh k j) M).card:ℝ) ≤
      h*(142800*((20*(j:ℝ)*h)+1)^2*M*cragRate j) := by
  let t := 20*j*h
  have f := (card_le_card (sesame_cover b q a w)).trans card_biUnion_le
  have v : ((population (SesameHigh k j) M).card:ℝ) ≤
      ∑ k ∈ Ico (20*j) h, ((berylLayer M j k t).card:ℝ) := by exact_mod_cast f
  refine v.trans ?_
  have c := sum_le_sum (s:=Ico (20*j) h) (fun k h => beryl_price b (mem_Ico.mp h).1 M t)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul] at c
  unfold t at c
  simp only [Nat.cast_mul,Nat.cast_ofNat] at c
  have := cragRate_pos j
  exact c.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity))


lemma sesame_local (b : 1 ≤ j) (q : 20*j ≤ k) (a : M < 2^k) (w : M < 2^(81*j)) :
    ((population (SesameHigh k j) M).card:ℝ) ≤
      10^14*(j:ℝ)^5*cragRate j*M := by
  refine (sesame_bound b q a w).trans ?_
  push_cast
  have v : (1:ℝ) ≤ j := by exact_mod_cast b
  have h : 20*(j:ℝ)*(81*j)+1 ≤ 1621*(j:ℝ)^2 := by
    linarith only [one_le_pow₀ (n:=2) v]
  have e := cragRate_pos j
  calc
    _ ≤ 81*(j:ℝ)*(142800*(1621*(j:ℝ)^2)^2*M*cragRate j) := by
      gcongr
    _ = 30393397918800*(j:ℝ)^5*cragRate j*M := by ring
    _ ≤ _ := by gcongr;norm_num

end CollatzConjecture.Ceiling.FreeLabelSavings

namespace CollatzConjecture.Ceiling.FreeLabelSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge MovingArrowThreshold CommonOrbitTwentieth OrdinaryArrowSparsity DiagonalVisibility ComponentContrast
open CertifiedTargetMargin (prob_le)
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

lemma sesame_base (b : 1 ≤ j) (q : 80*j ≤ k) :
    cragBase (4*j) (BerylPull (cragH (4*j)) (SesameHigh k j)) ≤
      10^14*(j:ℝ)^5*cragRate j := by
  let U := cragH (4*j)
  let A := SesameHigh k j
  have g : 0 < U := crag_pos _
  have f : population (BerylPull U A) (U-1) ⊆ population A (U-1) := by
    intro x h
    obtain ⟨a,u⟩ := crest_pop.mp h
    have := (mem_Icc.mp a).2
    exact crest_pop.mpr ⟨a,(beryl_pull (by omega : x < U)).mp u⟩
  have e : U ≤ 2^(81*j) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20*(4*j) ≤ 81*j)
  have w : U ≤ 2^k :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20*(4*j) ≤ k)
  have p := sesame_local b (k:=k) (by omega) (by omega : U-1 < 2^k) (by omega : U-1 < 2^(81*j))
  have v := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card f)
  unfold cragBase
  rw [div_le_iff₀ (by exact_mod_cast g)]
  have t := cragRate_pos j
  exact v.trans (p.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.sub_le U 1)) (by positivity)))

lemma sesame_pull (q : 80*j ≤ k) (v : x < 2^k) (p : SesameHigh k j x)
    (w : TimedFall (80*j) k (28*j) x) :
    BerylPull (cragH (4*j)) (SesameHigh k j) x := by
  obtain ⟨t,_,e,l⟩ := w
  rw [show 80*j=20*(4*j) by omega] at e
  intro i _ z
  have a : i ≤ t := le_of_not_gt fun h => e.not_ge (z t h)
  have f : ∀ s ≤ t, CardamomFree k x (T^[s] x) := by
    intro s
    induction s with
    | zero => exact fun _ => (cardamom_equiv k).refl _
    | succ s ih =>
      intro d
      rcases le_or_gt (s+1) k with h|h
      · exact cardamom_segment v h
      have u := l s (by omega) (by omega)
      rw [Function.iterate_succ_apply']
      exact (cardamom_equiv k).trans (ih (by omega))
        (cardamom_segment (x:=T^[s] x) (by omega) (i:=1) (by omega))
  unfold SesameHigh
  rw [← cardamom_eq (f i a)]
  exact p

end CollatzConjecture.Ceiling.FreeLabelSavings

namespace CollatzConjecture.Ceiling.FreeLabelSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge MovingArrowThreshold CommonOrbitTwentieth OrdinaryArrowSparsity DiagonalVisibility ComponentContrast
open CertifiedTargetMargin (prob_le)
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

lemma sesame_time :
    ∃ B : ℝ, 0 < B ∧ ∀ j k N, 1 ≤ j → N < 2^k →
      ((population (fun x => ¬TimedFall (80*j) k (28*j) x) N).card : ℝ) ≤ B/2^j*N := by
  obtain ⟨C,c,w⟩ := timed_fall_power
  refine ⟨480+32*C,by positivity,?_⟩
  intro j k N b s
  let d := 5*(80*j/350)
  have f : (2:ℝ)^j ≤ 32*2^d := by
    have e : j ≤ 5+d := by unfold d;omega
    have q := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) e
    rw [pow_add] at q
    norm_num at q
    exact q
  have v := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ C/2^d)
  rw [show C/(2:ℝ)^d*(32*2^d)=32*C by field_simp] at v
  have g : 480*crestRatio^(28*j)+C/2^d ≤ (480+32*C)/2^j := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [v,beryl_clock j]
  exact (w (80*j) k (28*j) N (by omega) s).trans
    (mul_le_mul_of_nonneg_right g (by positivity))

theorem sesame_large :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, ∀ k N : ℕ, 20*j ≤ k → N < 2^k →
      ((population (SesameHigh k j) N).card : ℝ) ≤ B/2^j*N := by
  obtain ⟨B,h,v⟩ := beryl_scale
  obtain ⟨C,c,r⟩ := sesame_time
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with j f b
  intro k N u l
  rcases lt_or_ge N (cragH (4*j)) with a|a
  · have g : N < 2^(81*j) := a.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20*(4*j) ≤ 81*j))
    refine (sesame_local b u l g).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact f.1.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have q : 80*j ≤ k := by
    have t : 2^(20*(4*j)) < 2^k := a.trans_lt l
    have s := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp t
    omega
  let P := BerylPull (cragH (4*j)) (SesameHigh k j)
  let V := fun x => ¬TimedFall (80*j) k (28*j) x
  have g := f.2 N a P (beryl_stable _ _) (sesame_base b q)
  have W : 0 < (N:ℝ) := by exact_mod_cast (crag_pos _).trans_le a
  rw [← population_rate,div_le_iff₀ W] at g
  have s : population (SesameHigh k j) N ⊆ population P N ∪ population V N := by
    intro x m
    obtain ⟨e,p⟩ := crest_pop.mp m
    by_cases w : TimedFall (80*j) k (28*j) x
    · exact mem_union_left _ (crest_pop.mpr ⟨e,
        sesame_pull q ((mem_Icc.mp e).2.trans_lt l) p w⟩)
    exact mem_union_right _ (crest_pop.mpr ⟨e,w⟩)
  have e := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card s).trans (card_union_le ..))
  rw [Nat.cast_add] at e
  rw [add_div,add_mul]
  exact e.trans (add_le_add g (r j k N b l))

end CollatzConjecture.Ceiling.FreeLabelSavings

namespace CollatzConjecture.Ceiling.FreeLabelSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge MovingArrowThreshold CommonOrbitTwentieth OrdinaryArrowSparsity DiagonalVisibility ComponentContrast
open CertifiedTargetMargin (prob_le)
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

/-- No unresolved prefix or limit term in this estimate. -/
theorem sesame_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ j k N : ℕ, 20*j ≤ k → N < 2^k →
      positiveStartsFraction (SesameHigh k j) N ≤ B/2^j := by
  obtain ⟨B,h,v⟩ := sesame_large
  obtain ⟨J,g⟩ := eventually_atTop.mp v
  refine ⟨B+2^J,by positivity,?_⟩
  intro j k N p u
  rcases le_or_gt J j with b|b
  · rcases Nat.eq_zero_or_pos N with rfl|a
    · rw [← population_rate,Nat.cast_zero,div_zero]
      positivity
    rw [← population_rate,div_le_iff₀ (by exact_mod_cast a)]
    exact (g j b k N p u).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
      (by positivity))
  refine (prob_le _ _).trans ?_
  rw [le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) b.le).trans (le_add_of_nonneg_left h.le)

lemma sesame_major (a : ℕ) :
    (a:ℝ)+1 ≤ ((2:ℝ)^(Nat.log 2 a/20))^20 * 2^20 := by
  let H := Nat.log 2 a
  have t : a+1 ≤ 2^(H+1) := Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) a
  rw [← pow_mul,← pow_add]
  exact (show (a:ℝ)+1 ≤ (2:ℝ)^(H+1) by exact_mod_cast t).trans
    (pow_le_pow_right₀ (by norm_num) (by unfold H;omega))

theorem sesame_high :
    ∃ B : ℝ, 0 < B ∧ ∀ k a N : ℕ, 1 < a → a ≤ N → N < 2^k →
     (positiveStartsFraction (fun x => a ≤ cardamomRoot k x) N)^20 *
       ((a:ℝ)+1) ≤ B := by
  obtain ⟨B,h,v⟩ := sesame_tail
  refine ⟨B^20*2^20,by positivity,?_⟩
  intro k a N l s t
  let j := Nat.log 2 a/20
  have u : Nat.log 2 a < k := Nat.log_lt_of_lt_pow (by omega) (s.trans_lt t)
  have f : cragH j ≤ a := (Nat.pow_le_pow_right (n:=2) (by decide)
    (show 20*j ≤ Nat.log 2 a by unfold j;omega)).trans (Nat.pow_log_le_self _ (by omega))
  let P := fun x => a ≤ cardamomRoot k x
  have w : population P N ⊆ population (SesameHigh k j) N := by
    intro x m
    obtain ⟨e,z⟩ := crest_pop.mp m
    exact crest_pop.mpr ⟨e,f.trans z⟩
  have q := v j k N (by unfold j;omega) t
  rw [← population_rate] at q ⊢
  have b := (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card w)) (by positivity)).trans q
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) b 20) (sesame_major a)
      (by positivity) (by positivity)).trans_eq ?_
  unfold j
  rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end CollatzConjecture.Ceiling.FreeLabelSavings

namespace CollatzConjecture.Ceiling.FreeLabelSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge MovingArrowThreshold CommonOrbitTwentieth OrdinaryArrowSparsity DiagonalVisibility ComponentContrast
open CertifiedTargetMargin (prob_le)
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

lemma nigella_free (b : 9*(N+1) ≤ 4*2^L) (s : L ≤ j) (h : x ∈ Icc 1 N)
    (u : cardamomRoot j x ≠ 1) : cardamomRoot j x ∈ cardamomClasses L j := by
  obtain ⟨l,t⟩ := mem_Icc.mp h
  have v := (cardamom_pos (cardamom_true j x)).mp l
  have := cardamom_self j x
  exact (cardamom_spec s).mpr ⟨by omega,cardamom_fixed j x,by omega⟩

/-- Uniform in the selected set. It may depend on the opening,
closing stage, and all the observed labels. -/
theorem nigella_bulk :
    ∃ B : ℝ, 0 < B ∧ ∀ j N : ℕ, N < 2^j → ∀ P : ℕ → Prop, ∀ D : ℝ, 0 ≤ D →
    (∀ x ∈ Icc 1 N, P x → 1 < cardamomRoot j x ∧ cardamomFee (cardamomRoot j x) ≤ D) →
      (positiveStartsFraction P N)^20 ≤ B*D := by
  obtain ⟨B,h,v⟩ := sesame_high
  refine ⟨B,h,?_⟩
  intro j N s P D d f
  rw [← population_rate]
  by_cases z : (population P N).Nonempty
  · let A := (population P N).image (cardamomRoot j)
    have t : A.Nonempty := z.image _
    let a := A.min' t
    obtain ⟨x,m,e⟩ := mem_image.mp (show a ∈ A from min'_mem A t)
    obtain ⟨l,p⟩ := crest_pop.mp m
    have r := f x l p
    rw [e] at r
    have w : a ≤ N := e ▸ (cardamom_self j x).trans (mem_Icc.mp l).2
    have u : population P N ⊆ population (fun y => a ≤ cardamomRoot j y) N := by
      intro y b
      exact crest_pop.mpr ⟨(crest_pop.mp b).1,min'_le A _ (mem_image_of_mem _ b)⟩
    have q := v j a N r.1 w s
    rw [← population_rate] at q
    have g : 0 < (a:ℝ)+1 := by positivity
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card u)) (by positivity)) 20) ?_
    have b : 1/((a:ℝ)+1) ≤ D :=
      (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 4) g.le).trans r.2
    exact ((le_div_iff₀ g).mpr q).trans
      ((div_eq_mul_one_div B _).le.trans (mul_le_mul_of_nonneg_left b h.le))
  rw [not_nonempty_iff_eq_empty.mp z,card_empty,Nat.cast_zero,zero_div,zero_pow (by decide : 20 ≠ 0)]
  exact mul_nonneg h.le d

lemma nigella_nn (L j : ℕ) (s : L ≤ j) : 0 ≤ cardamomC L j := by
  rw [cardamom_sum s]
  exact sum_nonneg fun _ _ => by unfold cardamomFee;positivity

theorem nigella_missing :
    ∃ B : ℝ, 0 < B ∧ ∀ L j N : ℕ, L ≤ j → 9*(N+1) ≤ 4*2^L →
      (positiveStartsFraction (fun x => cardamomRoot j x ≠ 1) N)^20 ≤ B*cardamomC L j := by
  obtain ⟨B,h,v⟩ := nigella_bulk
  refine ⟨B,h,?_⟩
  intro L j N s b
  have t := Nat.pow_le_pow_right (n:=2) (by decide) s
  apply v j N (by omega) _ _ (nigella_nn L j s)
  intro x m g
  have w := nigella_free b s m g
  refine ⟨((cardamom_spec s).mp w).1,?_⟩
  rw [cardamom_sum s]
  exact single_le_sum (fun _ _ => by unfold cardamomFee;positivity) w

end CollatzConjecture.Ceiling.FreeLabelSavings

namespace CollatzConjecture.Ceiling.FreeLabelSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge MovingArrowThreshold CommonOrbitTwentieth OrdinaryArrowSparsity DiagonalVisibility ComponentContrast
open CertifiedTargetMargin (prob_le)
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

lemma nigella_transfer (t : k ≤ j) (x : ℕ) :
    cardamomRoot j x = cardamomRoot j (cardamomRoot k x) :=
  cardamom_eq (cardamom_mono t (cardamom_true k x))

lemma nigella_moving (t : k ≤ j) (v : cardamomRoot j x ≠ cardamomRoot k x) :
    cardamomRoot k x ≠ 1 ∧ cardamomRoot j (cardamomRoot k x) < cardamomRoot k x := by
  rw [nigella_transfer t x] at v
  constructor
  · intro l
    rw [l,cardamom_one] at v
    exact v rfl
  exact lt_of_le_of_ne (cardamom_self ..) v

lemma nigella_mono (s : L ≤ k) (t : k ≤ j) : cardamomC L j ≤ cardamomC L k := by
  apply sub_nonneg.mp
  rw [cardamom_saving s t]
  exact sum_nonneg fun _ _ => by unfold cardamomFee;positivity

/-- A direct lower bound for the actual saving. Multiple starts
may lose the same representative. The estimate still counts all of
them, with no injectivity or common return time requirement. -/
theorem nigella_saving :
    ∃ B : ℝ, 0 < B ∧ ∀ L k j N : ℕ, L ≤ k → k ≤ j → 9*(N+1) ≤ 4*2^L →
      (positiveStartsFraction (fun x => cardamomRoot j x ≠ cardamomRoot k x) N)^20 ≤
        B*(cardamomC L k - cardamomC L j) := by
  obtain ⟨B,h,v⟩ := nigella_bulk
  refine ⟨B,h,?_⟩
  intro L k j N s t b
  have g := Nat.pow_le_pow_right (n:=2) (by decide) s
  apply v k N (by omega) _ _ (sub_nonneg.mpr (nigella_mono s t))
  intro x m e
  obtain ⟨l,u⟩ := nigella_moving t e
  have w := nigella_free b s m l
  refine ⟨((cardamom_spec s).mp w).1,?_⟩
  rw [cardamom_saving s t]
  exact single_le_sum (fun _ _ => by unfold cardamomFee;positivity)
    (mem_filter.mpr ⟨w,u⟩)

theorem nigella_spend :
    ∃ B : ℝ, 0 < B ∧ ∀ k j N : ℕ, k ≤ j → 9*(N+1) ≤ 4*2^k →
      (positiveStartsFraction (fun x => cardamomRoot j x ≠ cardamomRoot k x) N)^20 ≤
      B*((cardamomC k k + cassiaReserve k) - (cardamomC j j + cassiaReserve j)) := by
  obtain ⟨B,h,v⟩ := nigella_saving
  refine ⟨B,h,?_⟩
  intro k j N t b
  exact (v k k j N le_rfl t b).trans (mul_le_mul_of_nonneg_left
    (by linarith [cassia_tail t (le_refl j)]) h.le)

end CollatzConjecture.Ceiling.FreeLabelSavings

namespace CollatzConjecture.Ceiling.FreeLabelSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge MovingArrowThreshold CommonOrbitTwentieth OrdinaryArrowSparsity DiagonalVisibility ComponentContrast
open CertifiedTargetMargin (prob_le)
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

/-- Callers whose endpoints become a loop in a later free graph. -/
def NigellaClosed (k j n : ℕ) :=
  cardamomRoot k n ≠ cardamomRoot k (9*n-1) ∧
  cardamomRoot j n = cardamomRoot j (9*n-1)

lemma nigella_call (s : L ≤ k) (t : k ≤ j) (b : 9*N ≤ 2^L) :
    (population (NigellaClosed k j) N).card ≤
      2*(population (fun x => cardamomRoot j x ≠ cardamomRoot k x) (4*N-1)).card := by
  let S := population (NigellaClosed k j) N
  let A := population (fun x => cardamomRoot j x ≠ cardamomRoot k x) (4*N-1)
  let U := S.filter fun x => cardamomRoot j x ≠ cardamomRoot k x
  have g : U ⊆ A := by
    intro x h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨l,u⟩ := mem_Icc.mp (crest_pop.mp m).1
    exact crest_pop.mpr ⟨mem_Icc.mpr ⟨l,by omega⟩,e⟩
  have r : (S \ U).card ≤ A.card := by
    apply card_le_card_of_injOn (fun x => 4*x-1)
    · intro x h
      obtain ⟨p,q⟩ := Finset.mem_sdiff.mp h
      obtain ⟨m,f,z⟩ := crest_pop.mp p
      obtain ⟨l,u⟩ := mem_Icc.mp m
      have e : cardamomRoot j x = cardamomRoot k x :=
        Classical.byContradiction fun w => q (mem_filter.mpr ⟨p,w⟩)
      change 4*x-1 ∈ A
      apply crest_pop.mpr
      refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rw [cardamom_nine s l (by omega),cardamom_nine (s.trans t) l (by omega),← z,e]
      exact f
    intro x h y w l
    have := (mem_Icc.mp (crest_pop.mp (Finset.mem_sdiff.mp h).1).1).1
    have := (mem_Icc.mp (crest_pop.mp (Finset.mem_sdiff.mp w).1).1).1
    dsimp at l
    omega
  have v := card_le_card g
  have e : (S \ U).card + U.card = S.card := card_sdiff_add_card_eq_card (filter_subset ..)
  change S.card ≤ 2*A.card
  omega

end CollatzConjecture.Ceiling.FreeLabelSavings

namespace CollatzConjecture.Ceiling.FreeLabelSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge MovingArrowThreshold CommonOrbitTwentieth OrdinaryArrowSparsity DiagonalVisibility ComponentContrast
open CertifiedTargetMargin (prob_le)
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

lemma nigella_ratio (s : L ≤ k) (t : k ≤ j) (b : 9*N ≤ 2^L) :
    positiveStartsFraction (NigellaClosed k j) N ≤
      8*positiveStartsFraction (fun x => cardamomRoot j x ≠ cardamomRoot k x) (4*N-1) := by
  rw [← population_rate,← population_rate]
  by_cases z : N=0
  · rw [z,Nat.cast_zero,div_zero]
    positivity
  have v := Nat.cast_le (α:=ℝ) |>.mpr (nigella_call s t b)
  rw [Nat.cast_mul,Nat.cast_ofNat] at v
  have a : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have w : (0:ℝ) < ((4*N-1:ℕ):ℝ) := by exact_mod_cast (show 0 < 4*N-1 by omega)
  rw [← mul_div_assoc,div_le_div_iff₀ a w]
  have u : ((4*N-1:ℕ):ℝ) ≤ 4*(N:ℝ) :=
    by exact_mod_cast (show 4*N-1 ≤ 4*N by omega)
  exact (mul_le_mul v u w.le (by positivity)).trans_eq (by ring)

/-- No matching condition. Count every newly closed caller, even
when many different callers charge a single component. -/
theorem nigella_credit :
    ∃ B : ℝ, 0 < B ∧ ∀ L k j N : ℕ, L ≤ k → k ≤ j → 9*N ≤ 2^L →
      (positiveStartsFraction (NigellaClosed k j) N)^20 ≤
      B*(cardamomC L k - cardamomC L j) := by
  obtain ⟨B,h,v⟩ := nigella_saving
  refine ⟨8^20*B,by positivity,?_⟩
  intro L k j N s t b
  by_cases z : N=0
  · rw [z,← population_rate,Nat.cast_zero,div_zero,zero_pow (by decide : 20 ≠ 0)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (nigella_mono s t))
  have p := v L k j (4*N-1) s t (by omega)
  have q : 0 ≤ positiveStartsFraction (NigellaClosed k j) N := by
    rw [← population_rate]
    positivity
  have e := pow_le_pow_left₀ q (nigella_ratio s t b) 20
  rw [mul_pow] at e
  rw [mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left p (by positivity))

end CollatzConjecture.Ceiling.FreeLabelSavings

namespace CollatzConjecture.Ceiling.FreeLabelSavings
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees CallerMinimumCharge MovingArrowThreshold CommonOrbitTwentieth OrdinaryArrowSparsity DiagonalVisibility ComponentContrast
open CertifiedTargetMargin (prob_le)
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

noncomputable def nigellaEnergy (k : ℕ) := cardamomC k k + cassiaReserve k

lemma nigella_energy (k : ℕ) : 0 ≤ nigellaEnergy k :=
  add_nonneg (nigella_nn k k le_rfl) (caper_reserve k)

lemma nigella_pay (t : k ≤ j) :
    cardamomC k k - cardamomC k j ≤ nigellaEnergy k - nigellaEnergy j := by
  unfold nigellaEnergy
  linarith [cassia_tail t (le_refl j)]

theorem nigella_series {u v : ℕ → ℕ} (p : Monotone u) (b : ∀ i, 9*v i ≤ 2^u i) :
    Summable fun i => (positiveStartsFraction (NigellaClosed (u i) (u (i+1))) (v i))^20 := by
  obtain ⟨B,h,w⟩ := nigella_credit
  refine summable_of_sum_range_le (c:=B*nigellaEnergy (u 0))
    (fun i => by rw [← population_rate]; positivity) ?_
  intro n
  let f i := nigellaEnergy (u i)
  calc
    _ ≤ ∑ i ∈ range n, B*(f i - f (i+1)) := by
      apply sum_le_sum
      intro i _
      have t := p (Nat.le_succ i)
      exact (w _ _ _ _ le_rfl t (b i)).trans (mul_le_mul_of_nonneg_left (nigella_pay t) h.le)
    _ = B*(f 0 - f n) := by rw [← mul_sum,sum_range_sub']
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (nigella_energy _)) h.le

/-- Only conditional. The required supply of closures remains open. -/
def NigellaOpportunity :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ K : ℕ, ∃ k ≥ K,
    cardamomC k k ≤ ε ∨ ∃ j ≥ k, ∃ N : ℕ, 9*N ≤ 2^k ∧
      d ≤ positiveStartsFraction (NigellaClosed k j) N

set_option maxRecDepth 4096 in
theorem nigella_vanish :
    NigellaOpportunity ↔ caperLimit = 0 := by
  constructor
  · intro test
    by_contra e
    have q := lt_of_le_of_ne caper_positive (Ne.symm e)
    obtain ⟨d,a,v⟩ := test (caperLimit/2) (half_pos q)
    obtain ⟨B,h,w⟩ := nigella_credit
    have dp : 0 < d^20 := pow_pos a _
    have db : 0 < d^20 / B := div_pos dp h
    have m := caper_no_savings db
    have t := caper_diagonal.eventually (lt_mem_nhds (half_lt_self q))
    obtain ⟨K,b⟩ := eventually_atTop.mp (m.and t)
    obtain ⟨k,s,r⟩ := v K
    obtain ⟨j,l,N,u,g⟩ := r.resolve_left (not_le_of_gt (b k s).2)
    have c := (pow_le_pow_left₀ a.le g 20).trans (w k k j N le_rfl l u)
    exact (not_le_of_gt ((lt_div_iff₀' h).mp ((b k s).1 j l))) c
  intro t ε e
  have v := caper_diagonal
  rw [t] at v
  refine ⟨1,by norm_num,?_⟩
  intro K
  obtain ⟨k,h,l⟩ := ((eventually_ge_atTop K).and (v.eventually (gt_mem_nhds e))).exists
  exact ⟨k,h,Or.inl l.le⟩

end CollatzConjecture.Ceiling.FreeLabelSavings
