import Collatz.Community.Ledger.FreePrefixComparison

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
# A two-window input implies sixteenth-power caller savings

Conditional theorem. SumacInput is the shell bound from Eric Hou's
paper T12 Theorem 2, checked against his statement by Eric in
Principia #general on 27 Dec, message 7d469d9af290457ab69475dbfbe836aa.
Matthew Hart pointed out the earlier, stronger bound by uimspeedrun
(n-47764ec960, Theorem 1 with q=1,w=2,K=r). Hou confirmed the
priority in message 99cf1657a77e40deb4c5104197fb5c85. Both are
paper inputs. No Lean proof of this hypothesis is claimed here.

* sumac_price. For y on the r-th shell watch a fixed 40j steps.
  Failure to halve implies the two-window event for r <= 20j and
  the one-window parity exception for r >= 20j.
* sumac_local, sumac_tail. Price the first bad record by crag_marks.
  At threshold 2^(16n) take j=n+5 floor(n/2000), small samples
  through 2^(240*2^floor(n/2000)), and FreePrefixComparison beyond.
  For every k >= 48n and N < 2^k the fraction with free minimum
  at least 2^(16n) is then at most B/2^n.
* sumac_credit. For L<=k<=j, 9N<=2^L and p the proportion of newly
  closed callers through N, p^16 <= B*(C(L,k)-C(L,j)+loss(L,k)).
  The loss is zero when 3L<=k and at most 2^(-16 floor(k/48))
  otherwise. All callers count, including repeated endpoints.
* sumac_series. The 16th powers are summable over successive blocks
  of any monotone resolution sequence. The boundary term telescopes
  after adding 655360*(9/10)^k to the reserve.
* sumac_actual, sumac_true_tail. Over every finite sample the actual
  noncentral fraction to the 16th power is at most B times the
  permanent charge. No conclusion that this charge is zero.
-/

namespace CollatzConjecture.Ceiling.TwoWindowSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw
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

/-- The two-window input. Y ≤ y < 2Y is sufficient, Y = 2^r.
Only sites staying strictly above Y/2 through 2r steps count. -/
noncomputable def sumacWindow (r : ℕ) :=
  (Ico (2^r) (2^(r+1))).filter fun y : ℕ => ∀ i ≤ 2*r, 2^r < 2*T^[i] y

def SumacInput :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℕ in atTop,
    ((sumacWindow r).card:ℝ)/(2^r:ℕ) ≤ A/(2:ℝ)^(627*r/10000)

def SumacSlow (j y : ℕ) := ∀ i ≤ 40*j, y < 2*T^[i] y

noncomputable def sumacSites (j r : ℕ) :=
  (Ico (2^r) (2^(r+1))).filter (SumacSlow j)

lemma sumac_long (v : r ≤ 20*j) : sumacSites j r ⊆ sumacWindow r := by
  intro y t
  obtain ⟨m,e⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨m,fun i f => (mem_Ico.mp m).1.trans_lt (e i (by omega))⟩

lemma sumac_short (v : 20*j ≤ r) : sumacSites j r ⊆ jasperSites (2^r) j := by
  intro y t
  obtain ⟨m,e⟩ := mem_filter.mp t
  obtain ⟨a,b⟩ := mem_Ico.mp m
  rw [pow_succ'] at b
  apply mem_filter.mpr
  refine ⟨mem_range.mpr b,?_⟩
  have g : cragH j ≤ y := (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) v).trans a
  exact Classical.byContradiction fun p => (e (20*j) (by omega)).not_ge (beryl_drop g p)

lemma sumac_price (u : ((sumacWindow r).card:ℝ)/(2^r:ℕ) ≤ B/(2:ℝ)^(627*r/10000))
    (p : 0 ≤ B) (v : j ≤ 627*r/10000) :
    ((sumacSites j r).card:ℝ)/(2^r:ℕ) ≤ (B+5100)/(2:ℝ)^j := by
  rcases le_total r (20*j) with t|t
  · have w := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (sumac_long t))
    refine ((div_le_div_of_nonneg_right w (by positivity)).trans u).trans ?_
    exact (div_le_div_of_nonneg_left p (by positivity : 0 < (2:ℝ)^j)
      (pow_le_pow_right₀ (by norm_num) v)).trans (div_le_div_of_nonneg_right
        (by linarith) (by positivity))
  have w := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (sumac_short t))
  refine ((div_le_div_of_nonneg_right w (by positivity)).trans (beryl_sites t)).trans ?_
  rw [le_div_iff₀ (by positivity),mul_assoc,cragRate,← mul_pow]
  exact (mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (le_add_of_nonneg_left p)

end CollatzConjecture.Ceiling.TwoWindowSavings

namespace CollatzConjecture.Ceiling.TwoWindowSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw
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

lemma sumac_next (q : 40*j ≤ k) (a : x < 2^k)
    (r : SesameRecord k x i) (f : ¬SumacSlow j (T^[i] x)) :
    ∃ d ≤ i+40*j, SesameRecord k x d ∧ 2*T^[d] x ≤ T^[i] x := by
  let y := T^[i] x
  unfold SumacSlow at f
  push Not at f
  obtain ⟨i₀,r₀,d⟩ := f
  obtain ⟨l,v,w⟩ := beryl_min y (40*j)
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
  exact (Nat.mul_le_mul_left 2 (w _ r₀)).trans d

lemma sumac_rare (q : 40*j ≤ k) (a : x < 2^k) (g : 2^L ≤ cardamomRoot k x)
    (v : x < 2^h) :
    ∃ i ≤ 40*j*h, SesameRecord k x i ∧ SumacSlow j (T^[i] x) := by
  by_contra! y
  have f (m : ℕ) (u : m ≤ h) :
      ∃ i ≤ 40*j*m, SesameRecord k x i ∧ 2^m*T^[i] x ≤ x := by
    induction m with
    | zero =>
      exact ⟨0,by simp,⟨(cardamom_equiv k).refl _,fun i t => by rw [Nat.eq_zero_of_le_zero t]⟩,by simp⟩
    | succ m ih =>
      obtain ⟨i,d,r,e⟩ := ih (by omega)
      have p : i ≤ 40*j*h := d.trans (Nat.mul_le_mul_left _ (by omega))
      obtain ⟨z,t,o,w⟩ := sumac_next q a r (y _ p r)
      refine ⟨z,?_,o,?_⟩
      · rw [Nat.mul_succ]
        omega
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ w).trans e
  obtain ⟨i,_,r,e⟩ := f h le_rfl
  have s := g.trans (cardamom_le r.walk)
  have t : 0 < (2:ℕ)^L := by positivity
  exact v.not_ge ((Nat.le_mul_of_pos_right _ (by omega : 0 < T^[i] x)).trans e)

end CollatzConjecture.Ceiling.TwoWindowSavings

namespace CollatzConjecture.Ceiling.TwoWindowSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw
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

noncomputable def sumacLayer (M j r t : ℕ) :=
  (Icc 1 M).filter (fun x => ∃ i ≤ t, T^[i] x ∈ sumacSites j r ∧
                               ∀ k ≤ i, 2^r ≤ T^[k] x)

lemma sumac_marks (l : 1 ≤ r)
    (u : ((sumacWindow r).card:ℝ)/(2^r:ℕ) ≤ B/(2:ℝ)^(627*r/10000))
    (p : 0 ≤ B) (v : j ≤ 627*r/10000) (M t : ℕ) :
    ((sumacLayer M j r t).card:ℝ) ≤
      28*((t:ℝ)+1)^2*M*((B+5100)/2^j) := by
  have g := crag_marks (show 2 ≤ 2^r from Nat.le_self_pow (by omega) _)
    (sumacSites j r) (show sumacLayer M j r t ⊆ Icc 1 M from filter_subset ..)
    (t:=t) (fun _ f => (mem_filter.mp f).2)
  exact g.trans (mul_le_mul_of_nonneg_left (sumac_price u p v) (by positivity))

lemma sumac_cover (q : 40*j ≤ k) (a : M < 2^k) (w : M < 2^h) :
    population (fun x => 2^L ≤ cardamomRoot k x) M ⊆
      (Ico L h).biUnion (fun k => sumacLayer M j k (40*j*h)) := by
  intro x f
  obtain ⟨v,g⟩ := crest_pop.mp f
  have y := (mem_Icc.mp v).2
  obtain ⟨i,u,r,s⟩ := sumac_rare q (y.trans_lt a) g (y.trans_lt w)
  let z := T^[i] x
  let u₀ := Nat.log 2 z
  have d : 2^L ≤ z := g.trans (cardamom_le r.walk)
  have e : L ≤ u₀ := by
    have := Nat.log_mono_right (b:=2) d
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  have h₁ : u₀ < h := Nat.log_lt_of_lt_pow
    (lt_of_lt_of_le (by positivity) d).ne' (r.le.trans_lt (y.trans_lt w))
  refine mem_biUnion.mpr ⟨u₀,mem_Ico.mpr ⟨e,h₁⟩,mem_filter.mpr ⟨v,i,u,?_,?_⟩⟩
  · have c : z < 2^(u₀+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) z
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self _ (lt_of_lt_of_le (by positivity) d).ne',c⟩,s⟩
  intro t m
  have : z ≠ 0 := (lt_of_lt_of_le (by positivity) d).ne'
  exact (Nat.pow_log_le_self 2 this).trans (r.low t m)

end CollatzConjecture.Ceiling.TwoWindowSavings

namespace CollatzConjecture.Ceiling.TwoWindowSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw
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

lemma sumac_bound (b : 1 ≤ L)
    (u : ∀ r ≥ L, ((sumacWindow r).card:ℝ)/(2^r:ℕ) ≤ B/(2:ℝ)^(627*r/10000))
    (p : 0 ≤ B) (v : j ≤ 627*L/10000) (q : 40*j ≤ k) (a : M < 2^k) (w : M < 2^R) :
    ((population (fun x => 2^L ≤ cardamomRoot k x) M).card:ℝ) ≤
      R*(28*(40*(j:ℝ)*R+1)^2*M*((B+5100)/2^j)) := by
  let t := 40*j*R
  have f := (card_le_card (sumac_cover (L:=L) q a w)).trans card_biUnion_le
  have d : ((population (fun x => 2^L ≤ cardamomRoot k x) M).card:ℝ) ≤
      ∑ r ∈ Ico L R, ((sumacLayer M j r t).card:ℝ) := by exact_mod_cast f
  refine d.trans ?_
  have c := sum_le_sum (s:=Ico L R) fun r g =>
    sumac_marks (b.trans (mem_Ico.mp g).1) (u _ (mem_Ico.mp g).1) p
      (v.trans (Nat.div_le_div_right (Nat.mul_le_mul_left 627 (mem_Ico.mp g).1))) M t
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul] at c
  unfold t at c
  simp only [Nat.cast_mul,Nat.cast_ofNat] at c
  exact c.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity))

lemma sumac_local (b : 1 ≤ L)
    (u : ∀ r ≥ L, ((sumacWindow r).card:ℝ)/(2^r:ℕ) ≤ B/(2:ℝ)^(627*r/10000))
    (p : 0 ≤ B) (v : j ≤ 627*L/10000) (q : 40*j ≤ k) (a : M < 2^k) (w : M < 2^R) :
    positiveStartsFraction (fun x => 2^L ≤ cardamomRoot k x) M ≤
      28*41^2*(B+5100)*(R:ℝ)^5/2^j := by
  rw [← population_rate]
  by_cases z : M < 2^L
  · have d : population (fun x => 2^L ≤ cardamomRoot k x) M = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x m
      obtain ⟨l,g⟩ := crest_pop.mp m
      exact z.not_ge (g.trans ((cardamom_self k x).trans (mem_Icc.mp l).2))
    rw [d,card_empty,Nat.cast_zero,zero_div]
    positivity
  have f := le_of_not_gt z
  have r := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp (f.trans_lt w)
  have l : (j:ℝ) ≤ R := by exact_mod_cast (show j ≤ R by omega)
  have s : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have m : (0:ℝ) < M := by exact_mod_cast (by positivity : 0 < (2:ℕ)^L).trans_le f
  rw [div_le_iff₀ m]
  refine (sumac_bound b u p v q a w).trans ?_
  have e : 40*(j:ℝ)*R+1 ≤ 41*(R:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg R),one_le_pow₀ (n:=2) s]
  calc
    _ ≤ R*(28*(41*(R:ℝ)^2)^2*M*((B+5100)/2^j)) := by gcongr
    _ = _ := by ring

end CollatzConjecture.Ceiling.TwoWindowSavings

namespace CollatzConjecture.Ceiling.TwoWindowSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw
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

def sumacBlock (n : ℕ) := n + 5*(n/2000)
def sumacSample (n : ℕ) := 2^(n/2000)
noncomputable def sumacPrice (B : ℝ) := 28*41^2*(B+5100)*241^5

lemma sumac_small (b : 1 ≤ n)
    (u : ∀ r ≥ 16*n, ((sumacWindow r).card:ℝ)/(2^r:ℕ) ≤ B/(2:ℝ)^(627*r/10000))
    (p : 0 ≤ B) (q : 48*n ≤ k) (a : M < 2^k) (w : M ≤ 2^(240*sumacSample n)) :
    positiveStartsFraction (fun x => 2^(16*n) ≤ cardamomRoot k x) M ≤
      sumacPrice B/2^n := by
  let j := sumacBlock n
  let R := 240*sumacSample n+1
  have v : j ≤ 627*(16*n)/10000 := by unfold j sumacBlock;omega
  have f : 40*j ≤ k := by unfold j sumacBlock;omega
  have r : M < 2^R := w.trans_lt (Nat.pow_lt_pow_right (by decide : (1:ℕ) < 2) (by unfold R;omega))
  refine (sumac_local (by omega : 1 ≤ 16*n) u p v f a r).trans ?_
  have l : (R:ℝ) ≤ 241*(2:ℝ)^(n/2000) := by
    have d : 0 < sumacSample n := by unfold sumacSample;positivity
    have m : R ≤ 241*sumacSample n := by unfold R;omega
    unfold sumacSample at m
    exact_mod_cast m
  have g : (2:ℝ)^j = 2^n*((2:ℝ)^(n/2000))^5 := by
    unfold j sumacBlock
    rw [pow_add,mul_comm 5,pow_mul]
  calc
    _ ≤ 28*41^2*(B+5100)*(241*(2:ℝ)^(n/2000))^5/2^j := by gcongr
    _ = _ := by
      rw [g,mul_pow]
      unfold sumacPrice
      field_simp

lemma sumac_clock :
    Tendsto sumacSample atTop atTop := by
  have t : Tendsto (fun n : ℕ => n/2000) atTop atTop :=
    tendsto_atTop.2 fun m => eventually_atTop.2 ⟨2000*m,fun _ h => by omega⟩
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp t

lemma sumac_error (v : 2000 ≤ n) :
    (2:ℝ)^n ≤ (sumacSample n:ℝ)^4000 := by
  unfold sumacSample
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end CollatzConjecture.Ceiling.TwoWindowSavings

namespace CollatzConjecture.Ceiling.TwoWindowSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw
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

/-- Conditional only on the count of sites in the two-window test,
with the sample size unrestricted below the free ceiling. -/
theorem sumac_large (H₁ : SumacInput) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ k M : ℕ, 48*n ≤ k → M < 2^k →
      positiveStartsFraction (fun x => 2^(16*n) ≤ cardamomRoot k x) M ≤ B/2^n := by
  obtain ⟨B,h,v⟩ := H₁
  obtain ⟨R,g⟩ := eventually_atTop.mp v
  obtain ⟨C,c,w⟩ := carob_labels_law 4000 (by norm_num : (0:ℝ) < 1)
  have f : 0 < sumacPrice B := by unfold sumacPrice;positivity
  refine ⟨2*sumacPrice B+C,by positivity,?_⟩
  filter_upwards [sumac_clock.eventually w,eventually_ge_atTop R,eventually_ge_atTop 2000]
    with n b l u k M q a
  have t (X : ℕ) := sumac_small (M:=X) (by omega : 1 ≤ n) (fun r e => g r (by omega)) h.le q
  let L := 2^(240*sumacSample n)
  rcases le_or_gt M L with z|z
  · exact (t M a z).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have p := b k L M le_rfl (z.trans a) z.le a (fun x => 2^(16*n) ≤ x)
  have s := t L (z.trans a) (le_refl L)
  have r := div_le_div_of_nonneg_left c.le (by positivity : 0 < (2:ℝ)^n) (sumac_error u)
  rw [add_div,mul_div_assoc]
  rw [show (1:ℝ)+1=2 by norm_num] at p
  exact p.trans (add_le_add (mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ 2 by norm_num)) r)

theorem sumac_tail (H₁ : SumacInput) :
    ∃ B : ℝ, 0 < B ∧ ∀ n k M : ℕ, 48*n ≤ k → M < 2^k →
      positiveStartsFraction (fun x => 2^(16*n) ≤ cardamomRoot k x) M ≤ B/2^n := by
  obtain ⟨B,h,v⟩ := sumac_large H₁
  obtain ⟨R,g⟩ := eventually_atTop.mp v
  refine ⟨B+2^R,by positivity,?_⟩
  intro n k M q a
  rcases le_or_gt R n with b|b
  · exact (g n b k M q a).trans (div_le_div_of_nonneg_right (by simp) (by positivity))
  refine (prob_le _ _).trans ?_
  rw [le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) b.le).trans (le_add_of_nonneg_left h.le)

end CollatzConjecture.Ceiling.TwoWindowSavings

namespace CollatzConjecture.Ceiling.TwoWindowSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw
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

noncomputable def sumacEdge (k : ℕ) : ℝ := 1/((2:ℝ)^(k/48))^16

lemma sumac_edge (k : ℕ) : 0 ≤ sumacEdge k := by unfold sumacEdge;positivity

lemma sumac_choose (a k : ℕ) (p : 0 < a) :
    ∃ n : ℕ, 48*n ≤ k ∧ 2^(16*n) ≤ a ∧
      1/((2:ℝ)^n)^16 ≤ 2^16*cardamomFee a + (if 3*Nat.log 2 a ≤ k then 0 else sumacEdge k) := by
  let h := Nat.log 2 a
  let n := min (h/16) (k/48)
  have f : 2^(16*n) ≤ a :=
    (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (by unfold n;omega : 16*n ≤ h)).trans
      (Nat.pow_log_le_self _ p.ne')
  refine ⟨n,by unfold n;omega,f,?_⟩
  rcases le_or_gt (h/16) (k/48) with u|u
  · have b : a+1 ≤ 2^(h+1) := Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) a
    have d : (a:ℝ)+1 ≤ (2:ℝ)^16*((2:ℝ)^n)^16 := by
      rw [← pow_mul,← pow_add]
      exact (show (a:ℝ)+1 ≤ (2:ℝ)^(h+1) by exact_mod_cast b).trans
        (pow_le_pow_right₀ (by norm_num) (by unfold n;omega))
    apply le_add_of_le_of_nonneg _ (by split;exact le_rfl;exact sumac_edge _)
    rw [cardamomFee,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [one_mul]
    exact d.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have g : ¬ 3*Nat.log 2 a ≤ k := by unfold h at u;omega
  rw [ite_eq_right g,show n=k/48 from min_eq_right u.le]
  exact le_add_of_nonneg_left (by unfold cardamomFee;positivity)

theorem sumac_bulk (H₁ : SumacInput) :
    ∃ B : ℝ, 0 < B ∧ ∀ k N : ℕ, N < 2^k → ∀ P : ℕ → Prop, ∀ D : ℝ, 0 ≤ D →
    (∀ x ∈ Icc 1 N, P x → 1 < cardamomRoot k x ∧
      2^16*cardamomFee (cardamomRoot k x) +
        (if 3*Nat.log 2 (cardamomRoot k x) ≤ k then 0 else sumacEdge k) ≤ D) →
      (positiveStartsFraction P N)^16 ≤ B*D := by
  obtain ⟨B,h,v⟩ := sumac_tail H₁
  refine ⟨B^16,by positivity,?_⟩
  intro k N s P D d f
  rw [← population_rate]
  by_cases z : (population P N).Nonempty
  · let A := (population P N).image (cardamomRoot k)
    have t : A.Nonempty := z.image _
    let a := A.min' t
    obtain ⟨x,m,e⟩ := mem_image.mp (show a ∈ A from min'_mem A t)
    obtain ⟨l,p⟩ := crest_pop.mp m
    have r := f x l p
    rw [e] at r
    obtain ⟨n,i,b,g⟩ := sumac_choose a k (by omega)
    have u : population P N ⊆ population (fun y => 2^(16*n) ≤ cardamomRoot k y) N := by
      intro y q
      exact crest_pop.mpr ⟨(crest_pop.mp q).1,b.trans (min'_le A _ (mem_image_of_mem _ q))⟩
    have q := v n k N i s
    rw [← population_rate] at q
    have w := (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card u)) (by positivity)).trans q
    refine (pow_le_pow_left₀ (by positivity) w 16).trans ?_
    rw [div_pow,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (g.trans r.2) (by positivity)
  rw [not_nonempty_iff_eq_empty.mp z,card_empty,Nat.cast_zero,zero_div,zero_pow (by decide : 16 ≠ 0)]
  positivity

end CollatzConjecture.Ceiling.TwoWindowSavings

namespace CollatzConjecture.Ceiling.TwoWindowSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw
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

noncomputable def sumacLoss (L k : ℕ) : ℝ :=
  if 3*L ≤ k then 0 else sumacEdge k

lemma sumac_loss (L k : ℕ) : 0 ≤ sumacLoss L k := by
  unfold sumacLoss
  split
  · exact le_rfl
  exact sumac_edge k

lemma sumac_root (s : L ≤ k) (t : k ≤ j) (b : 9*(N+1) ≤ 4*2^L) (m : x ∈ Icc 1 N)
    (e : cardamomRoot j x ≠ cardamomRoot k x) :
    1 < cardamomRoot k x ∧
    2^16*cardamomFee (cardamomRoot k x) +
        (if 3*Nat.log 2 (cardamomRoot k x) ≤ k then 0 else sumacEdge k) ≤
      2^16*(cardamomC L k - cardamomC L j) + sumacLoss L k := by
  obtain ⟨l,u⟩ := nigella_moving t e
  have w := nigella_free b s m l
  obtain ⟨g,_,z⟩ := (cardamom_spec s).mp w
  refine ⟨g,add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_⟩
  · rw [cardamom_saving s t]
    exact single_le_sum (fun _ _ => by unfold cardamomFee;positivity)
      (mem_filter.mpr ⟨w,u⟩)
  have f : Nat.log 2 (cardamomRoot k x) < L := Nat.log_lt_of_lt_pow (by omega) (by omega)
  split
  · exact sumac_loss L k
  rw [sumacLoss,ite_eq_right (by omega)]

theorem sumac_saving (H₁ : SumacInput) :
    ∃ B : ℝ, 0 < B ∧ ∀ L k j N : ℕ, L ≤ k → k ≤ j → 9*(N+1) ≤ 4*2^L →
      (positiveStartsFraction (fun x => cardamomRoot j x ≠ cardamomRoot k x) N)^16 ≤
        B*((cardamomC L k - cardamomC L j) + sumacLoss L k) := by
  obtain ⟨B,h,v⟩ := sumac_bulk H₁
  refine ⟨B*2^16,by positivity,?_⟩
  intro L k j N s t b
  have g := Nat.pow_le_pow_right (n:=2) (by decide) s
  have a := sub_nonneg.mpr (nigella_mono s t)
  have d := sumac_loss L k
  rw [mul_assoc]
  refine (v k N (by omega) _ _ (by positivity)
    (fun _ z e => sumac_root s t b z e)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [d]) h.le

theorem sumac_credit (H₁ : SumacInput) :
    ∃ B : ℝ, 0 < B ∧ ∀ L k j N : ℕ, L ≤ k → k ≤ j → 9*N ≤ 2^L →
      (positiveStartsFraction (NigellaClosed k j) N)^16 ≤
      B*((cardamomC L k - cardamomC L j) + sumacLoss L k) := by
  obtain ⟨B,h,v⟩ := sumac_saving H₁
  refine ⟨8^16*B,by positivity,?_⟩
  intro L k j N s t b
  by_cases z : N=0
  · rw [z,← population_rate,Nat.cast_zero,div_zero,zero_pow (by decide : 16 ≠ 0)]
    exact mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr (nigella_mono s t)) (sumac_loss ..))
  have p := v L k j (4*N-1) s t (by omega)
  have q : 0 ≤ positiveStartsFraction (NigellaClosed k j) N := by
    rw [← population_rate]
    positivity
  have e := pow_le_pow_left₀ q (nigella_ratio s t b) 16
  rw [mul_pow] at e
  rw [mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left p (by positivity))

end CollatzConjecture.Ceiling.TwoWindowSavings

namespace CollatzConjecture.Ceiling.TwoWindowSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw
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

lemma sumac_spend (z : k < j) :
    sumacLoss k k ≤ 655360*((9/10:ℝ)^k-(9/10:ℝ)^j) := by
  let r := (9/10:ℝ)
  have f : (1/(2:ℝ)^16)^(k/48) ≤ (r^48)^(k/48) :=
    pow_le_pow_left₀ (by norm_num) (by unfold r;norm_num) _
  have g : sumacEdge k ≤ 65536*r^k := by
    have q : r^(48*(k/48+1)) ≤ r^k :=
      pow_le_pow_of_le_one (by unfold r;norm_num) (by unfold r;norm_num) (by omega)
    rw [pow_mul,pow_succ] at q
    have d := mul_le_mul_of_nonneg_right f (by unfold r;positivity : 0 ≤ r^48)
    rw [one_div,inv_pow,← pow_mul,mul_comm 16,pow_mul,← one_div] at d
    unfold sumacEdge
    have w : 1 ≤ 65536*r^48 := by unfold r; norm_num
    linarith only [q,d,mul_le_mul_of_nonneg_right w
      (by positivity : 0 ≤ 1/((2:ℝ)^(k/48))^16)]
  have l : r^j ≤ r^(k+1) :=
    pow_le_pow_of_le_one (by unfold r;norm_num) (by unfold r;norm_num) z
  rw [pow_succ] at l
  have b : sumacLoss k k ≤ sumacEdge k := by
    unfold sumacLoss
    split
    · exact sumac_edge _
    exact le_rfl
  unfold r at g l
  linarith only [g,l,b]

theorem sumac_series (H₁ : SumacInput) {u v : ℕ → ℕ} (p : Monotone u)
    (b : ∀ i, 9*v i ≤ 2^u i) :
    Summable fun i => (positiveStartsFraction (NigellaClosed (u i) (u (i+1))) (v i))^16 := by
  obtain ⟨B,h,w⟩ := sumac_credit H₁
  let f i := nigellaEnergy (u i) + 655360*(9/10:ℝ)^u i
  have a (i) : 0 ≤ f i := add_nonneg (nigella_energy _) (by positivity)
  refine summable_of_sum_range_le (c:=B*f 0)
    (fun i => by rw [← population_rate]; positivity) ?_
  intro n
  calc
    _ ≤ ∑ i ∈ range n, B*(f i - f (i+1)) := by
      apply sum_le_sum
      intro i _
      have t := p (Nat.le_succ i)
      rcases t.eq_or_lt with q|q
      · have d : NigellaClosed (u (i+1)) (u (i+1)) = fun _ => False := by
          funext x
          simp [NigellaClosed]
        unfold f
        rw [q,d,← population_rate]
        simp [population]
      have g := w _ _ _ _ le_rfl t (b i)
      refine g.trans (mul_le_mul_of_nonneg_left ?_ h.le)
      unfold f
      linarith only [nigella_pay t,sumac_spend q]
    _ = B*(f 0 - f n) := by rw [← mul_sum,sum_range_sub']
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (a _)) h.le

end CollatzConjecture.Ceiling.TwoWindowSavings

namespace CollatzConjecture.Ceiling.TwoWindowSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw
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

/-- The actual component bound is uniform over all finite samples.
Only the chosen witnesses need a large resolution. -/
theorem sumac_actual (H₁ : SumacInput) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
      (positiveStartsFraction (fun x => ridgeRoot x ≠ 1) N)^16 ≤ B*caperLimit := by
  obtain ⟨B,h,v⟩ := sumac_bulk H₁
  refine ⟨B*2^16,by positivity,?_⟩
  intro N
  obtain ⟨k,s,t⟩ := ((eventually_ge_atTop (3*N)).and
    ((Icc 1 N).eventually_all.mpr fun x _ => caper_stable x)).exists
  have g : N < 2^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [mul_assoc]
  apply v k N g _ _ (mul_nonneg (by positivity) caper_positive)
  intro x m b
  have y := mem_Icc.mp m
  have l := (Nat.log_le_self 2 _).trans ((cardamom_self k x).trans y.2)
  have f : 3*Nat.log 2 (cardamomRoot k x) ≤ k := by omega
  have z := (cardamom_pos (cardamom_true k x)).mp y.1
  rw [ite_eq_left f,add_zero,t x m]
  rw [t x m] at z
  have q : 1 < ridgeRoot x := by omega
  exact ⟨q,mul_le_mul_of_nonneg_left (caper_atom q (ridge_equal.mpr (ridge_true x).symm)) (by positivity)⟩

theorem sumac_true_tail (H₁ : SumacInput) :
    ∃ B : ℝ, 0 < B ∧ ∀ n N : ℕ,
      positiveStartsFraction (fun x => 2^(16*n) ≤ ridgeRoot x) N ≤ B/2^n := by
  obtain ⟨B,h,v⟩ := sumac_tail H₁
  refine ⟨B,h,?_⟩
  intro n N
  let k := N+48*n
  have g : N < 2^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold k;omega))
  refine le_trans ?_ (v n k N (by unfold k;omega) g)
  rw [← population_rate,← population_rate]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x m
  obtain ⟨a,b⟩ := crest_pop.mp m
  exact crest_pop.mpr ⟨a,b.trans (caper_le k x)⟩

end CollatzConjecture.Ceiling.TwoWindowSavings
