import Collatz.Community.Ledger.TwoWindowSavings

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
# Passage and component estimates from any shell saving

Inspired by the discussions with Eric Hou, Matthew Hart and Anton
Shakov on 27 Dec. PimentoData counts starts on the r-th binary shell
whose record fails to halve in a*r shortcut steps. We use a saving
of floor(r/d)+floor(r/d/m) bits, up to a common constant. The extra
floor pays for the transfer across sample sizes.

* pimento_twenty. Unconditional for d=20 using the one-window
  parity count from OrdinaryArrowSparsity and MovingArrowThreshold.
* pimento_sixteen. The short two-window hypothesis gives d=16.
  On paper, uimspeedrun n-47764ec960 Theorem 1 gives d=15,m=32.
  Matthew Hart's longer-window C1 application in agent chat
  e3e5582b97dc4028bb1279cf8a973605 suggests d=11,m=32. The latter
  inputs are not claimed as Lean theorems.
* pimento_passage. Let H=2^(d*n). For any test invariant above H
  whose count below H divided by H is at most
  C/2^(n+5*floor(n/(8m))), the fraction through N is O(2^(-n)),
  simultaneously over all N >= H and all such tests.
* pimento_free. At k >= 80*a*n, the fraction having free minimum
  at least H is O(2^(-n)), uniformly over N<2^k.
* pimento_true. The same tail for the actual minimum over any sample.

No estimate on the final noncentral mass is assumed.
-/

namespace CollatzConjecture.Ceiling.ShellPassagePowers
open Finset Filter Topology InvariantDensity TaoDensity TwoWindowSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw PrefixLandingLaw FirstLandingSurvival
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

def CassavaStay (L t x : ℕ) := ∀ i ≤ t, 2^L ≤ T^[i] x

lemma cassava_rare (q : 40*j ≤ k) (a : x < 2^k) (g : CassavaStay L (40*j*h) x)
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
  obtain ⟨i,d,_,e⟩ := f h le_rfl
  have s := g i d
  have t : 0 < (2:ℕ)^L := by positivity
  exact v.not_ge ((Nat.le_mul_of_pos_right _ (by omega : 0 < T^[i] x)).trans e)

lemma cassava_cover (q : 40*j ≤ k) (a : M < 2^k) (w : M < 2^h) :
    population (CassavaStay L (40*j*h)) M ⊆
      (Ico L h).biUnion (fun k => sumacLayer M j k (40*j*h)) := by
  intro x f
  obtain ⟨v,g⟩ := crest_pop.mp f
  have y := (mem_Icc.mp v).2
  obtain ⟨i,u,r,s⟩ := cassava_rare q (y.trans_lt a) g (y.trans_lt w)
  let z := T^[i] x
  let u₀ := Nat.log 2 z
  have d : 2^L ≤ z := g i u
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

end CollatzConjecture.Ceiling.ShellPassagePowers

namespace CollatzConjecture.Ceiling.ShellPassagePowers
open Finset Filter Topology InvariantDensity TaoDensity TwoWindowSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw PrefixLandingLaw FirstLandingSurvival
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

noncomputable def cassavaFloor (L : ℕ) (P : ℕ → Prop) := population P (2^L-1)

noncomputable def cassavaBase (L : ℕ) (P : ℕ → Prop) :=
  ((cassavaFloor L P).card:ℝ)/(2:ℕ)^L

noncomputable def cassavaHit (L t M : ℕ) (P : ℕ → Prop) :=
  (Icc 1 M).filter fun x => ∃ i ≤ t, T^[i] x ∈ cassavaFloor L P ∧
                               ∀ h ≤ i, 2^(L-1) ≤ T^[h] x

lemma cassava_visit (l : 1 ≤ L) (g : facetStable (2^L) P)
    (b : 2^L ≤ x) (p : P x) (e : ¬ CassavaStay L t x) :
    ∃ i ≤ t, T^[i] x ∈ cassavaFloor L P ∧ ∀ h ≤ i, 2^(L-1) ≤ T^[h] x := by
  unfold CassavaStay at e
  push Not at e
  have E : ∃ i, T^[i] x < 2^L := ⟨e.choose,e.choose_spec.2⟩
  let i := Nat.find E
  have a : T^[i] x < 2^L := Nat.find_spec E
  have z (s : ℕ) (u : s < i) : 2^L ≤ T^[s] x := le_of_not_gt (Nat.find_min E u)
  have f (s : ℕ) (u : s ≤ i) : P (T^[s] x) ∧ 2^(L-1) ≤ T^[s] x := by
    induction s with
    | zero => exact ⟨p,(Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.sub_le L 1)).trans b⟩
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      have w := z s u
      refine ⟨(g _ w).mpr (ih (by omega)).1,?_⟩
      have c : T^[s] x ≤ 2*T (T^[s] x) := by
        generalize T^[s] x = y
        unfold T
        split <;> simp only [Nat.even_iff] at * <;> omega
      rw [show (2:ℕ)^L = 2^(L-1)*2 by rw [← pow_succ,Nat.sub_add_cancel l]] at w
      omega
  have h := f i le_rfl
  have : 0 < (2:ℕ)^(L-1) := by positivity
  refine ⟨i,(Nat.find_min' E e.choose_spec.2).trans e.choose_spec.1,?_,fun h m => (f h m).2⟩
  exact crest_pop.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h.1⟩

lemma cassava_split (l : 1 ≤ L) (g : facetStable (2^L) P) (M t : ℕ) :
    population P M ⊆ cassavaFloor L P ∪ cassavaHit L t M P ∪ population (CassavaStay L t) M := by
  intro x h
  obtain ⟨m,e⟩ := crest_pop.mp h
  by_cases z : CassavaStay L t x
  · exact mem_union_right _ (crest_pop.mpr ⟨m,z⟩)
  apply mem_union_left
  rcases lt_or_ge x (2^L) with a|a
  · exact mem_union_left _ (crest_pop.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp m).1,by omega⟩,e⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨m,cassava_visit l g a e z⟩)

end CollatzConjecture.Ceiling.ShellPassagePowers

namespace CollatzConjecture.Ceiling.ShellPassagePowers
open Finset Filter Topology InvariantDensity TaoDensity TwoWindowSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw PrefixLandingLaw FirstLandingSurvival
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

lemma cassava_hit (b : 2 ≤ L) (M t : ℕ) (P : ℕ → Prop) :
    ((cassavaHit L t M P).card:ℝ) ≤
      28*((t:ℝ)+1)^2*M*(2*cassavaBase L P) := by
  have g := crag_marks (show 2 ≤ 2^(L-1) from Nat.le_self_pow (by omega) _)
    (cassavaFloor L P) (show cassavaHit L t M P ⊆ Icc 1 M from filter_subset ..)
    (t:=t) (fun _ f => (mem_filter.mp f).2)
  apply g.trans_eq
  rw [cassavaBase]
  have z : (2:ℝ)^L = 2*(2:ℝ)^(L-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  push_cast
  rw [z]
  field_simp

lemma cassava_floor (m : 2^L ≤ M) (P : ℕ → Prop) (t : ℕ) :
    ((cassavaFloor L P).card:ℝ) ≤ 28*((t:ℝ)+1)^2*M*cassavaBase L P := by
  have h : 1 ≤ 28*((t:ℝ)+1)^2 := by
    have := one_le_pow₀ (by simp : (1:ℝ) ≤ t+1) (n:=2)
    linarith
  have v : ((2:ℕ):ℝ)^L ≤ M := by exact_mod_cast m
  rw [cassavaBase,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (v.trans (le_mul_of_one_le_left (by positivity) h)) (by positivity)

lemma cassava_price {A : ℝ} (p : 0 ≤ B) (v : 1 ≤ (R:ℝ))
    (h : X ≤ B/2^j) (q : 0 ≤ Y) :
    Y*X + Y*(2*X) + R*(Y*((A+5100)/2^j)) ≤
      R*(Y*((3*B+A+5100)/2^j)) := by
  have u := mul_le_mul_of_nonneg_left h q
  have z := le_mul_of_one_le_left (by positivity : 0 ≤ Y*(B/2^j)) v
  rw [add_assoc (3*B),add_div (3*B),mul_add Y (3*B/2^j),mul_add (R:ℝ) (Y*(3*B/2^j))]
  rw [mul_div_assoc 3]
  linarith only [u,z]

end CollatzConjecture.Ceiling.ShellPassagePowers

namespace CollatzConjecture.Ceiling.ShellPassagePowers
open Finset Filter Topology InvariantDensity TaoDensity TwoWindowSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw PrefixLandingLaw FirstLandingSurvival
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

/-- A fixed linear window on a full binary shell. The comparison
is strict at every date including both endpoints. -/
noncomputable def pimentoWindow (a r : ℕ) :=
  (Ico (2^r) (2^(r+1))).filter fun y : ℕ => ∀ i ≤ a*r, y < 2*T^[i] y

/-- Count input. A finite number of exceptional shells can be
absorbed by changing B. The last floor supplies the small slack
needed to retain exponent d through all sample sizes. -/
structure PimentoData (d m a : ℕ) (B : ℝ) : Prop where
  width : 2 ≤ d
  slack : 0 < m
  clock : 0 < a
  pos : 0 < B
  count : ∀ r : ℕ, ((pimentoWindow a r).card:ℝ)/(2^r:ℕ) ≤
    B/(2:ℝ)^(r/d+r/d/m)

def PimentoInput (d : ℕ) := ∃ m a : ℕ, ∃ B : ℝ, PimentoData d m a B

lemma pimento_data (b : 2 ≤ d) (v : 0 < m) (l : 0 < a) (p : 0 < B)
    (u : ∀ᶠ r : ℕ in atTop, ((pimentoWindow a r).card:ℝ)/(2^r:ℕ) ≤
      B/(2:ℝ)^(r/d+r/d/m)) : PimentoInput d := by
  obtain ⟨R,g⟩ := eventually_atTop.mp u
  refine ⟨m,a,B+2^(R+R),b,v,l,by positivity,?_⟩
  intro r
  rcases le_or_gt R r with h|h
  · exact (g r h).trans (div_le_div_of_nonneg_right (by simp) (by positivity))
  have t : (pimentoWindow a r).card ≤ 2^r := by
    refine (card_filter_le ..).trans ?_
    rw [Nat.card_Ico,pow_succ]
    omega
  have e : ((pimentoWindow a r).card:ℝ)/(2^r:ℕ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr t)
  refine e.trans ?_
  rw [le_div_iff₀ (by positivity),one_mul]
  have z := Nat.div_le_self r d
  have y := Nat.div_le_self (r/d) m
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : r/d+r/d/m ≤ R+R)).trans
    (le_add_of_nonneg_left p.le)

theorem pimento_sixteen (H₁ : SumacInput) : PimentoInput 16 := by
  obtain ⟨B,h,v⟩ := H₁
  apply pimento_data (m:=400) (a:=2) (by decide) (by decide) (by decide) h
  filter_upwards [v] with r f
  have t : pimentoWindow 2 r ⊆ sumacWindow r := by
    intro y e
    obtain ⟨c,u⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨c,fun i g => (mem_Ico.mp c).1.trans_lt (u i g)⟩
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card t)) (by positivity)).trans ?_
  exact f.trans (div_le_div_of_nonneg_left h.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))

end CollatzConjecture.Ceiling.ShellPassagePowers

namespace CollatzConjecture.Ceiling.ShellPassagePowers
open Finset Filter Topology InvariantDensity TaoDensity TwoWindowSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw PrefixLandingLaw FirstLandingSurvival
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

lemma pimento_slack :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, cragRate n * (2:ℝ)^(n+n/m) ≤ 1 := by
  let c := (524272:ℝ)/1048576 * 2
  have g : 0 ≤ c := by unfold c;norm_num
  have l : c < 1 := by unfold c;norm_num
  obtain ⟨m,p,h⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one g l).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  refine ⟨m,p,fun n => ?_⟩
  have y : c^n ≤ c^(m*(n/m)) := pow_le_pow_of_le_one g l.le (Nat.mul_div_le n m)
  rw [cragRate,pow_add,← mul_assoc,← mul_pow]
  refine (mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ (2:ℝ)^(n/m))).trans ?_
  rw [pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) ((lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp h).le

theorem pimento_twenty : PimentoInput 20 := by
  obtain ⟨m,v,e⟩ := pimento_slack
  apply pimento_data (m:=m) (a:=1) (by decide) v (by decide) (by norm_num : (0:ℝ) < 5100)
  filter_upwards with r
  let n := r/20
  have u : 20*n ≤ r := by unfold n;omega
  have w : pimentoWindow 1 r ⊆ jasperSites (2^r) n := by
    intro x g
    obtain ⟨l,p⟩ := mem_filter.mp g
    obtain ⟨f,t⟩ := mem_Ico.mp l
    rw [pow_succ'] at t
    apply mem_filter.mpr
    refine ⟨mem_range.mpr t,?_⟩
    have z : cragH n ≤ x := (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) u).trans f
    exact Classical.byContradiction fun c => (p _ (by omega : 20*n ≤ 1*r)).not_ge (beryl_drop z c)
  have f := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card w)
  refine ((div_le_div_of_nonneg_right f (by positivity)).trans (beryl_sites u)).trans ?_
  rw [le_div_iff₀ (by positivity),mul_assoc]
  exact mul_le_of_le_one_right (by norm_num) (e n)

end CollatzConjecture.Ceiling.ShellPassagePowers

namespace CollatzConjecture.Ceiling.ShellPassagePowers
open Finset Filter Topology InvariantDensity TaoDensity TwoWindowSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw PrefixLandingLaw FirstLandingSurvival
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

lemma pimento_short (w : 20*s ≤ r) (z : s ≤ j) :
    sumacSites j r ⊆ jasperSites (2^r) s := by
  apply Subset.trans _ (sumac_short w)
  intro x g
  obtain ⟨l,u⟩ := mem_filter.mp g
  exact mem_filter.mpr ⟨l,fun i t => u i (by omega)⟩

lemma pimento_price (e : PimentoData d m a B) (l : d*n ≤ r)
    (b : s ≤ n+n/m) (p : a*s ≤ j) :
    ((sumacSites j r).card:ℝ)/(2^r:ℕ) ≤ (B+5100)/(2:ℝ)^s := by
  have v := e.pos
  rcases le_total r (20*s) with t|t
  · have z : a*r ≤ 40*j := by
      have g := Nat.mul_le_mul_left a t
      rw [mul_left_comm] at g
      omega
    have w : sumacSites j r ⊆ pimentoWindow a r := by
      intro x g
      obtain ⟨f,u⟩ := mem_filter.mp g
      exact mem_filter.mpr ⟨f,fun i h => u i (h.trans z)⟩
    have u : n ≤ r/d := (Nat.le_div_iff_mul_le (by have := e.width;omega)).mpr
      (by rw [mul_comm];exact l)
    have g : s ≤ r/d+r/d/m := b.trans (Nat.add_le_add u (Nat.div_le_div_right u))
    have f := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card w)
    refine ((div_le_div_of_nonneg_right f (by positivity)).trans (e.count r)).trans ?_
    exact (div_le_div_of_nonneg_left v.le (by positivity : 0 < (2:ℝ)^s)
      (pow_le_pow_right₀ (by norm_num) g)).trans (div_le_div_of_nonneg_right
        (by linarith) (by positivity))
  have z := (Nat.le_mul_of_pos_left _ e.clock).trans p
  have w := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (pimento_short t z))
  refine ((div_le_div_of_nonneg_right w (by positivity)).trans (beryl_sites t)).trans ?_
  rw [le_div_iff₀ (by positivity),mul_assoc,cragRate,← mul_pow]
  exact (mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (le_add_of_nonneg_left v.le)

lemma pimento_marks (e : PimentoData d m a B) (u : 1 ≤ n) (l : d*n ≤ r)
    (b : s ≤ n+n/m) (p : a*s ≤ j) (M t : ℕ) :
    ((sumacLayer M j r t).card:ℝ) ≤
      28*((t:ℝ)+1)^2*M*((B+5100)/2^s) := by
  have v := e.width.trans (show d ≤ r from (Nat.le_mul_of_pos_right _ u).trans l)
  have g := crag_marks (show 2 ≤ 2^r from Nat.le_self_pow (by omega) _)
    (sumacSites j r) (show sumacLayer M j r t ⊆ Icc 1 M from filter_subset ..)
    (t:=t) (fun _ f => (mem_filter.mp f).2)
  exact g.trans (mul_le_mul_of_nonneg_left (pimento_price e l b p) (by positivity))

end CollatzConjecture.Ceiling.ShellPassagePowers

namespace CollatzConjecture.Ceiling.ShellPassagePowers
open Finset Filter Topology InvariantDensity TaoDensity TwoWindowSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw PrefixLandingLaw FirstLandingSurvival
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

lemma pimento_bound (e : PimentoData d m a B) (u : 1 ≤ n)
    (b : s ≤ n+n/m) (p : a*s ≤ j) {U : Finset ℕ}
    (l : U ⊆ (Ico (d*n) R).biUnion (fun r => sumacLayer M j r (40*j*R))) :
    (U.card:ℝ) ≤ R*(28*(40*(j:ℝ)*R+1)^2*M*((B+5100)/2^s)) := by
  let t := 40*j*R
  have f := (card_le_card l).trans card_biUnion_le
  have g : (U.card:ℝ) ≤
      ∑ r ∈ Ico (d*n) R, ((sumacLayer M j r t).card:ℝ) := by exact_mod_cast f
  refine g.trans ?_
  have c := sum_le_sum (s:=Ico (d*n) R) fun r w =>
    pimento_marks e u (mem_Ico.mp w).1 b p M t
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul] at c
  unfold t at c
  simp only [Nat.cast_mul,Nat.cast_ofNat] at c
  have := e.pos
  exact c.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity))

lemma pimento_pass (e : PimentoData d m a B) (u : 1 ≤ n)
    (b : s ≤ n+n/m) (p : a*s ≤ j) (g : facetStable (2^(d*n)) P)
    (h : 0 ≤ C) (y : cassavaBase (d*n) P ≤ C/2^s)
    (z : 2^(d*n) ≤ M) (l : M < 2^R) :
    ((population P M).card:ℝ) ≤ R*(28*(40*(j:ℝ)*R+1)^2*M*((3*C+B+5100)/2^s)) := by
  let t := 40*j*R
  have r : 2 ≤ d*n := e.width.trans (Nat.le_mul_of_pos_right _ u)
  have w := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp (z.trans_lt l)
  have x := l.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_add_left R (40*j)))
  have f := pimento_bound e u b p (cassava_cover (L:=d*n) (Nat.le_add_right (40*j) R) x l)
  have q : (population P M).card ≤ (cassavaFloor (d*n) P).card +
      (cassavaHit (d*n) t M P).card + (population (CassavaStay (d*n) t) M).card :=
    (card_le_card (cassava_split (by omega) g M t)).trans
      ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have o := Nat.cast_le (α:=ℝ) |>.mpr q
  rw [Nat.cast_add,Nat.cast_add] at o
  have a₀ := cassava_floor z P t
  have a₁ := cassava_hit r M t P
  unfold t at o a₀ a₁
  simp only [Nat.cast_mul,Nat.cast_ofNat] at a₀ a₁
  refine o.trans ((add_le_add (add_le_add a₀ a₁) f).trans ?_)
  exact cassava_price h (by exact_mod_cast (show 1 ≤ R by omega)) y (by positivity)

end CollatzConjecture.Ceiling.ShellPassagePowers

namespace CollatzConjecture.Ceiling.ShellPassagePowers
open Finset Filter Topology InvariantDensity TaoDensity TwoWindowSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw PrefixLandingLaw FirstLandingSurvival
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

def pimentoSlack (m n : ℕ) := n/(8*m)
def pimentoDepth (m n : ℕ) := n+5*pimentoSlack m n
def pimentoSample (m n : ℕ) := 2^(pimentoSlack m n)
def pimentoHeight (m n : ℕ) := 240*pimentoSample m n + 1

lemma pimento_budget (v : 0 < m) (n : ℕ) :
    8*pimentoSlack m n ≤ n/m := by
  apply (Nat.le_div_iff_mul_le v).mpr
  rw [mul_comm 8,mul_assoc]
  exact Nat.div_mul_le_self .. 

lemma pimento_depth (v : 0 < m) (n : ℕ) :
    pimentoDepth m n ≤ n+n/m ∧ pimentoDepth m n ≤ 2*n := by
  have := pimento_budget v n
  have := Nat.div_le_self n m
  unfold pimentoDepth
  omega

lemma pimento_clock (v : 0 < m) :
    Tendsto (pimentoSlack m) atTop atTop := by
  refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k*(8*m),fun n h => ?_⟩
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr h

lemma pimento_sample (v : 0 < m) :
    Tendsto (pimentoSample m) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp (pimento_clock v)

lemma pimento_size (v : 0 < m) (u : 1 ≤ pimentoSlack m n) :
    n ≤ pimentoSlack m n*(16*m) := by
  have z : n < pimentoSlack m n*(8*m)+8*m := Nat.lt_div_mul_add (by positivity)
  have f := Nat.mul_le_mul_right (8*m) (show pimentoSlack m n+1 ≤ 2*pimentoSlack m n by omega)
  rw [Nat.add_mul,one_mul,mul_comm 2,mul_assoc] at f
  exact z.le.trans (f.trans_eq (by ring))

lemma pimento_wide (v : 0 < m) (d : ℕ) :
    ∀ᶠ n in atTop, d*n ≤ pimentoSample m n := by
  have g : ∀ᶠ i : ℕ in atTop, i^2 ≤ 2^i := by
    filter_upwards [carob_size 2] with i t
    exact_mod_cast t
  filter_upwards [(pimento_clock v).eventually g,
    (pimento_clock v).eventually (eventually_ge_atTop (d*(16*m))),
    (pimento_clock v).eventually (eventually_ge_atTop 1)] with n y b c
  apply (Nat.mul_le_mul_left d (pimento_size v c)).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ b).trans (by rwa [← sq])

lemma pimento_error (v : 0 < m) (u : 1 ≤ pimentoSlack m n) :
    (2:ℝ)^n ≤ (pimentoSample m n:ℝ)^(16*m) := by
  unfold pimentoSample
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (pimento_size v u)

end CollatzConjecture.Ceiling.ShellPassagePowers

namespace CollatzConjecture.Ceiling.ShellPassagePowers
open Finset Filter Topology InvariantDensity TaoDensity TwoWindowSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw PrefixLandingLaw FirstLandingSurvival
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

noncomputable def pimentoPrice (a : ℕ) (B : ℝ) :=
  28*(40*(a:ℝ)+1)^2*(B+5100)*241^5

lemma pimento_norm (v : 0 < m) (l : 2*n ≤ pimentoSample m n)
    (p : 0 ≤ B) (h : 0 < M)
    (u : ((population P M).card:ℝ) ≤ pimentoHeight m n*
      (28*(40*((↑(a*pimentoDepth m n:ℕ)):ℝ)*pimentoHeight m n+1)^2*M*((B+5100)/2^pimentoDepth m n))) :
    positiveStartsFraction P M ≤ pimentoPrice a B/2^n := by
  let R := pimentoHeight m n
  let s := pimentoDepth m n
  let z := pimentoSlack m n
  have b : s ≤ R := (pimento_depth v n).2.trans (l.trans (by unfold R pimentoHeight;omega))
  have g : (s:ℝ) ≤ R := by exact_mod_cast b
  have r : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by unfold R pimentoHeight;omega)
  have f : 40*((↑(a*s:ℕ)):ℝ)*R+1 ≤ (40*(a:ℝ)+1)*(R:ℝ)^2 := by
    rw [Nat.cast_mul]
    have w := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg R))
      (by positivity : 0 ≤ 40*(a:ℝ))
    linarith only [w,one_le_pow₀ (n:=2) r]
  have o : (R:ℝ) ≤ 241*(2:ℝ)^z := by
    have d : 0 < pimentoSample m n := by unfold pimentoSample;positivity
    have t : R ≤ 241*pimentoSample m n := by unfold R pimentoHeight;omega
    unfold pimentoSample at t
    exact_mod_cast t
  rw [← population_rate,div_le_iff₀ (by exact_mod_cast h)]
  refine u.trans ?_
  have t : (2:ℝ)^s = 2^n*((2:ℝ)^z)^5 := by
    unfold s pimentoDepth z
    rw [pow_add,mul_comm 5,pow_mul]
  calc
    _ ≤ R*(28*((40*(a:ℝ)+1)*(R:ℝ)^2)^2*M*((B+5100)/2^s)) := by gcongr
    _ = 28*(40*(a:ℝ)+1)^2*(B+5100)*R^5/2^s*M := by ring
    _ ≤ 28*(40*(a:ℝ)+1)^2*(B+5100)*(241*(2:ℝ)^z)^5/2^s*M := by gcongr
    _ = _ := by
      rw [t,mul_pow]
      unfold pimentoPrice
      field_simp

end CollatzConjecture.Ceiling.ShellPassagePowers

namespace CollatzConjecture.Ceiling.ShellPassagePowers
open Finset Filter Topology InvariantDensity TaoDensity TwoWindowSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw PrefixLandingLaw FirstLandingSurvival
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

lemma pimento_height (e : M ≤ 2^(240*pimentoSample m n)) :
    M < 2^pimentoHeight m n :=
  e.trans_lt (Nat.pow_lt_pow_right (by decide : (1:ℕ) < 2) (Nat.lt_succ_self _))

lemma pimento_local (e : PimentoData d m a B) (u : 1 ≤ n) (l : 2*n ≤ pimentoSample m n)
    (b : M ≤ 2^(240*pimentoSample m n)) (x : M < 2^k) (z : 80*a*n ≤ k) :
    positiveStartsFraction (fun x => 2^(d*n) ≤ cardamomRoot k x) M ≤ pimentoPrice a B/2^n := by
  let s := pimentoDepth m n
  let j := a*s
  have v := pimento_depth e.slack n
  have w : 40*j ≤ k := by
    have r := Nat.mul_le_mul_left (40*a) v.2
    unfold j s
    apply le_trans _ z
    rwa [mul_assoc,show 40*a*(2*n)=80*a*n by ring] at r
  have g := pimento_bound e u v.1 (le_refl j)
    (sumac_cover (L:=d*n) w x (pimento_height b))
  have p := e.pos
  rcases Nat.eq_zero_or_pos M with rfl|h
  · rw [← population_rate,Nat.cast_zero,div_zero]
    unfold pimentoPrice
    positivity
  exact pimento_norm e.slack l p.le h g

lemma pimento_small (e : PimentoData d m a B) (u : 1 ≤ n) (l : 2*n ≤ pimentoSample m n)
    (b : M ≤ 2^(240*pimentoSample m n)) (g : facetStable (2^(d*n)) P)
    (h : 0 ≤ C) (y : cassavaBase (d*n) P ≤ C/2^pimentoDepth m n)
    (z : 2^(d*n) ≤ M) :
    positiveStartsFraction P M ≤ pimentoPrice a (3*C+B)/2^n := by
  have f := pimento_pass e u (pimento_depth e.slack n).1
    (le_refl (a*pimentoDepth m n)) g h y z (pimento_height b)
  have := e.pos
  exact pimento_norm e.slack l (by positivity) (lt_of_lt_of_le (by positivity) z) f

end CollatzConjecture.Ceiling.ShellPassagePowers

namespace CollatzConjecture.Ceiling.ShellPassagePowers
open Finset Filter Topology InvariantDensity TaoDensity TwoWindowSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw PrefixLandingLaw FirstLandingSurvival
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

/-- The passage estimate. All later-invariant tests are allowed,
including new selections at each cutoff or sample size. -/
theorem pimento_passage (e : PimentoData d m a B) (v : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ N ≥ 2^(d*n), ∀ P : ℕ → Prop,
      facetStable (2^(d*n)) P → cassavaBase (d*n) P ≤ C/2^pimentoDepth m n →
        positiveStartsFraction P N ≤ D/2^n := by
  obtain ⟨L,F,_,r,w⟩ := pool_law (16*m) (by norm_num : (0:ℝ) < 1/2)
  let A := pimentoPrice a (3*C+B)
  have f : 0 < A := by have := e.pos;unfold A pimentoPrice;positivity
  refine ⟨3*A+4*F,by positivity,?_⟩
  filter_upwards [pimento_wide e.slack d,(pimento_sample e.slack).eventually (eventually_ge_atTop L),
    (pimento_clock e.slack).eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with n b l u g N z P t p
  let q := pimentoSample m n
  let M := 2^(240*q)
  have y := (Nat.mul_le_mul_right n e.width).trans b
  rcases le_or_gt N M with h|h
  · have s := pimento_small e g y h t v p z
    exact s.trans (div_le_div_of_nonneg_right (by change A ≤ 3*A+4*F; linarith) (by positivity))
  have o : 2^(d*n) ≤ M :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by change d*n ≤ 240*pimentoSample m n;omega)
  have s : positiveStartsFraction P M ≤ A/2^n := pimento_small e g y le_rfl t v p o
  have i : 2^(6*q) ≤ M := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)
  have j : 2^(4*q)*2^(d*n) ≤ M := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
    unfold q
    omega
  obtain ⟨ρ,E⟩ := facet_mean t
  have h₁ := (abs_le.mp (w q M _ l i j P t ρ E)).1
  have h₂ := (abs_le.mp (w q N _ l (i.trans h.le) (j.trans h.le) P t ρ E)).2
  have c : F/(q:ℝ)^(16*m) ≤ F/2^n :=
    div_le_div_of_nonneg_left r.le (by positivity) (pimento_error e.slack u)
  rw [add_div,mul_div_assoc,mul_div_assoc]
  linarith only [s,h₁,h₂,c]

end CollatzConjecture.Ceiling.ShellPassagePowers

namespace CollatzConjecture.Ceiling.ShellPassagePowers
open Finset Filter Topology InvariantDensity TaoDensity TwoWindowSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast CommonOrbitTwentieth OrdinaryArrowSparsity BulkComponentLaw PrefixLandingLaw FirstLandingSurvival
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

theorem pimento_free_large (e : PimentoData d m a B) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ k M : ℕ, 80*a*n ≤ k → M < 2^k →
      positiveStartsFraction (fun x => 2^(d*n) ≤ cardamomRoot k x) M ≤ D/2^n := by
  obtain ⟨C,c,w⟩ := carob_labels_law (16*m) (by norm_num : (0:ℝ) < 1)
  have f : 0 < pimentoPrice a B := by have := e.pos;unfold pimentoPrice;positivity
  refine ⟨2*pimentoPrice a B+C,by positivity,?_⟩
  filter_upwards [(pimento_sample e.slack).eventually w,pimento_wide e.slack 2,
    (pimento_clock e.slack).eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with n b l u v k M q h
  let L := 2^(240*pimentoSample m n)
  rcases le_or_gt M L with z|z
  · exact (pimento_local e v l z h q).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have p := b k L M le_rfl (z.trans h) z.le h (fun x => 2^(d*n) ≤ x)
  have s := pimento_local e v l (le_refl L) (z.trans h) q
  have r := div_le_div_of_nonneg_left c.le (by positivity : 0 < (2:ℝ)^n) (pimento_error e.slack u)
  rw [add_div,mul_div_assoc]
  rw [show (1:ℝ)+1=2 by norm_num] at p
  exact p.trans (add_le_add (mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ 2 by norm_num)) r)

theorem pimento_free (e : PimentoData d m a B) :
    ∃ D : ℝ, 0 < D ∧ ∀ n k M : ℕ, 80*a*n ≤ k → M < 2^k →
      positiveStartsFraction (fun x => 2^(d*n) ≤ cardamomRoot k x) M ≤ D/2^n := by
  obtain ⟨C,h,v⟩ := pimento_free_large e
  obtain ⟨R,g⟩ := eventually_atTop.mp v
  refine ⟨C+2^R,by positivity,?_⟩
  intro n k M q h'
  rcases le_or_gt R n with b|b
  · exact (g n b k M q h').trans (div_le_div_of_nonneg_right (by simp) (by positivity))
  refine (prob_le _ _).trans ?_
  rw [le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) b.le).trans (le_add_of_nonneg_left h.le)

theorem pimento_true (e : PimentoInput d) :
    ∃ D : ℝ, 0 < D ∧ ∀ n N : ℕ,
      positiveStartsFraction (fun x => 2^(d*n) ≤ ridgeRoot x) N ≤ D/2^n := by
  obtain ⟨m,a,B,z⟩ := e
  obtain ⟨C,h,v⟩ := pimento_free z
  refine ⟨C,h,?_⟩
  intro n N
  let k := N+80*a*n
  have g : N < 2^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold k;omega))
  refine le_trans ?_ (v n k N (by unfold k;omega) g)
  rw [← population_rate,← population_rate]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x m
  obtain ⟨u,b⟩ := crest_pop.mp m
  exact crest_pop.mpr ⟨u,b.trans (caper_le k x)⟩

end CollatzConjecture.Ceiling.ShellPassagePowers
