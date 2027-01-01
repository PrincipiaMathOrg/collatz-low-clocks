import Collatz.Community.Ledger.FeeAgreementBounds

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
# Arithmetic openings under the depth-zero reset rule

Anton, campaign message a0748df7 and Findings n-9dee0c0f3f.
Independent proof from the stated definitions.

* DimityVisit and DimityAlive. The walk at each eligible i stops
  on 1, i consecutive high visits, or time 16*i. The initial and
  last visits both count. At depth zero a witness is precisely
  a smaller positive value. Check first descent through j as well.
* dimityA k j. Sum 1/ceil(m/5) over m = 3 mod 4 below 2^k that
  remain alive at the later resolution j.
* dimity_free, dimity_compare. Re-entry renews a legal free
  segment, so every charged free minimum is alive. The sum
  dominates the nine component charge for the same old callers.
* dimity_tail, dimity_tail_2520. Both 600*rho^k and the campaign
  reserve 2520*(63/64)^k pay for extending the opening cutoff.
* dimity_absolute. An absolute upper approaching zero on a
  subsequence suffices without the schedule.

No unconditional estimate on the old launches is assumed proved.
-/

namespace CollatzConjecture.Ceiling.ArithmeticOpening
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees FeeAgreementBounds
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

/-- The visit at time t is charged, including the final visit. The
stopping tests are evaluated only at strictly earlier dates. An
i-long high run among those visits already stops the walk. -/
def DimityVisit (i m t : ℕ) : Prop :=
  t ≤ 16*i ∧ ∀ u < t, T^[u] m ≠ 1 ∧
    (i ≤ u+1 → ∃ b ≤ u, u+1 ≤ b+i ∧ T^[b] m < 2^i)

/-- Depth zero of Anton's old-launch test. At depth zero the only
disqualifying witnesses at a visit are the smaller values themselves. -/
def DimityAlive (j m : ℕ) : Prop :=
  (∀ t ≤ j, m ≤ T^[t] m) ∧
  ∀ i ≤ j, m < 2^i → ∀ t, DimityVisit i m t → m ≤ T^[t] m

noncomputable def dimitySet (k j : ℕ) :=
  (range (2^k)).filter (fun m => m%4 = 3 ∧ DimityAlive j m)

noncomputable def dimityFee (m : ℕ) := 1/((((m+4)/5:ℕ)):ℝ)
noncomputable def dimityA (k j : ℕ) := ∑ m ∈ dimitySet k j, dimityFee m

lemma dimity_short (e : DimityVisit i m t) (h : s ≤ t) : DimityVisit i m s :=
  ⟨h.trans e.1,fun u v => e.2 u (v.trans_le h)⟩

lemma dimity_free (l : i ≤ j) (v : m < 2^i) (p : DimityVisit i m t) :
    CardamomFree j m (T^[t] m) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have f := Nat.pow_le_pow_right (n:=2) (by decide) l
    by_cases h : t ≤ i
    · exact cardamom_segment (v.trans_le f) (h.trans l)
    · obtain ⟨b,z,w,r⟩ := (p.2 (t-1) (by omega)).2 (by omega)
      have a := ih b (by omega) (dimity_short p (by omega))
      have c : T^[t] m = T^[t-b] (T^[b] m) := by
        rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
      rw [c]
      exact (cardamom_equiv j).trans a
        (cardamom_segment (r.trans_le f) (i:=t-b) (by omega))

lemma dimity_later (s : k ≤ j) (v : DimityAlive j m) : DimityAlive k m :=
  ⟨fun _ h => v.1 _ (h.trans s),fun _ h => v.2 _ (h.trans s)⟩

end CollatzConjecture.Ceiling.ArithmeticOpening

namespace CollatzConjecture.Ceiling.ArithmeticOpening
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees FeeAgreementBounds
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

lemma dimity_mem : m ∈ dimitySet k j ↔ m < 2^k ∧ m%4 = 3 ∧ DimityAlive j m := by
  rw [dimitySet,mem_filter,mem_range]

lemma dimity_class (s : k ≤ j) :
    cardamomClasses k j ⊆ dimitySet k j := by
  intro m v
  obtain ⟨p,h,b⟩ := (cardamom_spec s).mp v
  have a := (cardamom_first s p h b).2
  have f := Nat.pow_le_pow_right (n:=2) (by decide) s
  have w : m < 2^k := by omega
  refine dimity_mem.mpr ⟨w,by omega,?_,?_⟩
  · intro t d
    have q := cardamom_le (cardamom_segment (w.trans_le f) d)
    rw [h] at q
    exact q
  · intro i l c t e
    have q := cardamom_le (dimity_free l c e)
    rwa [h] at q

lemma dimity_nonneg (m : ℕ) : 0 ≤ dimityFee m := by unfold dimityFee;positivity

lemma dimity_charge (h : m%4 = 3) : cardamomFee m ≤ dimityFee m := by
  have p : 0 < (m+4)/5 := by omega
  rw [cardamomFee,dimityFee,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show 4*((m+4)/5) ≤ m+1 by omega)

/-- The graph-free arithmetic sum counts at least the rank-free
fees, with exactly the same old opening in both sums. -/
theorem dimity_compare (s : k ≤ j) : cardamomC k j ≤ dimityA k j := by
  rw [cardamom_sum s,dimityA]
  exact (sum_le_sum fun m v => dimity_charge (dimity_mem.mp (dimity_class s v)).2.1).trans
    (sum_le_sum_of_subset_of_nonneg (dimity_class s) (fun m _ _ => dimity_nonneg m))

lemma dimity_A_pos (k j : ℕ) : 0 ≤ dimityA k j :=
  sum_nonneg fun m _ => dimity_nonneg m

lemma dimity_decrease (s : k ≤ j) : dimityA L j ≤ dimityA L k := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun m _ _ => dimity_nonneg m)
  intro m u
  obtain ⟨e,g,h⟩ := dimity_mem.mp u
  exact dimity_mem.mpr ⟨e,g,dimity_later s h⟩

end CollatzConjecture.Ceiling.ArithmeticOpening

namespace CollatzConjecture.Ceiling.ArithmeticOpening
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees FeeAgreementBounds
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

noncomputable def dimityNew (k j : ℕ) :=
  (dimitySet k j).filter (fun m => 2^k ≤ 2*m)

lemma dimity_weight (s : k ≤ j) (h : a ∈ dimityNew k j) :
    (Real.sqrt 2)^k ≤ 2*(Real.sqrt 3)^shortcutOddCount k a := by
  obtain ⟨p,l⟩ := mem_filter.mp h
  have g : a ≤ T^[k] a := (dimity_mem.mp p).2.2.1 k s
  have t := (shortcut_affine_bounds a k).2
  rw [odds_count] at t
  have b : 2^k ≤ 4*3^shortcutOddCount k a := by
    have z : 0 < (2:ℕ)^k := by positivity
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
    rw [mul_comm 4,mul_assoc]
    exact (Nat.mul_le_mul_left _ g).trans (t.trans (Nat.mul_le_mul_left _ (by omega)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [pow_right_comm,mul_pow,pow_right_comm (Real.sqrt 3),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  exact_mod_cast b

lemma dimity_count (s : k ≤ j) :
    ((dimityNew k j).card : ℝ) ≤ 2*(2*cassiaRatio)^k := by
  have e : 2*cassiaRatio = (1+Real.sqrt 3)/Real.sqrt 2 := by
    unfold cassiaRatio
    field_simp
  rw [e,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _a ∈ dimityNew k j, (Real.sqrt 2)^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ dimityNew k j, 2*(Real.sqrt 3)^shortcutOddCount k a :=
      sum_le_sum fun _ p => dimity_weight s p
    _ ≤ ∑ a ∈ range (2^k*1), 2*(Real.sqrt 3)^shortcutOddCount k a := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro a p
      rw [mul_one]
      exact mem_range.mpr (dimity_mem.mp (mem_filter.mp p).1).1
    _ = _ := by rw [← mul_sum,sum_shortcutOddCount_pow_dyadic,one_smul]



lemma dimity_price (h : a ∈ dimityNew k j) : dimityFee a ≤ 10/2^k := by
  obtain ⟨p,l⟩ := mem_filter.mp h
  have g := (dimity_mem.mp p).2.1
  have z : 0 < (a+4)/5 := by omega
  rw [dimityFee,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show 2^k ≤ 10*((a+4)/5) by omega)

theorem dimity_arrivals (s : k ≤ j) :
    ∑ a ∈ dimityNew k j, dimityFee a ≤ 20*cassiaRatio^k := by
  calc
    _ ≤ ∑ _a ∈ dimityNew k j, (10:ℝ)/2^k := sum_le_sum fun _ m => dimity_price m
    _ = ((dimityNew k j).card : ℝ) * (10/2^k) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 2*(2*cassiaRatio)^k*(10/2^k) :=
      mul_le_mul_of_nonneg_right (dimity_count s) (by positivity)
    _ = _ := by
      rw [mul_pow]
      field_simp
      ring

end CollatzConjecture.Ceiling.ArithmeticOpening

namespace CollatzConjecture.Ceiling.ArithmeticOpening
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees FeeAgreementBounds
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

lemma dimity_split (k j : ℕ) :
    dimityA (k+1) j = dimityA k j + ∑ a ∈ dimityNew (k+1) j, dimityFee a := by
  have v : dimitySet k j ⊆ dimitySet (k+1) j := by
    intro m p
    rw [dimity_mem] at p ⊢
    rw [pow_succ]
    exact ⟨by omega,p.2⟩
  have b : dimityNew (k+1) j = dimitySet (k+1) j \ dimitySet k j := by
    ext x
    simp only [dimityNew,mem_filter,Finset.mem_sdiff,dimity_mem,pow_succ]
    constructor
    · rintro ⟨⟨b,h,e⟩,s⟩
      exact ⟨⟨b,h,e⟩,fun l => by have := l.1;omega⟩
    · rintro ⟨⟨b,h,e⟩,s⟩
      exact ⟨⟨b,h,e⟩,Classical.byContradiction fun r => s ⟨by omega,h,e⟩⟩
  rw [b,add_comm (dimityA _ _)]
  exact (sum_sdiff (f:=dimityFee) v).symm

lemma dimity_step (s : k+1 ≤ j) :
    dimityA (k+1) j - dimityA k j ≤ 20*cassiaRatio^(k+1) := by
  rw [dimity_split,add_sub_cancel_left]
  exact dimity_arrivals s

theorem dimity_tail (s : L ≤ k) (t : k ≤ j) :
    dimityA k j + 600*cassiaRatio^k ≤ dimityA L j + 600*cassiaRatio^L := by
  induction k, s using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply le_trans _ (ih (by omega))
    have z := dimity_step t
    have u := pow_nonneg cassia_pos.le k
    have v := mul_le_mul_of_nonneg_left cassia_le u
    rw [pow_succ] at z ⊢
    linarith only [v,z,u]

theorem dimity_tail_2520 (s : L ≤ k) (t : k ≤ j) :
    dimityA k j + 2520*(63/64:ℝ)^k ≤ dimityA L j + 2520*(63/64:ℝ)^L := by
  induction k, s using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply le_trans _ (ih (by omega))
    have q := pow_le_pow_left₀ cassia_pos.le
      (cassia_le.trans (by norm_num : (96593/100000:ℝ) ≤ 63/64)) (k+1)
    rw [pow_succ (63/64:ℝ)] at q ⊢
    linarith only [q,dimity_step t,pow_nonneg (by norm_num : (0:ℝ) ≤ 63/64) k]

end CollatzConjecture.Ceiling.ArithmeticOpening

namespace CollatzConjecture.Ceiling.ArithmeticOpening
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw PermanentComponentFees FeeAgreementBounds
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-- A direct absolute upper can bypass the harmonic schedule. -/
theorem dimity_absolute
    (h : ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k ≥ K, dimityA k k ≤ ε) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply open_steps_of_collatz
  apply chicory_test.mp
  suffices z : caperLimit = 0 by rw [← z]; exact caper_diagonal
  by_contra v
  have p := lt_of_le_of_ne caper_positive (Ne.symm v)
  obtain ⟨K,b⟩ := eventually_atTop.1 (caper_diagonal.eventually (lt_mem_nhds (half_lt_self p)))
  obtain ⟨k,s,e⟩ := h (caperLimit/2) (by linarith) K
  exact (b k s).not_ge ((dimity_compare le_rfl).trans e)

end CollatzConjecture.Ceiling.ArithmeticOpening
