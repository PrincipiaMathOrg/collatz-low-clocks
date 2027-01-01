import Collatz.Community.Ledger.HartClearance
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
# Pivot prices and the minimum actually removed

For n-a6836bf7db and Anton's n-9dee0c0f3f. This uses all callers
of the nine pair, including all new arrivals in the closing forest.

* velour_match, velour_bill. Match every eligible free minimum x
  to the unique pivot that first connects it to a smaller vertex.
  This happens by its own caller n=(x+1)/4 in the chosen order.
  Charging this pivot 1/n recovers the exact component price.
* velour_old_le, velour_M_le. The old surviving and opening pivot
  prices are bounded by the corresponding component prices.
* velour_natural, velour_opening. Equality holds for every
  monotone rank with the natural tie break.
* velour_correct. If m can precede n only when m <= B*n with
  B <= 2^H, the closing component cost is at most B times the
  surviving price plus the geometric reserve at k-H.
* velour_test. A retention fraction theta with B*theta < 1 on
  arbitrarily late blocks with arbitrarily small errors suffices.
  Different blocks may use different ranks.

The two finite controls of the note are separate computations.
No contraction is proved on the Collatz components.
-/

namespace CollatzConjecture.Ceiling.PivotPriceCorrection
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge PermanentComponentFees FeeAgreementBounds HartClearance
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
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

lemma velour_root (v : HartOld p₀ W₀ j m x y) :
    hartRoot p₀ W₀ j m x = hartRoot p₀ W₀ j m y := by
  have t := hart_equiv p₀ W₀ j m
  exact le_antisymm (hart_min (t.trans v (hart_root _ _ _ _ _)))
    (hart_min (t.trans (t.symm v) (hart_root _ _ _ _ _)))

lemma velour_free (v : CardamomFree j x y) :
    hartRoot p₀ W₀ j m x = hartRoot p₀ W₀ j m y :=
  velour_root (hart_old_free v)

lemma velour_self (p₀ : HartScheme) (W₀ : ℕ → ℕ) (j m x : ℕ) :
    hartRoot p₀ W₀ j m x ≤ x :=
  hart_min ((hart_equiv _ _ _ _).refl _)

/-- The label just after processing m. -/
noncomputable def velourAfter (p₀ : HartScheme) (W₀ : ℕ → ℕ) (j m x : ℕ) :=
  if hartRoot p₀ W₀ j m x = hartKilled p₀ W₀ j m then
    min (hartRoot p₀ W₀ j m (hartLeft p₀ m)) (hartRoot p₀ W₀ j m (hartRight p₀ m))
  else hartRoot p₀ W₀ j m x

lemma velour_below (p₀ : HartScheme) (W₀ : ℕ → ℕ) (j m x : ℕ) :
    velourAfter p₀ W₀ j m x ≤ hartRoot p₀ W₀ j m x := by
  unfold velourAfter hartKilled
  split <;> omega

lemma velour_le (p₀ : HartScheme) (W₀ : ℕ → ℕ) (j m x : ℕ) :
    velourAfter p₀ W₀ j m x ≤ x :=
  (velour_below _ _ _ _ _).trans (velour_self _ _ _ _ _)

lemma velour_after_eq (v : HartOld p₀ W₀ j m x y) :
    velourAfter p₀ W₀ j m x = velourAfter p₀ W₀ j m y := by
  unfold velourAfter
  rw [velour_root v]

lemma velour_edge (p₀ : HartScheme) (W₀ : ℕ → ℕ) (j m : ℕ) :
    velourAfter p₀ W₀ j m (hartLeft p₀ m) = velourAfter p₀ W₀ j m (hartRight p₀ m) := by
  unfold velourAfter hartKilled
  split <;> split <;> omega

lemma velour_pivot (v : velourAfter p₀ W₀ j m a < hartRoot p₀ W₀ j m a) :
    HartPivot p₀ W₀ j m ∧ hartKilled p₀ W₀ j m = hartRoot p₀ W₀ j m a := by
  unfold velourAfter at v
  split at v
  · rename_i h
    refine ⟨fun z => ?_,h.symm⟩
    rw [h,hartKilled,velour_root z] at v
    omega
  · exact (lt_irrefl _ v).elim

end CollatzConjecture.Ceiling.PivotPriceCorrection

namespace CollatzConjecture.Ceiling.PivotPriceCorrection
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge PermanentComponentFees FeeAgreementBounds HartClearance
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
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

lemma velour_key (e : hartKey W₀ n = hartKey W₀ m) : n = m :=
  congrArg (fun z : Lex (ℕ × ℕ) => (ofLex z).2) e

lemma velour_const {l : ℕ → ℕ}
    (b : ∀ x y, CardamomFree j x y → l x = l y)
    (d : ∀ n ∈ hartCalls p₀ j, hartKey W₀ n < hartKey W₀ m →
      l (hartLeft p₀ n) = l (hartRight p₀ n))
    (v : HartOld p₀ W₀ j m x y) : l x = l y := by
  induction v with
  | rel x y w =>
    rcases w with w|⟨n,u,f,rfl,rfl⟩
    · exact b _ _ w
    · exact d _ u f
  | refl => rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

lemma velour_prior (q : cardamomRoot j a = a)
    (z : ∀ n ∈ hartCalls p₀ j, hartKey W₀ n < hartKey W₀ m →
      a ≤ velourAfter p₀ W₀ j n a) : hartRoot p₀ W₀ j m a = a := by
  let S := (hartCalls p₀ j).filter (fun n => hartKey W₀ n < hartKey W₀ m)
  have w := hart_root p₀ W₀ j m a
  apply le_antisymm (velour_self _ _ _ _ _)
  by_cases b : S.Nonempty
  · obtain ⟨n,e,r⟩ := S.exists_max_image (hartKey W₀) b
    have d := z n (mem_filter.mp e).1 (mem_filter.mp e).2
    have g : velourAfter p₀ W₀ j n a = velourAfter p₀ W₀ j n (hartRoot p₀ W₀ j m a) := by
      refine velour_const (fun _ _ h => velour_after_eq (hart_old_free h)) ?_ w
      intro i u l
      rcases (r i (mem_filter.mpr ⟨u,l⟩)).lt_or_eq with t|t
      · exact velour_after_eq (hart_earlier u t)
      · rw [velour_key t]
        exact velour_edge _ _ _ _
    exact (d.trans_eq g).trans (velour_le _ _ _ _ _)
  · have g := velour_const (l:=cardamomRoot j) (fun _ _ h => cardamom_eq h)
      (fun i u l => (b ⟨i,mem_filter.mpr ⟨u,l⟩⟩).elim) w
    exact (q.symm.trans g).le.trans (cardamom_self _ _)

lemma velour_first (q : cardamomRoot j a = a) (e : n ∈ hartCalls p₀ j)
    (v : velourAfter p₀ W₀ j n a < a) :
    ∃ m ∈ hartPivots p₀ W₀ j, hartKey W₀ m ≤ hartKey W₀ n ∧ hartKilled p₀ W₀ j m = a := by
  let S := (hartCalls p₀ j).filter (fun i => velourAfter p₀ W₀ j i a < a)
  have u : n ∈ S := mem_filter.mpr ⟨e,v⟩
  obtain ⟨m,b,g⟩ := S.exists_min_image (hartKey W₀) ⟨n,u⟩
  have t := velour_prior (p₀:=p₀) (W₀:=W₀) (m:=m) q
    (fun i c r => le_of_not_gt fun h => r.not_ge (g i (mem_filter.mpr ⟨c,h⟩)))
  obtain ⟨f,l⟩ := velour_pivot ((mem_filter.mp b).2.trans_eq t.symm)
  exact ⟨m,mem_filter.mpr ⟨(mem_filter.mp b).1,f⟩,g n u,l.trans t⟩

end CollatzConjecture.Ceiling.PivotPriceCorrection

namespace CollatzConjecture.Ceiling.PivotPriceCorrection
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge PermanentComponentFees FeeAgreementBounds HartClearance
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
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

lemma velour_positive (v : HartOld hartNine W₀ j m x y) : 0 < x ↔ 0 < y := by
  induction v with
  | rel x y w =>
    rcases w with w|⟨n,u,_,rfl,rfl⟩
    · exact cardamom_pos w
    · have h := (hart_calls_nine.mp u).1
      rw [hart_left,hart_right]
      omega
  | refl => exact Iff.rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

lemma velour_large (v : m ∈ hartPivots hartNine W₀ j) :
    1 < hartKilled hartNine W₀ j m := by
  obtain ⟨e,g⟩ := mem_filter.mp v
  have p := (hart_calls_nine.mp e).1
  have b := hart_root hartNine W₀ j m (hartLeft hartNine m)
  have c := hart_root hartNine W₀ j m (hartRight hartNine m)
  have l := (velour_positive b).mp (by rwa [hart_left])
  have r := (velour_positive c).mp (by rw [hart_right];omega)
  by_contra h
  unfold hartKilled at h
  have w : hartRoot hartNine W₀ j m (hartLeft hartNine m) =
      hartRoot hartNine W₀ j m (hartRight hartNine m) := by omega
  rw [w] at b
  exact g ((hart_equiv _ _ _ _).trans b ((hart_equiv _ _ _ _).symm c))

lemma velour_small (v : m ∈ hartPivots hartNine W₀ j) :
    hartKilled hartNine W₀ j m + 1 ≤ 4*m := by
  obtain ⟨p,h⟩ := hart_calls_nine.mp (mem_filter.mp v).1
  have l := velour_self hartNine W₀ j m m
  have r : hartRoot hartNine W₀ j m (9*m-1) ≤ 4*m-1 := by
    have e := cardamom_nine le_rfl p h
    have d := hart_min (p₀:=hartNine) (W₀:=W₀) (n:=m) (hart_old_free (cardamom_true j (9*m-1)))
    exact d.trans (e.symm.le.trans (cardamom_self _ _))
  rw [hartKilled,hart_left,hart_right]
  omega

lemma velour_class (s : k ≤ j) (v : m ∈ hartSurvivors hartNine W₀ k j) :
    hartKilled hartNine W₀ j m ∈ cardamomClasses k j := by
  obtain ⟨e,f⟩ := mem_filter.mp v
  have l := velour_small e
  have c := (hart_calls_nine.mp f).2
  exact (cardamom_spec s).mpr ⟨velour_large e,hart_free_min _ _ _ _,by omega⟩

end CollatzConjecture.Ceiling.PivotPriceCorrection

namespace CollatzConjecture.Ceiling.PivotPriceCorrection
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge PermanentComponentFees FeeAgreementBounds HartClearance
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
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

/-- The caller of an eligible minimum puts it in a class with a
smaller member at the latest when its own edge is processed. -/
theorem velour_match (s : k ≤ j) (v : a ∈ cardamomClasses k j) (W₀ : ℕ → ℕ) :
    ∃ m ∈ hartPivots hartNine W₀ j, hartKey W₀ m ≤ hartKey W₀ ((a+1)/4) ∧
      hartKilled hartNine W₀ j m = a := by
  obtain ⟨p,q,d⟩ := (cardamom_spec s).mp v
  obtain ⟨b,t⟩ := cardamom_first s p q d
  obtain ⟨l,u,_⟩ := cardamom_call.mp b
  let n := (a+1)/4
  have g : n ∈ hartCalls hartNine j := hart_more s (hart_calls_nine.mpr ⟨l,u⟩)
  have f : cardamomRoot j (9*n-1) = a := by
    rw [← cardamom_nine s l u,show 4*n-1 = a by unfold n;omega]
    exact q
  have e := cardamom_true j (9*n-1)
  rw [f] at e
  have r := velour_edge hartNine W₀ j n
  rw [hart_left,hart_right,velour_after_eq (hart_old_free e)] at r
  apply velour_first q g
  rw [← r]
  exact (velour_le _ _ _ _ _).trans_lt (by unfold n;omega)

noncomputable def velourList (W₀ : ℕ → ℕ) (k j : ℕ) :=
  (hartPivots hartNine W₀ j).filter (fun m => hartKilled hartNine W₀ j m ∈ cardamomClasses k j)

/-- Charge every closing pivot for the free minimum it removes.
Keep it exactly when the minimum's own caller is eligible at k. -/
theorem velour_bill (s : k ≤ j) (W₀ : ℕ → ℕ) :
    cardamomC k j = ∑ m ∈ velourList W₀ k j, cardamomFee (hartKilled hartNine W₀ j m) := by
  rw [cardamom_sum s]
  symm
  apply sum_bij (fun m _ => hartKilled hartNine W₀ j m)
  · exact fun _ u => (mem_filter.mp u).2
  · intro _ u _ l e
    exact hart_injective _ _ _ (mem_filter.mp u).1 (mem_filter.mp l).1 e
  · intro a v
    obtain ⟨m,e,_,t⟩ := velour_match s v W₀
    exact ⟨m,mem_filter.mpr ⟨e,t ▸ v⟩,t⟩
  · exact fun _ _ => rfl

end CollatzConjecture.Ceiling.PivotPriceCorrection

namespace CollatzConjecture.Ceiling.PivotPriceCorrection
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge PermanentComponentFees FeeAgreementBounds HartClearance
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
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

lemma velour_sub (s : k ≤ j) :
    hartSurvivors hartNine W₀ k j ⊆ velourList W₀ k j :=
  fun _ v => mem_filter.mpr ⟨(mem_filter.mp v).1,velour_class s v⟩

theorem velour_old_le (s : k ≤ j) (W₀ : ℕ → ℕ) :
    hartO hartNine W₀ k j ≤ cardamomC k j := by
  rw [velour_bill s W₀,hartO]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (velour_sub s)
    (fun _ _ _ => by unfold cardamomFee;positivity))
  apply sum_le_sum
  intro m u
  have v := (mem_filter.mp u).1
  have p := (hart_calls_nine.mp (mem_filter.mp v).1).1
  rw [cardamomFee,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast velour_small v

lemma velour_charged (v : m ∈ velourList W₀ L j) (s : L ≤ j) :
    ∃ n ∈ hartCalls hartNine L, hartKey W₀ m ≤ hartKey W₀ n ∧
      4*n = hartKilled hartNine W₀ j m + 1 := by
  obtain ⟨u,b⟩ := mem_filter.mp v
  obtain ⟨p,q,d⟩ := (cardamom_spec s).mp b
  obtain ⟨f,t⟩ := cardamom_first s p q d
  obtain ⟨l,w,_⟩ := cardamom_call.mp f
  obtain ⟨h,g,r,e⟩ := velour_match s b W₀
  have z : h = m := hart_injective _ _ _ g u e
  exact ⟨_,hart_calls_nine.mpr ⟨l,w⟩,z ▸ r,t⟩

/-- Only earlier pivots of small callers need a price comparison. -/
theorem velour_prefix (p : 0 ≤ B) (s : L ≤ j)
    (h : ∀ m ∈ hartPivots hartNine W₀ j, ∀ n ∈ hartCalls hartNine L,
      hartKey W₀ m ≤ hartKey W₀ n → m ∈ hartCalls hartNine k ∧ (m:ℝ) ≤ B*n) :
    cardamomC L j ≤ B*hartO hartNine W₀ k j := by
  have x (m : ℕ) (u : m ∈ velourList W₀ L j) :
      m ∈ hartSurvivors hartNine W₀ k j ∧
        cardamomFee (hartKilled hartNine W₀ j m) ≤ B*(1/(m:ℝ)) := by
    obtain ⟨n,e,d,t⟩ := velour_charged u s
    have r := (mem_filter.mp u).1
    have b := (hart_calls_nine.mp (mem_filter.mp r).1).1
    obtain ⟨a,l⟩ := h m r n e d
    refine ⟨mem_filter.mpr ⟨r,a⟩,?_⟩
    rw [cardamomFee,← Nat.cast_one (R:=ℝ),← Nat.cast_add,← t,Nat.cast_mul]
    have npos := (hart_calls_nine.mp e).1
    norm_num
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [l]
  rw [velour_bill s W₀,hartO,mul_sum]
  exact (sum_le_sum fun m u => (x m u).2).trans (sum_le_sum_of_subset_of_nonneg
    (fun m u => (x m u).1) (fun _ _ _ => by positivity))

end CollatzConjecture.Ceiling.PivotPriceCorrection

namespace CollatzConjecture.Ceiling.PivotPriceCorrection
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge PermanentComponentFees FeeAgreementBounds HartClearance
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
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

lemma velour_M_le (W₀ : ℕ → ℕ) (k : ℕ) :
    hartM hartNine W₀ k ≤ cardamomC k k := by
  have v : hartSurvivors hartNine W₀ k k = hartPivots hartNine W₀ k := by
    exact filter_true_of_mem (fun _ m => (mem_filter.mp m).1)
  have f := velour_old_le (k:=k) le_rfl W₀
  rwa [hartO,v] at f

/-- Monotone ranks include a constant rank with the natural tie break. -/
theorem velour_natural (u : Monotone W₀) (s : k ≤ j) :
    hartO hartNine W₀ k j = cardamomC k j := by
  apply le_antisymm (velour_old_le s W₀)
  rw [← one_mul (hartO _ _ _ _)]
  apply velour_prefix zero_le_one s
  intro m a n h t
  have w : m ≤ n := by
    by_contra! e
    have d := u e.le
    apply t.not_gt
    rw [hartKey,hartKey,Prod.Lex.toLex_lt_toLex]
    exact d.lt_or_eq.imp_right (fun g => ⟨g,e⟩)
  obtain ⟨_,q⟩ := hart_calls_nine.mp h
  have p := (hart_calls_nine.mp (mem_filter.mp a).1).1
  exact ⟨hart_calls_nine.mpr ⟨p,by omega⟩,by rw [one_mul];exact_mod_cast w⟩

theorem velour_opening (u : Monotone W₀) (k : ℕ) :
    hartM hartNine W₀ k = cardamomC k k := by
  refine le_antisymm (velour_M_le _ _) ?_
  exact (velour_natural u le_rfl).ge.trans (hart_O_le le_rfl)

def VelourBound (W₀ : ℕ → ℕ) (B : ℝ) :=
  ∀ m n : ℕ, 0 < m → 0 < n → hartKey W₀ m ≤ hartKey W₀ n → (m:ℝ) ≤ B*n

theorem velour_correct (p : 0 ≤ B) (v : VelourBound W₀ B)
    (b : B ≤ (2:ℝ)^H) (l : H ≤ k) (s : k ≤ j) :
    cardamomC k j ≤ B*hartO hartNine W₀ k j + cassiaReserve (k-H) := by
  have u : k-H ≤ k := by omega
  have w : cardamomC (k-H) j ≤ B*hartO hartNine W₀ k j := by
    apply velour_prefix p (u.trans s)
    intro m t n h e
    have a := (hart_calls_nine.mp (mem_filter.mp t).1).1
    obtain ⟨f,g⟩ := hart_calls_nine.mp h
    have q := v m n a f e
    refine ⟨hart_calls_nine.mpr ⟨a,?_⟩,q⟩
    have c := q.trans (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _))
    have d : m ≤ 2^H*n := by exact_mod_cast c
    calc
      _ ≤ 9*(2^H*n) := Nat.mul_le_mul_left _ d
      _ = 2^H*(9*n) := by ring
      _ ≤ 2^H*2^(k-H) := Nat.mul_le_mul_left _ g
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le l]
  linarith only [w,cassia_tail u s,caper_reserve k]

end CollatzConjecture.Ceiling.PivotPriceCorrection

namespace CollatzConjecture.Ceiling.PivotPriceCorrection
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge PermanentComponentFees FeeAgreementBounds HartClearance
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
variable {p₀ : HartScheme} {W₀ : ℕ → ℕ}

/-- The order may change between blocks. It must remain fixed
inside a block. The existence of such blocks remains open. -/
theorem velour_test (p : 0 ≤ B) (b : B ≤ (2:ℝ)^H) (d : 0 ≤ θ) (q : B*θ < 1)
    (blocks : ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k ≥ K, ∃ j ≥ k, ∃ W₀ : ℕ → ℕ,
      VelourBound W₀ B ∧ hartO hartNine W₀ k j ≤ θ*hartM hartNine W₀ k + ε) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply open_steps_of_collatz
  apply chicory_test.mp
  suffices z : caperLimit = 0 by rw [← z]; exact caper_diagonal
  by_contra v
  have a := lt_of_le_of_ne caper_positive (Ne.symm v)
  have f : 0 < 1-B*θ := by linarith
  let ε := (1-B*θ)*caperLimit/(B*θ+B+2)
  have l : 0 < B*θ+B+2 := by positivity
  have e : 0 < ε := div_pos (mul_pos f a) l
  have z : ε*(B*θ+B+2) = (1-B*θ)*caperLimit := div_mul_cancel₀ _ l.ne'
  obtain ⟨K,r⟩ := eventually_atTop.1
    ((caper_uniform e).and (cassia_limit.eventually (gt_mem_nhds e)))
  obtain ⟨k,s,j,u,W₀,h,w⟩ := blocks ε e (K+H)
  have m := (abs_lt.mp ((r k (by omega)).1 k le_rfl)).2
  have t := (abs_lt.mp ((r k (by omega)).1 j u)).1
  have g : cassiaReserve (k-H) < ε := (r (k-H) (by omega)).2
  have x := velour_correct p h b (by omega : H ≤ k) u
  have y := w.trans (add_le_add_left (mul_le_mul_of_nonneg_left (velour_M_le W₀ k) d) ε)
  linarith only [x,mul_le_mul_of_nonneg_left y p,g,t,z,
    mul_le_mul_of_nonneg_left m.le (mul_nonneg p d)]

end CollatzConjecture.Ceiling.PivotPriceCorrection
