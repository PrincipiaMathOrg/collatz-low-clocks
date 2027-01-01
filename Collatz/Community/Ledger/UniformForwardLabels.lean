import Collatz.Community.Ledger.LogarithmicRootCuts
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
# Off-diagonal tightness at the square-root scale

Use free classes in the forward sample of Anton Shakov n-a9bd8a5d1a.
For x in [2^k,2^(k+1)), put y = 3*x+2 and Q = 2^k / sqrt(k).

* laburnum_tight. For each epsilon > 0 there is one H so that
  on every sufficiently large octave, apart from < epsilon Q
  rows, either x,y are together at s0 = 150*(k+3) or their
  two minima are already permanent and below H.
* laburnum_uniform. With that one H, every ordered off-diagonal
  count at any cutoff >= H and any common free resolution >= s0
  differs from the permanent untruncated count by < epsilon Q.
  Even the row selection and resolutions may depend on the input.
* laburnum_sharp. A positive lower limit of the permanent forward
  count divided by Q is equivalent to such a lower bound with one
  fixed cutoff, uniformly for the finite clocks.

Use rowan_transfer with all high minima marked. A low opening
minimum a is permanent once all vertices below H have stabilized,
since a is fixed at the opening. No stabilization rate is used.

The sharp lower bound under failure in n-012906d32a is a separate
paper result with inputs. There is no assumption of it here.
-/

namespace CollatzConjecture.Ceiling.UniformForwardLabels
open Finset Filter Topology LogarithmicRootCuts FreeLabelSavings SublinearMergerPowers FreeDeletionReserve BroadClockOrientation WholeOctaveBlocks FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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


/-- Once a finite list agrees with its permanent minima, every vertex,
however large, whose opening minimum lies in the list already has
the correct minimum. -/
lemma laburnum_freeze (h : ∀ a ∈ range H, cardamomRoot s a = ridgeRoot a)
    (e : cardamomRoot s x < H) : cardamomRoot s x = ridgeRoot x := by
  calc
    _ = cardamomRoot s (cardamomRoot s x) := (cardamom_fixed s x).symm
    _ = ridgeRoot (cardamomRoot s x) := h _ (mem_range.mpr e)
    _ = ridgeRoot x := endive_final (cardamom_fixed s x)

lemma laburnum_fixed (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ t ≥ 150*(k+3), ∀ z,
      cardamomRoot t z < cragH j → cardamomRoot t z = ridgeRoot z := by
  have v : ∀ᶠ s in atTop, ∀ a ∈ range (cragH j), cardamomRoot s a = ridgeRoot a :=
    (eventually_all_finset _).mpr fun a _ => caper_stable a
  obtain ⟨L,h⟩ := eventually_atTop.mp v
  filter_upwards [eventually_ge_atTop L] with k b t e _ p
  exact laburnum_freeze (h t (by omega)) p

/-- All opening nonloops, including eventual mergers. -/
noncomputable def laburnumPairs (k s : ℕ) :=
  (inputRow k).filter (fun x => cardamomRoot s x ≠ cardamomRoot s (3*x+2))

lemma laburnum_low {T : ℕ}
    (i : x ∈ laburnumPairs k s) (w : x ∉ rowanHigh k s j) (l : s ≤ T) :
    cardamomRoot T x < cragH j ∧ cardamomRoot T (3*x+2) < cragH j := by
  simp only [laburnumPairs,mem_filter] at i
  simp only [rowanHigh,rowanSelect,mem_filter] at w
  have g : ¬ (cragH j ≤ cardamomRoot s x ∨ cragH j ≤ cardamomRoot s (3*x+2)) :=
    fun d => w ⟨i.1,i.2,d⟩
  exact ⟨(linden_mono l _).trans_lt (lt_of_not_ge (fun e => g (Or.inl e))),
    (linden_mono l _).trans_lt (lt_of_not_ge (fun e => g (Or.inr e)))⟩

end CollatzConjecture.Ceiling.UniformForwardLabels

namespace CollatzConjecture.Ceiling.UniformForwardLabels
open Finset Filter Topology LogarithmicRootCuts FreeLabelSavings SublinearMergerPowers FreeDeletionReserve BroadClockOrientation WholeOctaveBlocks FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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


noncomputable def laburnumMass (k : ℕ) (S : Finset ℕ) :=
  Real.sqrt k * S.card / 2^k

lemma laburnum_mono (k : ℕ) (i : A ⊆ S) : laburnumMass k A ≤ laburnumMass k S :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card i)) (by positivity)) (by positivity)

lemma laburnum_add (k : ℕ) (h : S ⊆ A ∪ G) :
    laburnumMass k S ≤ laburnumMass k A + laburnumMass k G := by
  have t := (card_le_card h).trans (card_union_le ..)
  unfold laburnumMass
  rw [← add_div,← mul_add,← Nat.cast_add]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t) (by positivity)) (by positivity)

lemma laburnum_cost :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ j : ℕ, ∀ᶠ k : ℕ in atTop,
      laburnumMass k (rowanHigh k (150*(k+3)) j) ≤ B/2^j+C/(k:ℝ)^2 := by
  obtain ⟨L,B,C,b,c,t⟩ := rowan_transfer
  obtain ⟨D,d,q⟩ := sesame_tail
  refine ⟨B*D,C,by positivity,c,?_⟩
  intro j
  filter_upwards [eventually_ge_atTop (L+j)] with k h
  have w := (t k (150*(k+3)) (by omega) le_rfl (fun a => cragH j ≤ a)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (q j (150*(k+3)) (2^(k+1)) (by omega)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))) b.le) le_rfl)
  rw [mul_div_assoc]
  exact w

end CollatzConjecture.Ceiling.UniformForwardLabels

namespace CollatzConjecture.Ceiling.UniformForwardLabels
open Finset Filter Topology LogarithmicRootCuts FreeLabelSavings SublinearMergerPowers FreeDeletionReserve BroadClockOrientation WholeOctaveBlocks FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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


/-- One exceptional set of small relative mass covers all label tests
and all future resolutions. The cutoff on the labels is fixed first. -/
theorem laburnum_tight (e : 0 < ε) :
    ∃ H : ℕ, ∀ᶠ k : ℕ in atTop, ∃ E : Finset ℕ, laburnumMass k E < ε ∧
      ∀ x ∈ inputRow k, x ∉ E →
        cardamomRoot (150*(k+3)) x = cardamomRoot (150*(k+3)) (3*x+2) ∨
        (ridgeRoot x < H ∧ ridgeRoot (3*x+2) < H ∧
        ∀ s ≥ 150*(k+3), cardamomRoot s x = ridgeRoot x ∧
          cardamomRoot s (3*x+2) = ridgeRoot (3*x+2)) := by
  obtain ⟨B,C,_,_,t⟩ := laburnum_cost
  have g : 0 < ε/2 := by positivity
  obtain ⟨j,l⟩ := pow_unbounded_of_one_lt (B/(ε/2)) (by norm_num : (1:ℝ) < 2)
  have f : B/2^j < ε/2 := (div_lt_iff₀ (by positivity)).mpr
    (by rw [mul_comm];exact (div_lt_iff₀ g).mp l)
  have w : Tendsto (fun k : ℕ => C*(1/(k:ℝ)^2)) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C).tendsto_cofinite_zero
  refine ⟨cragH j,?_⟩
  filter_upwards [t j,laburnum_fixed j,w.eventually (gt_mem_nhds g)] with k b h y
  rw [mul_one_div] at y
  refine ⟨_,b.trans_lt (by linarith only [f,y]),?_⟩
  intro x i u
  by_cases z : cardamomRoot (150*(k+3)) x = cardamomRoot (150*(k+3)) (3*x+2)
  · exact Or.inl z
  have p := laburnum_low (mem_filter.mpr ⟨i,z⟩) u le_rfl
  have d : ∀ s ≥ 150*(k+3), cardamomRoot s x = ridgeRoot x ∧
      cardamomRoot s (3*x+2) = ridgeRoot (3*x+2) :=
    fun s a => ⟨h s a _ ((linden_mono a _).trans_lt p.1),h s a _ ((linden_mono a _).trans_lt p.2)⟩
  have r := d _ le_rfl
  exact Or.inr ⟨r.1.symm.trans_lt p.1,r.2.symm.trans_lt p.2,d⟩

end CollatzConjecture.Ceiling.UniformForwardLabels

namespace CollatzConjecture.Ceiling.UniformForwardLabels
open Finset Filter Topology LogarithmicRootCuts FreeLabelSavings SublinearMergerPowers FreeDeletionReserve BroadClockOrientation WholeOctaveBlocks FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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


/-- The mask can select rows and ordered label pairs simultaneously.
Discard the diagonal. The common resolution can depend on the row. -/
noncomputable def laburnumRead (k H : ℕ) (u : ℕ → ℕ) (P : ℕ → ℕ → ℕ → Prop) :=
  (inputRow k).filter (fun x =>
    let a := cardamomRoot (u x) x
    let b := cardamomRoot (u x) (3*x+2)
    a ≠ b ∧ a < H ∧ b < H ∧ P x a b)

noncomputable def laburnumTrue (k : ℕ) (P : ℕ → ℕ → ℕ → Prop) :=
  (inputRow k).filter (fun x =>
    let a := ridgeRoot x
    let b := ridgeRoot (3*x+2)
    a ≠ b ∧ P x a b)

lemma laburnum_gap (k : ℕ) {E : Finset ℕ}
    (h : ∀ x, x ∉ E → (x ∈ S ↔ x ∈ A)) :
    |laburnumMass k S - laburnumMass k A| ≤ laburnumMass k E := by
  have t : S ⊆ A ∪ E := by
    intro x i
    by_cases q : x ∈ E
    · exact mem_union_right _ q
    exact mem_union_left _ ((h x q).mp i)
  have w : A ⊆ S ∪ E := by
    intro x i
    by_cases q : x ∈ E
    · exact mem_union_right _ q
    exact mem_union_left _ ((h x q).mpr i)
  rw [abs_le]
  constructor <;> linarith only [laburnum_add k t,laburnum_add k w]

theorem laburnum_uniform (e : 0 < ε) :
    ∃ H : ℕ, ∀ᶠ k : ℕ in atTop, ∀ L ≥ H,
      ∀ u : ℕ → ℕ, (∀ x ∈ inputRow k, 150*(k+3) ≤ u x) →
      ∀ P : ℕ → ℕ → ℕ → Prop,
      |laburnumMass k (laburnumRead k L u P) - laburnumMass k (laburnumTrue k P)| < ε := by
  obtain ⟨H,d⟩ := laburnum_tight e
  refine ⟨H,?_⟩
  filter_upwards [d] with k t L h u l P
  obtain ⟨E,v,w⟩ := t
  refine lt_of_le_of_lt (laburnum_gap k ?_) v
  intro x i
  simp only [laburnumRead,laburnumTrue,mem_filter]
  apply and_congr_right
  intro p
  rcases w x p i with m|⟨a,b,c⟩
  · have z := endive_older (l x p) m
    have q := endive_final m
    simp [z,q]
  obtain ⟨r,s⟩ := c (u x) (l x p)
  simp only [r,s,a.trans_le h,b.trans_le h,true_and]

end CollatzConjecture.Ceiling.UniformForwardLabels

namespace CollatzConjecture.Ceiling.UniformForwardLabels
open Finset Filter Topology LogarithmicRootCuts FreeLabelSavings SublinearMergerPowers FreeDeletionReserve BroadClockOrientation WholeOctaveBlocks FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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


/-- Only use ordered pairs from the central class to another low
class, testing both at a common resolution which can vary by row. -/
noncomputable def laburnumForward (k H : ℕ) (u : ℕ → ℕ) :=
  laburnumRead k H u (fun _ a _ => a = 1)

lemma laburnum_true (k : ℕ) :
    laburnumTrue k (fun _ a _ => a = 1) = broadViolations k := by
  ext x
  have b : broadViolations k = (inputRow k).filter (fun x => ReachesOne x ∧ ¬ ReachesOne (3*x+2)) := rfl
  have t (x : ℕ) : ReachesOne x = reachesTarget 1 x := rfl
  simp only [laburnumTrue,b,mem_filter,t,← chicory_central]
  constructor
  · rintro ⟨i,p,q⟩
    exact ⟨i,q,fun h => p (q.trans h.symm)⟩
  rintro ⟨i,q,p⟩
  exact ⟨i,fun h => p (h.symm.trans q),q⟩

/-- A fixed cutoff covers all but epsilon in the relative units,
uniformly at all sufficiently late octaves. -/
theorem laburnum_forward (e : 0 < ε) :
    ∃ H : ℕ, ∀ᶠ k : ℕ in atTop, ∀ L ≥ H,
      ∀ u : ℕ → ℕ, (∀ x ∈ inputRow k, 150*(k+3) ≤ u x) →
      |laburnumMass k (laburnumForward k L u) - laburnumMass k (broadViolations k)| < ε := by
  obtain ⟨H,d⟩ := laburnum_uniform e
  refine ⟨H,d.mono fun k h L a u b => ?_⟩
  rw [← laburnum_true]
  exact h L a u b _

end CollatzConjecture.Ceiling.UniformForwardLabels

namespace CollatzConjecture.Ceiling.UniformForwardLabels
open Finset Filter Topology LogarithmicRootCuts FreeLabelSavings SublinearMergerPowers FreeDeletionReserve BroadClockOrientation WholeOctaveBlocks FeeAgreementBounds CommonOrbitTwentieth CallerMinimumCharge PermanentComponentFees BulkComponentLaw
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


lemma laburnum_exact (H : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ u : ℕ → ℕ, (∀ x ∈ inputRow k, 150*(k+3) ≤ u x) →
      ∀ P : ℕ → ℕ → ℕ → Prop, laburnumRead k H u P ⊆ laburnumTrue k P := by
  have v : ∀ᶠ s in atTop, ∀ a ∈ range H, cardamomRoot s a = ridgeRoot a :=
    (eventually_all_finset _).mpr fun a _ => caper_stable a
  obtain ⟨L,h⟩ := eventually_atTop.mp v
  filter_upwards [eventually_ge_atTop L] with k b u l P x i
  simp only [laburnumRead,laburnumTrue,mem_filter] at i ⊢
  obtain ⟨p,q,d,c,w⟩ := i
  have y := h (u x) (le_trans (show L ≤ 150*(k+3) by omega) (l x p))
  rw [← laburnum_freeze y d,← laburnum_freeze y c]
  exact ⟨p,q,w⟩

lemma laburnum_subset (H : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ u : ℕ → ℕ, (∀ x ∈ inputRow k, 150*(k+3) ≤ u x) →
      laburnumForward k H u ⊆ broadViolations k := by
  filter_upwards [laburnum_exact H] with k h u l
  rw [← laburnum_true]
  exact h u l _

/-- This lower input on the true permanent forward label is kept
explicit. It is the conclusion needed from Anton Shakov's paper
n-012906d32a for the pair x,3x+2. -/
def LaburnumLower :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, δ ≤ laburnumMass k (broadViolations k)

theorem laburnum_sharp :
    LaburnumLower ↔ ∃ (H : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ k in atTop,
      ∀ u : ℕ → ℕ, (∀ x ∈ inputRow k, 150*(k+3) ≤ u x) →
      δ ≤ laburnumMass k (laburnumForward k H u) := by
  constructor
  · rintro ⟨δ,p,t⟩
    have e : 0 < δ/2 := by positivity
    obtain ⟨H,z⟩ := laburnum_forward e
    refine ⟨H,δ/2,e,?_⟩
    filter_upwards [t,z] with k i h u l
    linarith only [i,(abs_lt.mp (h H le_rfl u l)).1]
  rintro ⟨H,δ,p,t⟩
  refine ⟨δ,p,?_⟩
  filter_upwards [t,laburnum_subset H] with k h b
  let u := fun _ : ℕ => 150*(k+3)
  exact (h u (fun _ _ => le_rfl)).trans (laburnum_mono k (b u (fun _ _ => le_rfl)))

end CollatzConjecture.Ceiling.UniformForwardLabels
