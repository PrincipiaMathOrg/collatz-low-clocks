import Collatz.Community.Ledger.MaximalClassFrequencies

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
For each possible seed, allow all sufficiently late observation deadlines
simultaneously. The peak frequency of producing that seed in any one
sample has summable 19/20 powers. This controls even adaptive deadlines
and arbitrary common readout maps. Uses no external image estimate.
-/

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

/-- The first site in the lowest binary octave visited by the deadline L. -/
def SilketteSeed (L x y : ℕ) :=
  ∃ i ≤ L, shortcutStep^[i] x = y ∧
    (∀ j ≤ L, Nat.log 2 y ≤ Nat.log 2 (shortcutStep^[j] x)) ∧
    ∀ j < i, Nat.log 2 y < Nat.log 2 (shortcutStep^[j] x)

theorem silkette_seed (L x : ℕ) : ∃! y, SilketteSeed L x y := by
  let f (i : ℕ) := Nat.log 2 (shortcutStep^[i] x)
  obtain ⟨j,b,v⟩ := exists_min_image (range (L+1)) f ⟨0,mem_range.mpr (by omega)⟩
  have u : ∃ i, f i = f j := ⟨j,rfl⟩
  have l := Nat.find_min' u (show f j = f j from rfl)
  have e : Nat.find u ≤ L := l.trans (Nat.le_of_lt_succ (mem_range.mp b))
  have g : f (Nat.find u) = f j := Nat.find_spec u
  refine ⟨shortcutStep^[Nat.find u] x,⟨Nat.find u,e,rfl,?_,?_⟩,?_⟩
  · intro i h
    exact g.trans_le (v _ (mem_range.mpr (Nat.lt_succ_of_le h)))
  · intro i h
    exact g.trans_lt (lt_of_le_of_ne (v _ (mem_range.mpr (by omega)))
      (Ne.symm (Nat.find_min u h)))
  rintro _ ⟨i,p,rfl,a,r⟩
  have t : f i = f j := le_antisymm (a j (Nat.le_of_lt_succ (mem_range.mp b)))
    (v i (mem_range.mpr (by omega)))
  have d : Nat.find u = i := Nat.find_eq_iff u |>.mpr
    ⟨t,fun k h z => (lt_irrefl (f i)) ((show f i < f k from r k h).trans_eq (z.trans t.symm))⟩
  rw [d]

/-- Every eligible observation date is allowed, including dates chosen after seeing the path. -/
def SilketteEver (y x : ℕ) :=
  ∃ L, (Nat.log 2 x+1)^2 ≤ L ∧ SilketteSeed L x y

end CollatzConjecture.Ceiling.FirstOctaveSeeds

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

/-- A finite cover of all sites reaching w by m shortcut steps. -/
def silkettePre (w : ℕ) : ℕ → Finset ℕ
  | 0 => {w}
  | m+1 => insert w (((silkettePre w m).image fun u => 2*u) ∪
      ((silkettePre w m).image fun u => (2*u-1)/3))

lemma silkette_pre (h : i ≤ m) (q : shortcutStep^[i] y = z) : y ∈ silkettePre z m := by
  induction m generalizing i y with
  | zero =>
    have e : i = 0 := by omega
    simpa [e,silkettePre] using q
  | succ m ih =>
    rw [silkettePre,mem_insert]
    cases i with
    | zero => exact Or.inl q
    | succ i =>
      rw [Function.iterate_succ_apply] at q
      have u := ih (by omega : i ≤ m) q
      have d : y = 2*shortcutStep y ∨
          (shortcutStep y % 3 = 2 ∧ y = (2*shortcutStep y-1)/3) :=
        shortcutStep_eq_iff_parents.mp rfl
      right
      rcases d with d|⟨_,d⟩
      · exact mem_union_left _ (mem_image.mpr ⟨_,u,d.symm⟩)
      exact mem_union_right _ (mem_image.mpr ⟨_,u,d.symm⟩)

lemma silkette_size (z m : ℕ) : (silkettePre z m).card < 2^(m+1) := by
  induction m with
  | zero => simp [silkettePre]
  | succ m ih =>
    rw [silkettePre,pow_succ]
    have h := (card_insert_le z _).trans (Nat.add_le_add_right
      ((card_union_le ((silkettePre z m).image fun u => 2*u)
        ((silkettePre z m).image fun u => (2*u-1)/3)).trans
        (Nat.add_le_add card_image_le card_image_le)) 1)
    exact lt_of_le_of_lt h (by omega)

end CollatzConjecture.Ceiling.FirstOctaveSeeds

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

noncomputable def silketteEntry (z k : ℕ) :=
  if h : ∃ i, Nat.log 2 (shortcutStep^[i] z) = k then
    shortcutStep^[Nat.find h] z else 0

/-- All eligible observations sharing a retained site z come from one small list. -/
noncomputable def silketteTable (m z : ℕ) :=
  silkettePre z m ∪ (range (Nat.log 2 z+1)).image (silketteEntry z)

lemma silkette_entry (h : shortcutStep^[i] z = y)
    (b : Nat.log 2 y ≤ Nat.log 2 z)
    (f : ∀ j < i, Nat.log 2 y < Nat.log 2 (shortcutStep^[j] z)) :
    y ∈ silketteTable m z := by
  refine mem_union_right _ (mem_image.mpr
    ⟨Nat.log 2 y,mem_range.mpr (Nat.lt_succ_of_le b),?_⟩)
  have e : ∃ j, Nat.log 2 (shortcutStep^[j] z) = Nat.log 2 y := ⟨i,by rw [h]⟩
  have v := Nat.find_eq_iff e |>.mpr
    (show Nat.log 2 (shortcutStep^[i] z) = Nat.log 2 y ∧
       ∀ k < i, Nat.log 2 (shortcutStep^[k] z) ≠ Nat.log 2 y from
      ⟨by rw [h],fun k a => (f k a).ne'⟩)
  rw [silketteEntry,dite_eq_left e,v,h]

lemma silkette_card (m z : ℕ) :
    (silketteTable m z).card ≤ (2^(m+1)+1)*(Nat.log 2 z+1) := by
  unfold silketteTable
  refine le_trans (card_union_le ..) ?_
  have h := add_le_add (silkette_size z m).le
    (card_image_le (s:=range (Nat.log 2 z+1)) (f:=silketteEntry z))
  rw [card_range] at h
  exact h.trans (by rw [add_mul,one_mul];gcongr;exact Nat.le_mul_of_pos_right _ (by omega))

end CollatzConjecture.Ceiling.FirstOctaveSeeds

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

lemma silkette_close (h : boltonC^m ≤ 1/2)
    (u : CamletFirst boltonC (fun _ => True) (fun _ _ => True) t x z)
    (a : 0 < z) (g : i < t)
    (q : Nat.log 2 (shortcutStep^[i] x) ≤ Nat.log 2 z) : t-i < m := by
  have c := cameline_slope.pos
  have d := cameline_slope.short
  by_contra! p
  have b := (pow_le_pow_of_le_one c.le d.le p).trans h
  have e := (u.line camlet_all c d g).trans_le
    (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _))
  change (z:ℝ) < 1 / 2 * ↑(shortcutStep^[i] x) at e
  have r : 2*z < shortcutStep^[i] x := by
    exact_mod_cast (show 2*(z:ℝ) < (shortcutStep^[i] x:ℝ) by linarith only [e])
  have k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (shortcutStep^[i] x)
  rw [pow_succ'] at k
  exact r.not_ge (k.le.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_right (by decide) q).trans (Nat.pow_log_le_self _ a.ne'))))

/-- If the record is reached, observations before it are bounded inverse
images. All later ones are first entries in a lower octave. -/
theorem silkette_split (h : boltonC^m ≤ 1/2)
    (u : CamletFirst boltonC (fun _ => True) (fun _ _ => True) t x z)
    (a : 0 < z) (g : t ≤ L) (v : SilketteSeed L x y) : y ∈ silketteTable m z := by
  obtain ⟨i,_,rfl,b,f⟩ := v
  have q := b t g
  have hu : shortcutStep^[t] x = z := u.endpt
  rw [hu] at q
  rcases lt_or_ge i t with d|d
  · have l := silkette_close h u a d q
    refine mem_union_left _ (silkette_pre l.le ?_)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel d.le,hu]
  refine silkette_entry (i:=i-t) ?_ q ?_
  · rw [← hu,← Function.iterate_add_apply,Nat.sub_add_cancel d]
  intro j l
  rw [← hu,← Function.iterate_add_apply]
  exact f _ (by omega)

end CollatzConjecture.Ceiling.FirstOctaveSeeds

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

noncomputable def silketteCover (m z : ℕ) :=
  range (2^m) ∪ silketteTable m z

lemma silkette_cover (m z : ℕ) :
    (silketteCover m z).card ≤ (2^m+(2^(m+1)+1))*(Nat.log 2 z+1) := by
  refine (card_union_le ..).trans ?_
  rw [card_range,add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (silkette_card ..)

/-- One retained z per x serves simultaneously for every possible seed. -/
theorem silkette_stop (h : boltonC^m ≤ 1/2) (p : 0 < x) :
    ∃ z, 0 < z ∧ z ≤ x ∧ BoltonUnion boltonC z ∧ CoutilVisit boltonC z x ∧
      ∀ y, SilketteEver y x → y ∈ silketteCover m z := by
  have c := cameline_slope.pos
  have d := cameline_slope.short
  obtain ⟨t,z,u⟩ := camlet_first c d (fun _ => True) (fun _ _ => True) x
  have a : 0 < z := by
    have e := lower_clock x t
    rw [u.endpt] at e
    exact Nat.pos_of_ne_zero fun f => by rw [f,mul_zero] at e;omega
  refine ⟨z,a,(u.record camlet_all c d).start,?_,⟨t,u.endpt,coutil_first camlet_all c d u a⟩,?_⟩
  · refine ⟨boltonC,fun _ => True,le_rfl,fun _ b => False.elim (b trivial),?_⟩
    rintro ⟨i,q,_,v,b⟩
    exact u.stop ⟨i,q,trivial,v,b⟩
  rintro y ⟨L,q,v⟩
  rcases le_total m (Nat.log 2 x+1) with r|r
  · have g := u.time camlet_all c d h p (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x)
    rw [pow_two] at q
    exact mem_union_right _ (silkette_split h u a (g.trans ((Nat.mul_le_mul_right _ r).trans q)) v)
  obtain ⟨_,_,_,b,_⟩ := v
  have e : Nat.log 2 y ≤ Nat.log 2 x := b 0 (Nat.zero_le _)
  exact mem_union_left _ (mem_range.mpr
    ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) y).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))))

end CollatzConjecture.Ceiling.FirstOctaveSeeds

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

noncomputable def silketteSites (m y N : ℕ) :=
  camelineSites (fun z => y ∈ silketteCover m z) N

/-- Single seed, with a union over all possible observation dates inside the event. -/
theorem silkette_cost (b : boltonC^m ≤ 1/2) :
    ∃ B : ℝ, 0 < B ∧ ∀ y N,
      positiveStartsFraction (SilketteEver y) N ≤ B*targetFee (silketteSites m y N) := by
  obtain ⟨B,h,v⟩ := coutil_visit cameline_slope
  refine ⟨B,h,?_⟩
  intro y N
  rw [← cameline_rate]
  rcases N.eq_zero_or_pos with rfl|u
  · rw [Nat.cast_zero,div_zero]
    exact mul_nonneg h.le (targetFee_nn _)
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  let U := silketteSites m y N
  let f (z : ℕ) := (Icc 1 N).filter (CoutilVisit boltonC z)
  have s : (Icc 1 N).filter (SilketteEver y) ⊆ U.biUnion f := by
    intro x hx
    obtain ⟨l,q⟩ := mem_filter.mp hx
    obtain ⟨z,a,r,k,e,w⟩ := silkette_stop b (mem_Icc.mp l).1
    exact mem_biUnion.mpr ⟨z,cameline_sites.mpr
      ⟨a,r.trans (mem_Icc.mp l).2,w _ q,k⟩,mem_filter.mpr ⟨l,e⟩⟩
  have d := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card s).trans card_biUnion_le)
  rw [Nat.cast_sum] at d
  refine d.trans ?_
  rw [targetFee,mul_sum,sum_mul]
  refine sum_le_sum fun z hz => ?_
  have p := (cameline_sites.mp hz).1
  have a := v N z p (f z) (filter_subset ..) fun x e => (mem_filter.mp e).2
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact a

end CollatzConjecture.Ceiling.FirstOctaveSeeds

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

noncomputable def silketteFactor (m : ℕ) := (↑(2^m+(2^(m+1)+1) : ℕ) : ℝ)

/-- Count the number of seeds that could charge the same z, even with separate samples. -/
lemma silkette_column (m z : ℕ) (I : Finset ℕ) (f : ℕ → ℕ) (p : ℝ) :
    (∑ y ∈ I, if z ∈ silketteSites m y (f y) then camelineMass p z else 0) ≤
      silketteFactor m * camelineWeight p z := by
  let R := I.filter fun y => z ∈ silketteSites m y (f y)
  have e : R ⊆ silketteCover m z := by
    intro y h
    exact (cameline_sites.mp (mem_filter.mp h).2).2.2.1
  have a : (↑R.card : ℝ) ≤ silketteFactor m * ((Nat.log 2 z:ℝ)+1) := by
    unfold silketteFactor
    exact_mod_cast ((card_le_card e).trans (silkette_cover m z))
  rw [← sum_filter,sum_const,nsmul_eq_mul,camelineWeight,← mul_assoc]
  exact mul_le_mul_of_nonneg_right a (cameline_nn _ _)

lemma silkette_dom (b : 0 < B) (q : 0 < α) (r : α ≤ 1) (u :
    positiveStartsFraction P N ≤ B*targetFee S) :
    positiveStartsFraction P N ^ α ≤ B^α*∑ z ∈ S, camelineMass α z := by
  refine (Real.rpow_le_rpow (cameline_fraction _ _).1 u q.le).trans ?_
  rw [Real.mul_rpow b.le (targetFee_nn _)]
  exact mul_le_mul_of_nonneg_left (cameline_subadd q r S
    (fun z : ℕ => (1:ℝ)/z) (fun _ => by positivity)) (by positivity)

end CollatzConjecture.Ceiling.FirstOctaveSeeds

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

/-- The window, the sample size, and the seed being tested need not be coupled. -/
theorem silkette_maximal : ∃ B : ℝ, 0 < B ∧ ∀ (I : Finset ℕ) (f : ℕ → ℕ),
    (∑ y ∈ I, positiveStartsFraction (SilketteEver y) (f y) ^ (19/20:ℝ)) ≤ B := by
  obtain ⟨m,r⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/2 by norm_num) cameline_slope.short
  obtain ⟨D,a,h⟩ := silkette_cost r.le
  obtain ⟨G,g⟩ := bolton_tail bolton_gap
  have b := g.1
  have c := cameline_pos (19/20)
  have p := sub_pos.mpr cameline_ratio
  have d : 0 < silketteFactor m := by unfold silketteFactor;positivity
  refine ⟨D^(19/20:ℝ)*(silketteFactor m*(G*camelineFactor (19/20)*
    (1/(1-camelineFactor (19/20)*boltonR)^2))),by positivity,?_⟩
  intro I f
  let S := I.biUnion fun y => silketteSites m y (f y)
  have u (z) (e : z ∈ S) : 0 < z ∧ BoltonUnion boltonC z := by
    obtain ⟨y,_,w⟩ := mem_biUnion.mp e
    exact ⟨(cameline_sites.mp w).1,(cameline_sites.mp w).2.2.2⟩
  have q := cameline_weight g bolton_gap.positive.le (by norm_num) cameline_ratio u
  refine le_trans (sum_le_sum fun y _ =>
    silkette_dom a (by norm_num : (0:ℝ) < 19/20) (by norm_num) (h y (f y))) ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q d.le)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum fun z _ => silkette_column m z I f (19/20))
  rw [sum_comm]
  refine sum_le_sum fun y e => ?_
  have t : S.filter (fun z => z ∈ silketteSites m y (f y)) = silketteSites m y (f y) := by
    ext z
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => mem_biUnion.mpr ⟨y,e,h⟩
  rw [← sum_filter,t]

end CollatzConjecture.Ceiling.FirstOctaveSeeds

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

/-- Supremum over samples outside the probability, union over dates inside. -/
theorem silkette_summable :
    Summable fun i => camelinePeak (SilketteEver i) ^ (19/20:ℝ) := by
  obtain ⟨B,_,u⟩ := silkette_maximal
  choose f e using fun i => cameline_select (SilketteEver i)
  refine summable_of_sum_le (c:=(2:ℝ)^(19/20:ℝ)*B)
    (fun i => Real.rpow_nonneg (cameline_nn_peak (SilketteEver i)) _) (fun I => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u I f) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Real.mul_rpow (by norm_num) (cameline_fraction _ _).1]
  exact Real.rpow_le_rpow (cameline_nn_peak _) (e i) (by norm_num)

/-- The probability of producing a seed of peak frequency at most δ is
o(δ^(1/20)), even for paths allowed more than one eligible seed. -/
theorem silkette_clipped :
    Tendsto (fun δ => ∑' i, camelineClip δ (camelinePeak (SilketteEver i))) (𝓝 0) (𝓝 0) := by
  have z : Tendsto (fun δ : ℝ => (max δ 0) ^ (19/20:ℝ)) (𝓝 0) (𝓝 0) := by
    have d : Tendsto (fun δ : ℝ => max δ 0) (𝓝 0) (𝓝 (max 0 0)) :=
      tendsto_id.max tendsto_const_nhds
    simpa only [max_self,Real.zero_rpow (by norm_num : (19/20:ℝ) ≠ 0)] using
      d.rpow_const (p:=19/20) (Or.inr (by norm_num))
  have v (i : ℕ) (δ : ℝ) := cameline_clip (cameline_nn_peak (SilketteEver i)) δ
  have l (i : ℕ) : Tendsto (fun δ => camelineClip δ (camelinePeak (SilketteEver i))) (𝓝 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
      (fun δ => (v i δ).1) (fun δ => (v i δ).2.1)
  have f := tendsto_tsum_of_dominated_convergence (𝓕:=𝓝 0) silkette_summable
    (f:=fun δ i => camelineClip δ (camelinePeak (SilketteEver i))) (g:=fun _ => (0:ℝ))
    l (Eventually.of_forall fun δ i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (v i δ).1];exact (v i δ).2.2)
  simpa only [tsum_zero] using f

end CollatzConjecture.Ceiling.FirstOctaveSeeds

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

/-- A common reading function g. A path is counted whenever any eligible
seed gives the requested label. -/
def SilketteOutput {ι : Type*} (g : ℕ → ι) (i : ι) (x : ℕ) :=
  ∃ y, SilketteEver y x ∧ g y = i

lemma silkette_lt (q : SilketteEver y x) (h : 0 < x) : y < 2*x := by
  obtain ⟨_,_,_,_,_,f,_⟩ := q
  have b : Nat.log 2 y ≤ Nat.log 2 x := f 0 (Nat.zero_le _)
  have k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
  rw [pow_succ'] at k
  exact k.trans_le (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_right (by decide) b).trans (Nat.pow_log_le_self _ h.ne')))

lemma silkette_union {ι : Type*} (g : ℕ → ι) (i : ι) (N : ℕ) :
    positiveStartsFraction (SilketteOutput g i) N ≤
      ∑ y ∈ (range (2*N)).filter (fun y => g y = i), camelinePeak (SilketteEver y) := by
  let U := (range (2*N)).filter (fun y => g y = i)
  let f (y : ℕ) := (Icc 1 N).filter (SilketteEver y)
  have s : (Icc 1 N).filter (SilketteOutput g i) ⊆ U.biUnion f := by
    intro x hx
    obtain ⟨l,y,q,b⟩ := mem_filter.mp hx
    have r := mem_Icc.mp l
    exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr
      ((silkette_lt q r.1).trans_le (Nat.mul_le_mul_left _ r.2)),b⟩,mem_filter.mpr ⟨l,q⟩⟩
  have d := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card s).trans card_biUnion_le)
  rw [Nat.cast_sum] at d
  rw [← cameline_rate]
  refine le_trans (div_le_div_of_nonneg_right d (Nat.cast_nonneg N)) ?_
  rw [sum_div]
  exact sum_le_sum fun y _ => (cameline_rate (SilketteEver y) N).trans_le
    (cameline_le (SilketteEver y) N)

end CollatzConjecture.Ceiling.FirstOctaveSeeds

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

lemma silkette_min (u : 0 ≤ δ) (S : Finset ℕ) (f : ℕ → ℝ)
    (a : ∀ i, 0 ≤ f i) :
    min δ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, min δ (f i) := by
  by_cases h : ∀ i ∈ S, f i ≤ δ
  · rw [sum_congr (s₁:=S) (s₂:=S) (f:=fun i => min δ (f i)) (g:=f)
      rfl (fun i e => min_eq_right (h i e))]
    exact min_le_right ..
  push Not at h
  obtain ⟨i,e,p⟩ := h
  refine (min_le_left ..).trans ?_
  exact (min_eq_left p.le).symm.trans_le
    (single_le_sum (f:=fun i => min δ (f i)) (fun j _ => le_min u (a j)) e)

noncomputable def silketteCap (δ : ℝ) (y : ℕ) :=
  min (max δ 0) (camelinePeak (SilketteEver y) ^ (19/20:ℝ))

lemma silkette_cap_nn (δ : ℝ) (y : ℕ) : 0 ≤ silketteCap δ y :=
  le_min (le_max_right ..) (Real.rpow_nonneg (cameline_nn_peak _) _)

lemma silkette_cap_sum (δ : ℝ) : Summable (silketteCap δ) :=
  silkette_summable.of_nonneg_of_le (silkette_cap_nn δ) (fun _ => min_le_right ..)

theorem silkette_vanish :
    Tendsto (fun δ => ∑' i, silketteCap δ i) (𝓝 0) (𝓝 0) := by
  have v (i : ℕ) : Tendsto (fun δ => silketteCap δ i) (𝓝 0) (𝓝 0) := by
    have d : Tendsto (fun δ : ℝ => max δ 0) (𝓝 0) (𝓝 (max 0 0)) :=
      tendsto_id.max tendsto_const_nhds
    rw [max_self] at d
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d
      (fun δ => silkette_cap_nn δ i) (fun δ => min_le_left ..)
  have f := tendsto_tsum_of_dominated_convergence (𝓕:=𝓝 0) silkette_summable
    (f:=silketteCap) (g:=fun _ => (0:ℝ)) v (Eventually.of_forall fun δ i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (silkette_cap_nn δ i)];exact min_le_right ..)
  simpa only [tsum_zero] using f

end CollatzConjecture.Ceiling.FirstOctaveSeeds

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

noncomputable def silketteFiber {ι : Type*} (δ : ℝ) (g : ℕ → ι) (i : ι) (y : ℕ) :=
  if g y = i then silketteCap δ y else 0

lemma silkette_fiber_nn {ι : Type*} (δ : ℝ) (g : ℕ → ι) (i : ι) (y : ℕ) :
    0 ≤ silketteFiber δ g i y := by
  unfold silketteFiber
  split <;> first | exact silkette_cap_nn .. | exact le_rfl

lemma silkette_fiber_sum {ι : Type*} (δ : ℝ) (g : ℕ → ι) (i : ι) :
    Summable (silketteFiber δ g i) :=
  (silkette_cap_sum δ).of_nonneg_of_le (silkette_fiber_nn δ g i) fun y => by
    unfold silketteFiber
    split <;> first | exact le_rfl | exact silkette_cap_nn ..

lemma silkette_fiber {ι : Type*} (δ : ℝ) (g : ℕ → ι) (i : ι) :
    min (max δ 0) (camelinePeak (SilketteOutput g i) ^ (19/20:ℝ)) ≤
      ∑' y, silketteFiber δ g i y := by
  have v := le_max_right δ (0:ℝ)
  let A := ∑' y, silketteFiber δ g i y
  have c : 0 ≤ A := tsum_nonneg (silkette_fiber_nn δ g i)
  rcases le_or_gt (max δ 0) A with h|h
  · exact (min_le_left ..).trans h
  have e : camelinePeak (SilketteOutput g i) ≤ A ^ ((19/20:ℝ)⁻¹) := by
    apply ciSup_le
    intro N
    have d := Real.rpow_le_rpow (cameline_fraction _ _).1 (silkette_union g i N)
      (by norm_num : (0:ℝ) ≤ 19/20)
    let S := (range (2*N)).filter fun y => g y = i
    have r := min_le_min_left (max δ 0) (d.trans (cameline_subadd (by norm_num) (by norm_num)
      S (fun y => camelinePeak (SilketteEver y)) (fun _ => cameline_nn_peak _)))
    have t := r.trans (silkette_min v S _ (fun y =>
      Real.rpow_nonneg (cameline_nn_peak _) _))
    have l : (∑ y ∈ S, silketteCap δ y) ≤ A := by
      refine le_trans (sum_le_sum (g:=silketteFiber δ g i) fun y b => ?_)
        ((silkette_fiber_sum δ g i).sum_le_tsum S (fun _ _ => silkette_fiber_nn ..))
      rw [silketteFiber,ite_eq_left (mem_filter.mp b).2]
    have w := (le_of_not_gt (fun z => (not_lt_of_ge (t.trans l)) (lt_min h z)))
    rw [← Real.rpow_le_rpow_iff (cameline_fraction _ _).1 (by positivity)
      (by norm_num : (0:ℝ) < 19/20),Real.rpow_inv_rpow c (by norm_num)]
    exact w
  exact (min_le_right ..).trans ((Real.rpow_le_rpow (cameline_nn_peak _) e
    (by norm_num : (0:ℝ) ≤ 19/20)).trans_eq (Real.rpow_inv_rpow c (by norm_num)))

end CollatzConjecture.Ceiling.FirstOctaveSeeds

namespace CollatzConjecture.Ceiling.FirstOctaveSeeds
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies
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

/-- Clipped powers can only decrease under a common coarsening of the seeds.
The right side is independent of the map, the finite labels and all sample sizes. -/
theorem silkette_labels {ι : Type*} (δ : ℝ) (g : ℕ → ι) (I : Finset ι) :
    (∑ i ∈ I, min (max δ 0) (camelinePeak (SilketteOutput g i) ^ (19/20:ℝ))) ≤
      ∑' y, silketteCap δ y := by
  refine le_trans (sum_le_sum fun i _ => silkette_fiber δ g i) ?_
  have h : ∀ i ∈ I, Summable (silketteFiber δ g i) := fun i _ => silkette_fiber_sum δ g i
  rw [← Summable.tsum_finsetSum h]
  have v (y : ℕ) : (∑ i ∈ I, silketteFiber δ g i y) ≤ silketteCap δ y := by
    unfold silketteFiber
    rw [sum_ite_eq I (g y) (fun _ => silketteCap δ y)]
    split <;> first | exact le_rfl | exact silkette_cap_nn ..
  exact Summable.tsum_le_tsum v ((silkette_cap_sum δ).of_nonneg_of_le
    (fun y => sum_nonneg fun i _ => silkette_fiber_nn ..) v) (silkette_cap_sum δ)

theorem silkette_uniform {ι : Type*} (h : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : ℕ → ι) (I : Finset ι) (a : ι → ℝ),
      (∀ i ∈ I, 0 ≤ a i ∧ a i ≤ camelinePeak (SilketteOutput g i) ∧ a i ≤ δ) →
      (∑ i ∈ I, (a i) ^ (19/20:ℝ)) < ε := by
  have t := (silkette_vanish.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))).eventually
    (gt_mem_nhds h)
  obtain ⟨d,r,w⟩ := (t.and self_mem_nhdsWithin).exists
  have p : 0 < d := w
  refine ⟨d^((19/20:ℝ)⁻¹),by positivity,?_⟩
  intro g I a u
  refine lt_of_le_of_lt ?_ ((silkette_labels d g I).trans_lt r)
  apply sum_le_sum
  intro i e
  obtain ⟨v,q,b⟩ := u i e
  refine le_min ?_ (Real.rpow_le_rpow v q (by norm_num))
  rw [max_eq_left p.le]
  exact (Real.rpow_le_rpow v b (by norm_num : (0:ℝ) ≤ 19/20)).trans_eq
    (Real.rpow_inv_rpow p.le (by norm_num))

end CollatzConjecture.Ceiling.FirstOctaveSeeds
