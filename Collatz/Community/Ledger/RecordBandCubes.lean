import Collatz.Community.Ledger.FiniteRecordMajorant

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
Conditional mass and the cubic moment of a band of record gains and displacements. Finite adaptation of the ordered triple argument and estimate (5) in Plasma AI L13779. The coarser quadratic cost in displacement allows the same occupation estimate for short and long continuations.
-/

namespace CollatzConjecture.Ceiling.RecordBandCubes
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


/-- The shortest suffix with q odd letters begins with an odd letter. -/
lemma silkaline_odd (a : 0 < q) (b : q ≤ shortcutOddCount t x) :
    ∃ i l : ℕ, t = i+l ∧ 0 < l ∧
      shortcutOddCount l (shortcutStep^[i] x) = q ∧ shortcutStep^[i] x % 2 = 1 := by
  induction t generalizing x with
  | zero =>
    rw [show shortcutOddCount 0 x = 0 from rfl] at b
    omega
  | succ t ih =>
    have w : shortcutOddCount (t+1) x = x%2 + shortcutOddCount t (shortcutStep x) := by
      rw [Nat.add_comm t,shortcutOddCount_add]
      simp [shortcutOddCount,Nat.even_iff]
      split <;> omega
    by_cases h : q ≤ shortcutOddCount t (shortcutStep x)
    · obtain ⟨i,l,p,d,m,r⟩ := ih h
      refine ⟨i+1,l,by omega,d,?_,?_⟩
      · rwa [Function.iterate_succ_apply]
      · rwa [Function.iterate_succ_apply]
    · refine ⟨0,t+1,by omega,by omega,?_,?_⟩ <;> rw [Function.iterate_zero_apply] <;> omega

lemma silkaline_first (a : x%2 = 1) :
    interceptAt 1 x = 1 ∧ shortcutOddCount 1 x = 1 := by
  have v := child_odd (t:=0) (x:=x) a
  simpa [interceptAt,shortcutOddCount] using v

lemma silkaline_lower (p : 0 < l) (a : x%2 = 1) :
    3^shortcutOddCount l x ≤ 3*interceptAt l x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [verel_intercept,shortcutOddCount_add,(silkaline_first a).1,
    (silkaline_first a).2,pow_add,pow_one,mul_one]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)

end CollatzConjecture.Ceiling.RecordBandCubes

namespace CollatzConjecture.Ceiling.RecordBandCubes
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


def SilkalineFits (q y : ℕ) (s : ℕ × ℕ) :=
  Nat.ModEq (3^q) (2^s.1*y) (interceptAt s.1 s.2)

lemma silkaline_remainder
    (c : shortcutOddCount l (shortcutStep^[i] x) = q)
    (h : SilkalineFits q y (i+l,x)) :
    SilkalineFits q y (l,shortcutStep^[i] x % 2^l) := by
  change Nat.ModEq (3^q) (2^(i+l)*y) (interceptAt (i+l) x) at h
  change Nat.ModEq (3^q) (2^l*y) (interceptAt l (shortcutStep^[i] x % 2^l))
  rw [loden_residue]
  apply Nat.ModEq.cancel_left_of_coprime (verel_coprime i q).symm
  rw [pow_add,mul_assoc,verel_intercept,c,add_comm,Nat.ModEq,Nat.add_mul_mod_self_left] at h
  exact h

lemma silkaline_scale (b : 0 < Y)
    (p : verelGain t x ≤ 2*X) (d : verelStretch t x ≤ 2*Y) :
    (interceptAt t x:ℝ) ≤ 4*X*Y*2^t := by
  have e : (interceptAt t x:ℝ) / 3^shortcutOddCount t x ≤ 2*Y := by
    unfold verelStretch at d
    linarith only [d]
  have z := (div_le_iff₀ (by positivity)).mp e
  have m := (div_le_iff₀ (by positivity)).mp p
  refine z.trans ((mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 2*Y)).trans_eq ?_)
  ring

lemma silkaline_short (p : (interceptAt (i+l) x:ℝ) ≤ 4*X*Y*2^(i+l)) :
    (interceptAt l (shortcutStep^[i] x % 2^l):ℝ) ≤ 4*X*Y*2^l := by
  have d : 2^i*interceptAt l (shortcutStep^[i] x) ≤ interceptAt (i+l) x := by
    rw [verel_intercept]
    exact Nat.le_add_left ..
  rw [loden_residue]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^i)
  rw [pow_add] at p
  rw [show (2:ℝ)^i * (4*X*Y*2^l) = 4*X*Y*(2^i*2^l) by ring]
  exact le_trans (by exact_mod_cast d) p

end CollatzConjecture.Ceiling.RecordBandCubes

namespace CollatzConjecture.Ceiling.RecordBandCubes
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


noncomputable def silkalineU (q l : ℕ) := (3:ℝ)^q/2^l

lemma silkaline_pos (q l : ℕ) : 0 < silkalineU q l := by
  unfold silkalineU
  positivity

noncomputable def silkalineEnds (X Y : ℝ) (q y l : ℕ) :=
  (byOutput q l q (2^l*y%3^q)).filter fun u =>
    3^q ≤ 3*interceptAt l u ∧ (interceptAt l u:ℝ) ≤ 4*X*Y*2^l

lemma silkaline_end (a : 0 < l) (d : shortcutStep^[i] x%2 = 1)
    (c : shortcutOddCount l (shortcutStep^[i] x) = q)
    (h : SilkalineFits q y (i+l,x))
    (p : (interceptAt (i+l) x:ℝ) ≤ 4*X*Y*2^(i+l)) :
    shortcutStep^[i] x%2^l ∈ silkalineEnds X Y q y l := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (Nat.mod_lt _ (by positivity)),?_⟩,?_⟩,?_,silkaline_short p⟩
  · rw [shortcutOddCount_mod_pow,c]
  · exact (silkaline_remainder c h).symm
  · rw [loden_residue,← c]
    exact silkaline_lower a d

lemma silkaline_cap (n : (silkalineEnds X Y q y l).Nonempty) :
    silkalineU q l ≤ 12*X*Y := by
  obtain ⟨u,h⟩ := n
  obtain ⟨_,v,w⟩ := mem_filter.mp h
  have g : (3:ℝ)^q ≤ 3*interceptAt l u := by exact_mod_cast v
  rw [silkalineU,div_le_iff₀ (by positivity)]
  linarith only [g,w]

lemma silkaline_size (n : (silkalineEnds X Y q y l).Nonempty) :
    ((silkalineEnds X Y q y l).card:ℝ) * silkalineU q l ≤ 16*X*Y := by
  obtain ⟨u,hu,w⟩ := exists_max_image _ (fun x => interceptAt l x / 3^q) n
  have p := word_rank q l q (2^l*y%3^q) u
  have d : (silkalineEnds X Y q y l).card ≤ interceptAt l u / 3^q + 1 := by
    refine le_trans (card_le_card ?_) p
    exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,w x hx⟩
  have s : ((silkalineEnds X Y q y l).card:ℝ) ≤ (interceptAt l u:ℝ)/3^q + 1 := by
    have e := (Nat.cast_le (α:=ℝ)).mpr d
    rw [Nat.cast_add,Nat.cast_one] at e
    refine e.trans (add_le_add_left ?_ _)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (interceptAt l u) (3^q)
  have f : (interceptAt l u:ℝ)/3^q * silkalineU q l ≤ 4*X*Y := by
    rw [silkalineU,div_mul_div_comm]
    rw [show (interceptAt l u:ℝ) * 3^q / (3^q*2^l) = (interceptAt l u:ℝ) / 2^l by field_simp]
    exact (div_le_iff₀ (by positivity)).mpr (mem_filter.mp hu).2.2
  refine (mul_le_mul_of_nonneg_right s (silkaline_pos q l).le).trans ?_
  rw [add_mul,one_mul]
  linarith only [f,silkaline_cap n]

end CollatzConjecture.Ceiling.RecordBandCubes

namespace CollatzConjecture.Ceiling.RecordBandCubes
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


def silkalineFront (l : ℕ) (s : ℕ × ℕ) := (s.1-l,s.2%2^(s.1-l))

def SilkalineLast (l u : ℕ) (s : ℕ × ℕ) :=
  l ≤ s.1 ∧ shortcutStep^[s.1-l] s.2 % 2^l = u

lemma silkaline_inj {S : Finset (ℕ × ℕ)}
    (p : ∀ s ∈ S, s.2 < 2^s.1) (r : ∀ s ∈ S, SilkalineLast l u s) :
    Set.InjOn (silkalineFront l) S := by
  intro s hs a ha h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  obtain ⟨v,z⟩ := r s hs
  obtain ⟨w,b⟩ := r a ha
  have g : s.1 = a.1 := by omega
  rw [← g] at f b
  apply Prod.ext g
  apply verel_split (i:=s.1-l) (j:=l) _ _ f (z.trans b.symm)
  · rw [Nat.sub_add_cancel v]; exact p s hs
  · rw [Nat.sub_add_cancel v,g]; exact p a ha

lemma silkaline_gain {s : ℕ × ℕ} (a : SilkalineLast l u s)
    (q₀ : shortcutOddCount l u = q) :
    carbasineGain s = carbasineGain (silkalineFront l s) * silkalineU q l := by
  obtain ⟨e,f⟩ := a
  change verelGain s.1 s.2 =
    verelGain (s.1-l) (s.2%2^(s.1-l)) * ((3:ℝ)^q/2^l)
  rw [verel_mod,← q₀,← f,shortcutOddCount_mod_pow]
  change _ = _ * verelGain l (shortcutStep^[s.1-l] s.2)
  rw [← verel_add,Nat.sub_add_cancel e]

lemma silkaline_mass {s : ℕ × ℕ} (a : l ≤ s.1) (q : ℕ) :
    3^q * verelMass s = silkalineU q l * verelMass (silkalineFront l s) := by
  change (3:ℝ)^q * (1/2^s.1) = 3^q/2^l * (1/2^(s.1-l))
  rw [div_mul_div_comm,mul_one,← pow_add,Nat.add_sub_of_le a,mul_one_div]

lemma silkaline_front {S : Finset (ℕ × ℕ)} (a : 0 < X)
    (p : ∀ s ∈ S, s.2 < 2^s.1) (r : ∀ s ∈ S, SilkalineLast l u s)
    (h : ∀ s ∈ S, X ≤ carbasineGain s)
    (q₀ : shortcutOddCount l u = q) :
    ∑ s ∈ S, 3^q * verelMass s ≤ 32/X * silkalineU q l^2 := by
  let L := S.sup Prod.fst + 1
  have b := silkaline_pos q l
  have g := div_pos a b
  have n (s) (hs : s ∈ S) : silkalineFront l s ∈ verelWords (X / silkalineU q l) L := by
    refine verel_mem.mpr ⟨?_,Nat.mod_lt _ (by positivity),?_⟩
    · exact lt_of_le_of_lt (Nat.sub_le s.1 l) (Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hs))
    · rw [div_le_iff₀ b]
      exact (h s hs).trans_eq (silkaline_gain (r s hs) q₀)
  refine le_trans (verel_inject (w:=fun s => silkalineU q l * verelMass s)
    (fun s => mul_nonneg b.le (verel_mass_pos s).le) n (silkaline_inj p r)
    (fun s hs => (silkaline_mass (s:=s) (r s hs).1 q).le)) ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (verel_words g L) b.le).trans_eq (by field_simp)

end CollatzConjecture.Ceiling.RecordBandCubes

namespace CollatzConjecture.Ceiling.RecordBandCubes
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


def SilkalineGroup (X Y : ℝ) (q y l : ℕ) (s : ℕ × ℕ) :=
  ∃ u ∈ silkalineEnds X Y q y l, SilkalineLast l u s

lemma silkaline_group {S : Finset (ℕ × ℕ)} (a : 0 < X) (b : 0 < Y)
    (p : ∀ s ∈ S, s.2 < 2^s.1)
    (h : ∀ s ∈ S, X ≤ carbasineGain s)
    (r : ∀ s ∈ S, SilkalineGroup X Y q y l s) :
    ∑ s ∈ S, 3^q * verelMass s ≤ 512 * Y * silkalineU q l := by
  have v := silkaline_pos q l
  let U := silkalineEnds X Y q y l
  have w (s) (hs : s ∈ S) : ∃ u ∈ U, SilkalineLast l u s := r s hs
  have f := verel_union (a:=fun s => 3^q * verelMass s)
    (fun s => mul_nonneg (by positivity) (verel_mass_pos s).le) w
  refine f.trans ?_
  by_cases n : U.Nonempty
  · have g (u) (hu : u ∈ U) :
        ∑ s ∈ S.filter (SilkalineLast l u), 3^q * verelMass s ≤ 32/X * silkalineU q l^2 := by
      exact silkaline_front a (fun s hs => p s (mem_filter.mp hs).1)
        (fun _ hs => (mem_filter.mp hs).2) (fun s hs => h s (mem_filter.mp hs).1)
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1).2
    refine le_trans (sum_le_sum g) ?_
    rw [sum_const,nsmul_eq_mul]
    have z := silkaline_size n
    field_simp
    unfold U
    linarith only [z]
  · rw [not_nonempty_iff_eq_empty.mp n,sum_empty]
    positivity

lemma silkaline_cover {s : ℕ × ℕ} (a : 0 < q) (b : 0 < Y)
    (h : q ≤ carbasineTrit s) (r : SilkalineFits q y s)
    (p : carbasineGain s ≤ 2*X) (d : verelStretch s.1 s.2 ≤ 2*Y) :
    ∃ l ≤ s.1, SilkalineGroup X Y q y l s := by
  rcases s with ⟨t,x⟩
  obtain ⟨i,l,e,u,c,f⟩ := silkaline_odd (x:=x) (t:=t) a h
  subst t
  exact ⟨l,Nat.le_add_left ..,_,silkaline_end u f c r (silkaline_scale b p d),
    Nat.le_add_left ..,by simp⟩

end CollatzConjecture.Ceiling.RecordBandCubes

namespace CollatzConjecture.Ceiling.RecordBandCubes
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma silkaline_decay (q i l : ℕ) (u : i ≤ l) :
    silkalineU q l = silkalineU q i * (1/2)^(l-i) := by
  rw [silkalineU,silkalineU,div_pow,one_pow,div_mul_div_comm,mul_one,
    ← pow_add,Nat.add_sub_of_le u]

lemma silkaline_sum (a : 0 ≤ X) (p : ∀ l ∈ S, silkalineU q l ≤ X) :
    ∑ l ∈ S, silkalineU q l ≤ 2*X := by
  by_cases n : S.Nonempty
  · let i := S.min' n
    have r : i ∈ S := min'_mem S n
    have v (l) (hl : l ∈ S) : i ≤ l := min'_le S _ hl
    have w : Set.InjOn (fun l => l-i) S := by
      intro l hl k hk e
      have hl' := v l hl
      have hk' := v k hk
      change l-i = k-i at e
      omega
    have h (l) (hl : l ∈ S) : l-i ∈ range (S.sup id+1) :=
      mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le l i).trans (le_sup (f:=id) hl)))
    refine le_trans (verel_inject (w:=fun j => X * (1/2)^j) (fun _ => by positivity) h w ?_) ?_
    · intro l hl
      rw [silkaline_decay q i l (v l hl)]
      exact mul_le_mul_of_nonneg_right (p i r) (by positivity)
    rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (verel_geom (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) _) a) ?_
    exact le_of_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp n,sum_empty]
    positivity

theorem silkaline_positive {S : Finset (ℕ × ℕ)} (a : 0 < X) (b : 0 < Y) (k : 0 < q)
    (p : ∀ s ∈ S, s.2 < 2^s.1)
    (e : ∀ s ∈ S, q ≤ carbasineTrit s)
    (f : ∀ s ∈ S, SilkalineFits q y s)
    (h : ∀ s ∈ S, X ≤ carbasineGain s)
    (u : ∀ s ∈ S, carbasineGain s ≤ 2*X)
    (d : ∀ s ∈ S, verelStretch s.1 s.2 ≤ 2*Y) :
    ∑ s ∈ S, 3^q * verelMass s ≤ 12288*X*Y^2 := by
  let L := (range (S.sup Prod.fst + 1)).filter fun l => silkalineU q l ≤ 12*X*Y
  have n (s) (hs : s ∈ S) : ∃ l ∈ L, SilkalineGroup X Y q y l s := by
    obtain ⟨l,g,r⟩ := silkaline_cover k b (e s hs) (f s hs) (u s hs) (d s hs)
    refine ⟨l,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (g.trans (le_sup (f:=Prod.fst) hs))),?_⟩,r⟩
    obtain ⟨m,hm,_⟩ := r
    exact silkaline_cap (y:=y) ⟨m,hm⟩
  have w := verel_union (a:=fun s => 3^q * verelMass s)
    (fun s => mul_nonneg (by positivity) (verel_mass_pos s).le) n
  refine w.trans ?_
  refine le_trans (sum_le_sum (fun l _ => silkaline_group a b
    (fun s hs => p s (mem_filter.mp hs).1) (fun s hs => h s (mem_filter.mp hs).1)
    (fun _ hs => (mem_filter.mp hs).2))) ?_
  rw [← mul_sum]
  have z := silkaline_sum (q:=q) (S:=L) (by positivity : 0 ≤ 12*X*Y)
    (fun _ hx => (mem_filter.mp hx).2)
  exact (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 512*Y)).trans_eq (by ring)

end CollatzConjecture.Ceiling.RecordBandCubes

namespace CollatzConjecture.Ceiling.RecordBandCubes
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma silkaline_zero (b : 1 ≤ Y) (k : 1 ≤ 2*X) :
    32/X ≤ 12288*X*Y^2 := by
  have g : 0 < X := by linarith only [k]
  rw [div_le_iff₀ g]
  have r : 1 ≤ Y^2 := one_le_pow₀ b
  have p := mul_le_mul_of_nonneg_left r (sq_nonneg X)
  have f : 1 ≤ (2*X)^2 := one_le_pow₀ k
  linarith only [p,f]

lemma silkaline_empty {s : ℕ × ℕ} (a : VerelAlive s.1 s.2)
    (b : carbasineTrit s = 0) : s.1 = 0 := by
  have g := a s.1 le_rfl
  change shortcutOddCount s.1 s.2 = 0 at b
  rw [verelGain,b,pow_zero,le_div_iff₀ (by positivity),← mul_pow] at g
  exact Nat.eq_zero_of_not_pos fun p =>
    (one_lt_pow₀ (by norm_num [boltonC] : 1 < boltonC*2) p.ne').not_ge g

lemma silkaline_case {s : ℕ × ℕ} (a : VerelAlive s.1 s.2)
    (h : carbasineGain s ≤ 2*X) : 0 < carbasineTrit s ∨ 1 ≤ 2*X := by
  rcases Nat.eq_zero_or_pos (carbasineTrit s) with b|b
  · right
    change shortcutOddCount s.1 s.2 = 0 at b
    simpa [carbasineGain,verelGain,b,silkaline_empty a b,shortcutOddCount] using h
  · exact Or.inl b

/-- Finite conditional weight for a prescribed string of q ternary digits.
For q=0 the bound here is used only in the band containing the empty word. -/
theorem silkaline_fixed {S : Finset (ℕ × ℕ)} (a : 0 < X) (b : 1 ≤ Y)
    (k : 0 < q ∨ 1 ≤ 2*X)
    (p : ∀ s ∈ S, s.2 < 2^s.1)
    (e : ∀ s ∈ S, q ≤ carbasineTrit s)
    (f : ∀ s ∈ S, SilkalineFits q y s)
    (h : ∀ s ∈ S, X ≤ carbasineGain s)
    (u : ∀ s ∈ S, carbasineGain s ≤ 2*X)
    (d : ∀ s ∈ S, verelStretch s.1 s.2 ≤ 2*Y) :
    ∑ s ∈ S, 3^q * verelMass s ≤ 12288*X*Y^2 := by
  rcases Nat.eq_zero_or_pos q with z|z
  · subst q
    simp only [pow_zero,one_mul]
    refine le_trans ?_ (silkaline_zero b (k.resolve_left (by omega)))
    refine le_trans ?_ (verel_words a (S.sup Prod.fst + 1))
    exact sum_le_sum_of_subset_of_nonneg (fun s hs => verel_mem.mpr
      ⟨Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hs),p s hs,h s hs⟩)
        (fun s _ _ => (verel_mass_pos s).le)
  exact silkaline_positive a (lt_of_lt_of_le zero_lt_one b) z p e f h u d

end CollatzConjecture.Ceiling.RecordBandCubes

namespace CollatzConjecture.Ceiling.RecordBandCubes
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma organzine_increment (a : 0 ≤ X) (b : 0 ≤ Y) (r : n = 1 ∨ n = 2) :
    (X+Y)^(n+1) ≤ ((n:ℝ)+1) * (X * (X+Y)^n) + Y^(n+1) := by
  rcases r with r|r <;> subst n <;> norm_num
  · nlinarith only [sq_nonneg X]
  · nlinarith only [mul_nonneg (sq_nonneg X) a,mul_nonneg (sq_nonneg X) b]

/-- Ordering the first factor in a square or cube. Ties are allowed. -/
lemma organzine_order {α : Type*} (q : α → ℕ) {w : α → ℝ} (p : ∀ s, 0 ≤ w s)
    (r : n = 1 ∨ n = 2) (S : Finset α) :
    (∑ s ∈ S, w s)^(n+1) ≤ ((n:ℝ)+1) *
      ∑ s ∈ S, w s * (∑ z ∈ S.filter (fun z => q s ≤ q z), w z)^n := by
  refine Finset.strongInductionOn S ?_
  · intro S ih
    by_cases v : S.Nonempty
    · obtain ⟨i,u,d⟩ := exists_min_image S q v
      have m := ih (S.erase i) (erase_ssubset u)
      have a : S.filter (fun z => q i ≤ q z) = S :=
        filter_true_of_mem fun z hz => d z hz
      have f : ∑ s ∈ S.erase i, w s *
            (∑ z ∈ (S.erase i).filter (fun z => q s ≤ q z), w z)^n ≤
          ∑ s ∈ S.erase i, w s * (∑ z ∈ S.filter (fun z => q s ≤ q z), w z)^n := by
        refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun z _ => p z) ?_ _) (p s)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset ..))
          fun z _ _ => p z
      have g := m.trans (mul_le_mul_of_nonneg_left f (by positivity))
      have e := organzine_increment (p i)
        (sum_nonneg (s:=S.erase i) (f:=w) fun z _ => p z) r
      rw [add_sum_erase _ _ u] at e
      conv_rhs => rw [← add_sum_erase _ _ u,a,mul_add]
      exact e.trans (add_le_add_right g _)
    · rw [not_nonempty_iff_eq_empty.mp v,sum_empty,sum_empty,zero_pow (by omega),mul_zero]

end CollatzConjecture.Ceiling.RecordBandCubes

namespace CollatzConjecture.Ceiling.RecordBandCubes
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma organzine_equal {s : ℕ × ℕ} (a : CarbasineLegal x s) (b : CarbasineLegal y s) :
    Nat.ModEq (3^carbasineTrit s) x y :=
  Nat.ModEq.cancel_left_of_coprime (verel_coprime ..).symm
    (Nat.ModEq.trans a (Nat.ModEq.symm b))

lemma organzine_fits {s z : ℕ × ℕ} (a : CarbasineLegal x s) (b : CarbasineLegal y s)
    (c : CarbasineLegal y z) (r : carbasineTrit s ≤ carbasineTrit z) :
    SilkalineFits (carbasineTrit s) x z := by
  exact ((organzine_equal a b).mul_left (2^z.1)).trans
    (Nat.ModEq.of_dvd (pow_dvd_pow _ r) c)

noncomputable def organzineSites (U : Finset ℕ) (s : ℕ × ℕ) :=
  U.filter fun y => CarbasineLegal y s

lemma organzine_card {s : ℕ × ℕ} (e : ∀ y ∈ S, y ≤ 2*M) :
    (organzineSites S s).card ≤ 2*M/3^carbasineTrit s + 1 := by
  refine le_trans ?_ (card_range _).le
  refine card_le_card_of_injOn (fun y => y / 3^carbasineTrit s) ?_ ?_
  · intro y h
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (e y (mem_filter.mp h).1)))
  · intro x hx y hy d
    have r := organzine_equal (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have p := Nat.mod_add_div x (3^carbasineTrit s)
    dsimp only at d
    rw [d,(show x%3^carbasineTrit s = y%3^carbasineTrit s from r),Nat.mod_add_div] at p
    exact p.symm

lemma organzine_count {s : ℕ × ℕ} (e : ∀ y ∈ S, y ≤ 2*M)
    (h : 3^carbasineTrit s ≤ M) :
    ((organzineSites S s).card:ℝ) * 3^carbasineTrit s ≤ 3*M := by
  have a := Nat.mul_le_mul_right (3^carbasineTrit s) (organzine_card (s:=s) e)
  rw [add_mul,one_mul] at a
  have b := Nat.div_mul_le_self (2*M) (3^carbasineTrit s)
  have f : (organzineSites S s).card * 3^carbasineTrit s ≤ 3*M := by omega
  exact_mod_cast f

end CollatzConjecture.Ceiling.RecordBandCubes

namespace CollatzConjecture.Ceiling.RecordBandCubes
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


noncomputable def organzineZ (S : Finset (ℕ × ℕ)) (y : ℕ) :=
  ∑ s ∈ S.filter (CarbasineLegal y), carbasineGain s

lemma organzine_nn (S : Finset (ℕ × ℕ)) (y : ℕ) : 0 ≤ organzineZ S y :=
  sum_nonneg fun s _ => (carbasine_pos s).le

noncomputable def organzineTail (S : Finset (ℕ × ℕ)) (U : Finset ℕ) (s : ℕ × ℕ) :=
  S.filter fun z => carbasineTrit s ≤ carbasineTrit z ∧
    ∃ x ∈ organzineSites U s, CarbasineLegal x z

lemma organzine_filter (S : Finset (ℕ × ℕ)) {s : ℕ × ℕ}
    (h : y ∈ organzineSites A s) :
    (S.filter (CarbasineLegal y)).filter (fun z => carbasineTrit s ≤ carbasineTrit z) =
      (organzineTail S A s).filter (CarbasineLegal y) := by
  ext z
  simp only [mem_filter,organzineTail]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c,y,h,b⟩,b⟩,fun ⟨⟨a,c,_⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

lemma organzine_exchange {α : Type*} (S : Finset α) (U : Finset ℕ)
    (P : ℕ → α → Prop) [∀ y, DecidablePred (P y)]
    (w : α → ℝ) (f : α → ℕ → ℝ) :
    (∑ y ∈ U, ∑ s ∈ S.filter (P y), w s * f s y) =
      ∑ s ∈ S, w s * ∑ y ∈ U.filter (fun y => P y s), f s y := by
  simp only [mul_sum,sum_filter,mul_ite,mul_zero]
  rw [sum_comm]

lemma organzine_lift (S : Finset (ℕ × ℕ)) (U : Finset ℕ) (r : n = 1 ∨ n = 2) :
    ∑ y ∈ U, (organzineZ S y)^(n+1) ≤ ((n:ℝ)+1) *
      ∑ s ∈ S, carbasineGain s * ∑ y ∈ organzineSites U s,
        (organzineZ (organzineTail S U s) y)^n := by
  unfold organzineSites
  have v := organzine_exchange S U CarbasineLegal carbasineGain
    (fun s y => (organzineZ (organzineTail S U s) y)^n)
  rw [← v,mul_sum]
  refine sum_le_sum fun y hy => ?_
  refine le_trans (organzine_order carbasineTrit (fun s => (carbasine_pos s).le)
    r (S.filter (CarbasineLegal y))) ?_
  refine le_of_eq (congrArg (fun z : ℝ => ((n:ℝ)+1)*z) ?_)
  refine sum_congr rfl fun s hs => ?_
  rw [organzine_filter S (mem_filter.mpr ⟨hy,(mem_filter.mp hs).2⟩)]
  rfl

end CollatzConjecture.Ceiling.RecordBandCubes

namespace CollatzConjecture.Ceiling.RecordBandCubes
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


def OrganzineBand (M : ℕ) (X Y : ℝ) (s : ℕ × ℕ) :=
  s ∈ carbasineWords M ∧ X ≤ carbasineGain s ∧ carbasineGain s ≤ 2*X ∧
    Y ≤ verelStretch s.1 s.2 ∧ verelStretch s.1 s.2 ≤ 2*Y

lemma organzine_price {S : Finset (ℕ × ℕ)} (a : 0 < X) (b : 1 ≤ Y)
    (w : ∀ s ∈ S, OrganzineBand M X Y s) :
    ∑ s ∈ S, verelMass s ≤ verelB/(X*Y^8) :=
  verel_bound a (lt_of_lt_of_le zero_lt_one b)
    (fun s hs => (carbasine_mem.mp (w s hs).1).1)
    (fun s hs => (carbasine_mem.mp (w s hs).1).2.1)
    (fun s hs => (w s hs).2.1) (fun s hs => (w s hs).2.2.2.1)

lemma organzine_cond {S : Finset (ℕ × ℕ)} (a : 0 < X) (b : 1 ≤ Y)
    (w : ∀ s ∈ S, OrganzineBand M X Y s)
    {s : ℕ × ℕ} (u : s ∈ S) (U : Finset ℕ) :
    3^carbasineTrit s * ∑ z ∈ organzineTail S U s, verelMass z ≤ 12288*X*Y^2 := by
  by_cases n : (organzineSites U s).Nonempty
  · obtain ⟨x,hx⟩ := n
    have d (z) (hz : z ∈ organzineTail S U s) := w z (mem_filter.mp hz).1
    rw [mul_sum]
    refine silkaline_fixed (y:=x) a b
      (silkaline_case (carbasine_mem.mp (w s u).1).2.1 (w s u).2.2.1)
      (fun z hz => (carbasine_mem.mp (d z hz).1).1)
      (fun _ hz => (mem_filter.mp hz).2.1) ?_
      (fun z hz => (d z hz).2.1) (fun z hz => (d z hz).2.2.1)
      (fun z hz => (d z hz).2.2.2.2)
    intro z hz
    obtain ⟨_,r,y,hy,g⟩ := mem_filter.mp hz
    exact organzine_fits (mem_filter.mp hx).2 (mem_filter.mp hy).2 g r
  · have e : organzineTail S U s = ∅ := by
      ext z
      simp [organzineTail,not_nonempty_iff_eq_empty.mp n]
    rw [e,sum_empty,mul_zero]
    positivity

lemma organzine_first {S : Finset (ℕ × ℕ)}
    (e : ∀ y ∈ A, y ≤ 2*M) (w : ∀ s ∈ S, s ∈ carbasineWords M) :
    ∑ y ∈ A, organzineZ S y ≤ 3*M*∑ s ∈ S, verelMass s := by
  have g := organzine_exchange S A CarbasineLegal carbasineGain (fun _ _ => (1:ℝ))
  simp only [mul_one,sum_const,nsmul_eq_mul] at g
  unfold organzineZ
  rw [g,mul_sum]
  refine sum_le_sum fun s hs => ?_
  have h := organzine_count e (carbasine_mem.mp (w s hs)).2.2
  rw [carbasine_mass,mul_comm _ (_:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (verel_mass_pos s).le

end CollatzConjecture.Ceiling.RecordBandCubes

namespace CollatzConjecture.Ceiling.RecordBandCubes
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant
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


lemma organzine_raise {S : Finset (ℕ × ℕ)} (a : 0 < X) (b : 1 ≤ Y)
    (w : ∀ s ∈ S, OrganzineBand M X Y s) (e : ∀ y ∈ A, y ≤ 2*M)
    (r : n = 1 ∨ n = 2) (c : 0 ≤ C)
    (h : ∀ (T : Finset (ℕ × ℕ)) (U : Finset ℕ),
      (∀ s ∈ T, OrganzineBand M X Y s) → (∀ y ∈ U, y ≤ 2*M) →
      ∑ y ∈ U, (organzineZ T y)^n ≤ C*∑ s ∈ T, verelMass s) :
    ∑ y ∈ A, (organzineZ S y)^(n+1) ≤
      ((n:ℝ)+1)*(C*(12288*X*Y^2))*∑ s ∈ S, verelMass s := by
  refine le_trans (organzine_lift S A r) ?_
  rw [mul_assoc ((n:ℝ)+1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  have t := h (organzineTail S A s) (organzineSites A s)
    (fun z hz => w z (mem_filter.mp hz).1) (fun y hy => e y (mem_filter.mp hy).1)
  refine le_trans (mul_le_mul_of_nonneg_left t (carbasine_pos s).le) ?_
  have v := mul_le_mul_of_nonneg_left (organzine_cond a b w hs A)
    (mul_nonneg c (verel_mass_pos s).le)
  rw [carbasine_mass]
  linarith only [v]

lemma organzine_second {S : Finset (ℕ × ℕ)} (a : 0 < X) (b : 1 ≤ Y)
    (w : ∀ s ∈ S, OrganzineBand M X Y s) (e : ∀ y ∈ A, y ≤ 2*M) :
    ∑ y ∈ A, (organzineZ S y)^2 ≤
      2*(3*M*(12288*X*Y^2))*∑ s ∈ S, verelMass s := by
  have v := organzine_raise a b w e (n:=1) (Or.inl rfl) (by positivity : 0 ≤ (3:ℝ)*M)
    (fun T U u r => by
      simpa only [pow_one] using organzine_first (S:=T) (A:=U) r (fun s hs => (u s hs).1))
  norm_num at v
  exact v

noncomputable def organzineB : ℝ := 18*12288^2*verelB

lemma organzine_pos : 0 < organzineB := by
  unfold organzineB
  have := verel_bpos
  positivity

/-- Finite cube estimate for a single band of record gains and displacements. -/
theorem organzine_cube {S : Finset (ℕ × ℕ)} (a : 0 < X) (b : 1 ≤ Y)
    (w : ∀ s ∈ S, OrganzineBand M X Y s) (e : ∀ y ∈ A, y ≤ 2*M) :
    ∑ y ∈ A, (organzineZ S y)^3 ≤ organzineB*M*X/Y^4 := by
  have v := organzine_raise a b w e (n:=2) (Or.inr rfl)
    (by positivity : 0 ≤ 2*(3*M*(12288*X*Y^2)))
    (fun _ _ u r => organzine_second a b u r)
  refine v.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (organzine_price a b w) (by positivity)) ?_
  unfold organzineB
  have f : 0 < Y := lt_of_lt_of_le zero_lt_one b
  exact le_of_eq (by norm_num; field_simp; ring)

end CollatzConjecture.Ceiling.RecordBandCubes
