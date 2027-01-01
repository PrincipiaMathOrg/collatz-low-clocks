import Collatz.Community.Ledger.RecordBandCubes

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
Every high list before a low hit. One exceptional set suffices for all heights and all target sets. The square-root cost counts all distinct sites reached per start. Based on the finite record bands in RecordBandCubes and the shared set of good starts in FiniteRecordMajorant. The proofs use no limiting trit distribution.
-/

namespace CollatzConjecture.Ceiling.SquareRootHighLists
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes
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


noncomputable def calamancoLoad (S : Finset (ℕ × ℕ)) (A : Finset ℕ) :=
  ∑ y ∈ A, organzineZ S y

lemma calamanco_split (S : Finset (ℕ × ℕ)) (A : Finset ℕ) (P : ℕ × ℕ → Prop)
    [DecidablePred P] :
    calamancoLoad S A = calamancoLoad (S.filter P) A +
      calamancoLoad (S.filter fun s => ¬ P s) A := by
  unfold calamancoLoad
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold organzineZ
  rw [filter_comm P,filter_comm (fun s => ¬P s),sum_filter_add_sum_filter_not]

lemma calamanco_pay (a : 0 ≤ X) (p : 0 < Z) : X ≤ Z + X^3/Z^2 := by
  rcases le_total X Z with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left p.le)
    rw [le_div_iff₀ (by positivity),pow_succ' X 2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le h _) a

lemma calamanco_band {S : Finset (ℕ × ℕ)} (a : 0 < X) (b : 1 ≤ Y)
    (w : ∀ s ∈ S, OrganzineBand M X Y s) (e : ∀ y ∈ A, y ≤ 2*M) (p : 0 < Z) :
    calamancoLoad S A ≤ A.card*Z + organzineB*M*X/Y^4/Z^2 := by
  refine le_trans (sum_le_sum (s:=A) fun y _ => calamanco_pay (organzine_nn S y) p) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div]
  exact add_le_add_right (div_le_div_of_nonneg_right (organzine_cube a b w e)
    (by positivity)) _

lemma calamanco_cover {α : Type*} (S : Finset α) (f : α → ℝ) :
    ∃ n : ℕ, ∀ s ∈ S, f s ≤ 2^n := by
  refine Eventually.exists ((eventually_all_finset S).mpr ?_ : ∀ᶠ n : ℕ in atTop,
    ∀ s ∈ S, f s ≤ 2^n)
  intro s _
  obtain ⟨i,h⟩ := pow_unbounded_of_one_lt (f s) (by norm_num : (1:ℝ) < 2)
  exact (eventually_ge_atTop i).mono fun _ hi =>
    h.le.trans (pow_le_pow_right₀ (by norm_num) hi)

end CollatzConjecture.Ceiling.SquareRootHighLists

namespace CollatzConjecture.Ceiling.SquareRootHighLists
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes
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


lemma calamanco_stretch_step {m Q : ℝ} (a : 0 ≤ Q) (b : 0 < Y) (p : 0 < Z) :
    m*Z + Q/Y^4/Z^2 + (2*m*(Z/2)+2*Q/(2*Y)^4/(Z/2)^2) ≤
      2*m*Z + 2*Q/Y^4/Z^2 := by
  field_simp
  linarith only [a]

lemma calamanco_stretch {S : Finset (ℕ × ℕ)} (a : 0 < X) (b : 1 ≤ Y)
    (w : ∀ s ∈ S, s ∈ carbasineWords M)
    (l : ∀ s ∈ S, X ≤ carbasineGain s) (u : ∀ s ∈ S, carbasineGain s ≤ 2*X)
    (d : ∀ s ∈ S, Y ≤ verelStretch s.1 s.2)
    (r : ∀ s ∈ S, verelStretch s.1 s.2 ≤ 2^n*Y)
    (e : ∀ y ∈ A, y ≤ 2*M) (p : 0 < Z) :
    calamancoLoad S A ≤ 2*A.card*Z + 2*(organzineB*M*X)/Y^4/Z^2 := by
  have v := organzine_pos
  induction n generalizing S Y Z with
  | zero =>
    have f (s) (hs : s ∈ S) : OrganzineBand M X Y s := by
      have g := r s hs
      rw [pow_zero,one_mul] at g
      exact ⟨w s hs,l s hs,u s hs,d s hs,by linarith only [g,b]⟩
    refine le_trans (calamanco_band a b f e p) ?_
    have q : 0 ≤ organzineB*M*X/Y^4/Z^2 := by positivity
    have k : 0 ≤ (A.card:ℝ)*Z := by positivity
    rw [mul_div_assoc 2 _ (Y^4),mul_div_assoc 2 _ (Z^2)]
    linarith only [q,k]
  | succ n ih =>
    let P (s : ℕ × ℕ) := verelStretch s.1 s.2 ≤ 2*Y
    have h (s) (hs : s ∈ S.filter P) : OrganzineBand M X Y s := by
      obtain ⟨k,g⟩ := mem_filter.mp hs
      exact ⟨w s k,l s k,u s k,d s k,g⟩
    let V := S.filter fun s => ¬P s
    have m (s) (hs : s ∈ V) := (mem_filter.mp hs).1
    have q (s) (hs : s ∈ V) : 2*Y ≤ verelStretch s.1 s.2 :=
      le_of_not_ge (mem_filter.mp hs).2
    have t (s) (hs : s ∈ V) : verelStretch s.1 s.2 ≤ 2^n*(2*Y) := by
      rw [← mul_assoc,← pow_succ]
      exact r s (m s hs)
    have f := ih (S:=V) (Y:=2*Y) (Z:=Z/2) (by linarith only [b])
      (fun s hs => w s (m s hs)) (fun s hs => l s (m s hs)) (fun s hs => u s (m s hs))
      q t (by positivity)
    rw [calamanco_split S A P]
    exact (add_le_add (calamanco_band a b h e p) f).trans
      (calamanco_stretch_step (by positivity) (by linarith only [b]) p)

theorem calamanco_gain {S : Finset (ℕ × ℕ)} (a : 0 < X)
    (w : ∀ s ∈ S, s ∈ carbasineWords M)
    (l : ∀ s ∈ S, X ≤ carbasineGain s) (u : ∀ s ∈ S, carbasineGain s ≤ 2*X)
    (e : ∀ y ∈ A, y ≤ 2*M) (p : 0 < Z) :
    calamancoLoad S A ≤ 2*A.card*Z + 2*(organzineB*M*X)/Z^2 := by
  obtain ⟨n,d⟩ := calamanco_cover S fun s => verelStretch s.1 s.2
  simpa only [one_pow,div_one] using calamanco_stretch (Y:=1) (n:=n) a le_rfl w l u
    (fun s _ => verel_stretch_one ..) (fun s hs => by rw [mul_one]; exact d s hs) e p

end CollatzConjecture.Ceiling.SquareRootHighLists

namespace CollatzConjecture.Ceiling.SquareRootHighLists
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes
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


lemma calamanco_low_step (m Q X Z : ℝ) :
    2*m*Z + 2*(Q*(X/2))/Z^2 + (8*m*(3/4*Z)+9*(Q*(X/2))/(3/4*Z)^2) =
      8*m*Z + 9*(Q*X)/Z^2 := by
  simp only [mul_pow,div_pow,div_div_eq_mul_div,div_mul_eq_div_div]
  ring

lemma calamanco_low {S : Finset (ℕ × ℕ)} (a : 0 < X)
    (w : ∀ s ∈ S, s ∈ carbasineWords M)
    (u : ∀ s ∈ S, carbasineGain s ≤ X)
    (r : ∀ s ∈ S, X ≤ 2^n*carbasineGain s)
    (e : ∀ y ∈ A, y ≤ 2*M) (p : 0 < Z) :
    calamancoLoad S A ≤ 8*A.card*Z + 9*(organzineB*M*X)/Z^2 := by
  have v := organzine_pos
  induction n generalizing S X Z with
  | zero =>
    have l (s) (hs : s ∈ S) : X ≤ carbasineGain s := by
      simpa only [pow_zero,one_mul] using r s hs
    have d := calamanco_gain a w l (fun s hs => (u s hs).trans
      (by linarith only [a] : X ≤ 2*X)) e p
    have q : 0 ≤ organzineB*M*X/Z^2 := by positivity
    have k : 0 ≤ (A.card:ℝ)*Z := by positivity
    rw [mul_div_assoc 2 _ (Z^2)] at d
    rw [mul_div_assoc 9 _ (Z^2)]
    linarith only [d,q,k]
  | succ n ih =>
    let P (s : ℕ × ℕ) := X/2 ≤ carbasineGain s
    let V := S.filter fun s => ¬P s
    have m (s) (hs : s ∈ V) := (mem_filter.mp hs).1
    have g (s) (hs : s ∈ V) : carbasineGain s ≤ X/2 :=
      le_of_not_ge (mem_filter.mp hs).2
    have t (s) (hs : s ∈ V) : X/2 ≤ 2^n * carbasineGain s := by
      have j := r s (m s hs)
      rw [pow_succ] at j
      linarith only [j]
    have f := ih (S:=V) (X:=X/2) (Z:=3/4*Z) (by positivity)
      (fun s hs => w s (m s hs)) g t (by positivity)
    have h := calamanco_gain (X:=X/2) (S:=S.filter P) (by positivity)
      (fun s hs => w s (mem_filter.mp hs).1) (fun _ hs => (mem_filter.mp hs).2)
      (fun s hs => by rw [show 2*(X/2)=X by ring]
                      exact u s (mem_filter.mp hs).1) e p
    rw [calamanco_split S A P]
    exact (add_le_add h f).trans_eq (calamanco_low_step ..)

lemma calamanco_below {S : Finset (ℕ × ℕ)} (a : 0 < X)
    (w : ∀ s ∈ S, s ∈ carbasineWords M)
    (u : ∀ s ∈ S, carbasineGain s ≤ X)
    (e : ∀ y ∈ A, y ≤ 2*M) (p : 0 < Z) :
    calamancoLoad S A ≤ 8*A.card*Z + 9*(organzineB*M*X)/Z^2 := by
  obtain ⟨n,d⟩ := calamanco_cover S fun s => X/carbasineGain s
  exact calamanco_low (n:=n) a w u
    (fun s hs => (div_le_iff₀ (carbasine_pos s)).mp (d s hs)) e p

end CollatzConjecture.Ceiling.SquareRootHighLists

namespace CollatzConjecture.Ceiling.SquareRootHighLists
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes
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


lemma calamanco_high {S : Finset (ℕ × ℕ)} (a : 0 < X)
    (w : ∀ s ∈ S, s ∈ carbasineWords M)
    (u : ∀ s ∈ S, X ≤ carbasineGain s)
    (e : ∀ y ∈ A, y ≤ 2*M) :
    calamancoLoad S A ≤ 96*M/X := by
  refine le_trans (organzine_first e w) ?_
  have h : ∑ s ∈ S, verelMass s ≤ 32/X := by
    refine le_trans ?_ (verel_words a (S.sup Prod.fst + 1))
    exact sum_le_sum_of_subset_of_nonneg (fun s hs => verel_mem.mpr
      ⟨Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hs),(carbasine_mem.mp (w s hs)).1,u s hs⟩)
        (fun s _ _ => (verel_mass_pos s).le)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (3:ℝ)*M)).trans_eq (by ring)

theorem calamanco_cut (a : 0 < X) (e : ∀ y ∈ A, y ≤ 2*M) :
    ∑ y ∈ A, carbasineSum M y ≤ 8*A.card*X + (96+9*organzineB)*M/X := by
  let S := carbasineWords M
  let P (s : ℕ × ℕ) := carbasineGain s ≤ X
  change calamancoLoad S A ≤ _
  rw [calamanco_split S A P]
  have v := calamanco_below a (S:=S.filter P) (fun _ hs => (mem_filter.mp hs).1)
    (fun _ hs => (mem_filter.mp hs).2) e a
  have w := calamanco_high a (S:=S.filter fun s => ¬P s)
    (fun _ hs => (mem_filter.mp hs).1) (fun _ hs => le_of_not_ge (mem_filter.mp hs).2) e
  exact (add_le_add v w).trans_eq (by field_simp; ring)

noncomputable def calamancoB : ℝ := 104+9*organzineB

lemma calamanco_pos : 0 < calamancoB := by
  have := organzine_pos
  unfold calamancoB
  positivity

lemma calamanco_tune (a : 0 < X) (b : 0 < Y) :
    8*X*(Real.sqrt (X*Y)/X)+(96+9*organzineB)*Y/(Real.sqrt (X*Y)/X) =
      calamancoB*Real.sqrt (X*Y) := by
  have p := Real.sqrt_pos.mpr (mul_pos a b)
  rw [calamancoB]
  field_simp
  rw [Real.sq_sqrt (mul_pos a b).le]
  ring

/-- Select any m sites in the box through 2M, with all legal records up to 3^q ≤ M. -/
theorem calamanco_square (e : ∀ y ∈ A, y ≤ 2*M) :
    ∑ y ∈ A, carbasineSum M y ≤ calamancoB*Real.sqrt (A.card*M) := by
  rcases Nat.eq_zero_or_pos M with h|h
  · have g : carbasineWords M = ∅ := by
      ext s
      simp only [carbasine_mem,notMem_empty,iff_false]
      exact fun q => (not_le_of_gt (by rw [h]; positivity : M < 3^carbasineTrit s)) q.2.2
    subst M
    simp [carbasineSum,carbasineSupport,g]
  rcases Nat.eq_zero_or_pos A.card with q|q
  · simp [card_eq_zero.mp q]
  have a : 0 < (A.card:ℝ) := by exact_mod_cast q
  have b : 0 < (M:ℝ) := by exact_mod_cast h
  exact (calamanco_cut (by positivity) e).trans_eq (calamanco_tune a b)

end CollatzConjecture.Ceiling.SquareRootHighLists

namespace CollatzConjecture.Ceiling.SquareRootHighLists
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes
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


noncomputable def calamancoVisits (N H : ℕ) (A : Finset ℕ) :=
  ∑ y ∈ A, ((carbasineVisits N H y).card:ℝ)

lemma calamanco_mul (b : 0 < Y) :
    Real.sqrt (X/Y)*Y = Real.sqrt (X*Y) := by
  calc
    _ = Real.sqrt (X/Y) * Real.sqrt (Y^2) := by rw [Real.sqrt_sq b.le]
    _ = Real.sqrt (X/Y*Y^2) := (Real.sqrt_mul' _ (sq_nonneg _)).symm
    _ = _ := by congr 1; field_simp

theorem calamanco_octave :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H K : ℕ} {A : Finset ℕ}, 0 < K →
    (∀ y ∈ A, K ≤ y ∧ y ≤ 2*K) →
    calamancoVisits N H A ≤ B*N * Real.sqrt (A.card/(K:ℝ)) := by
  obtain ⟨B,b,r⟩ := carbasine_visit
  refine ⟨B*calamancoB,mul_pos b calamanco_pos,?_⟩
  intro N H K A g h
  have v : 0 < (K:ℝ) := by exact_mod_cast g
  apply le_of_mul_le_mul_right _ v
  have w (y) (hy : y ∈ A) :
      ((carbasineVisits N H y).card:ℝ) * K ≤ B*N*carbasineSum K y :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h y hy).1) (by positivity))
      (r (h y hy).2)
  rw [calamancoVisits,sum_mul,mul_assoc _ (Real.sqrt _),calamanco_mul v]
  refine le_trans (sum_le_sum w) ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (calamanco_square (fun y hy => (h y hy).2))
    (by positivity : 0 ≤ B*N)).trans_eq (by ring)

lemma calamanco_tail (a : 0 ≤ X) (p : 0 < Y) :
    Real.sqrt (X/(2*Y)) ≤ (3/4)*Real.sqrt (X/Y) := by
  have q := Real.sq_sqrt (div_nonneg a p.le)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,q]
  field_simp
  linarith only [a]

lemma calamanco_filter (p : A ⊆ S) (K : ℕ) :
    Real.sqrt (A.card/(K:ℝ)) ≤ Real.sqrt (S.card/(K:ℝ)) :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card p)) (by positivity))

end CollatzConjecture.Ceiling.SquareRootHighLists

namespace CollatzConjecture.Ceiling.SquareRootHighLists
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes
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


lemma calamanco_finite (b : 0 < B)
    (r : ∀ {N H K : ℕ} {A : Finset ℕ}, 0 < K →
    (∀ y ∈ A, K ≤ y ∧ y ≤ 2*K) →
    calamancoVisits N H A ≤ B*N * Real.sqrt (A.card/(K:ℝ)))
    (g : 0 < K) (l : ∀ y ∈ A, K ≤ y) (u : ∀ y ∈ A, y ≤ 2^n*K) :
    calamancoVisits N H A ≤ 4*B*N * Real.sqrt (A.card/(K:ℝ)) := by
  induction n generalizing A K with
  | zero =>
    have f (y) (hy : y ∈ A) : K ≤ y ∧ y ≤ 2*K := by
      have t := u y hy
      rw [pow_zero,one_mul] at t
      exact ⟨l y hy,by omega⟩
    exact le_trans (r g f) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [b]) (by positivity)) (by positivity))
  | succ n ih =>
    let P (y : ℕ) := y ≤ 2*K
    let V := A.filter fun y => ¬P y
    have m (y) (hy : y ∈ V) := (mem_filter.mp hy).1
    have p (y) (hy : y ∈ V) : 2*K ≤ y := le_of_not_ge (mem_filter.mp hy).2
    have d (y) (hy : y ∈ V) : y ≤ 2^n*(2*K) := by
      rw [← mul_assoc,← pow_succ]
      exact u y (m y hy)
    have v := ih (by positivity : 0 < 2*K) p d
    have w := r (N:=N) (H:=H) (A:=A.filter P) g
      (fun y hy => ⟨l y (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
    have a := w.trans (mul_le_mul_of_nonneg_left
      (calamanco_filter (filter_subset P A) K) (by positivity))
    have z := v.trans (mul_le_mul_of_nonneg_left
      (calamanco_filter (filter_subset _ A) (2*K)) (by positivity))
    rw [Nat.cast_mul,Nat.cast_ofNat] at z
    have j := z.trans (mul_le_mul_of_nonneg_left
      (calamanco_tail (by positivity) (by positivity)) (by positivity))
    have t : calamancoVisits N H A = calamancoVisits N H (A.filter P) + calamancoVisits N H V := by
      unfold calamancoVisits V
      exact (sum_filter_add_sum_filter_not A P _).symm
    rw [t]
    exact (add_le_add a j).trans_eq (by ring)

/-- Sum of the surviving counts on an arbitrary high list.
There is no bound on its largest member or on the dates of the visits. -/
theorem calamanco_lists :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H K : ℕ} {A : Finset ℕ}, 0 < K →
      (∀ y ∈ A, K ≤ y) →
      calamancoVisits N H A ≤ B*N * Real.sqrt (A.card/(K:ℝ)) := by
  obtain ⟨B,b,r⟩ := calamanco_octave
  refine ⟨4*B,by positivity,?_⟩
  intro N H K A g l
  obtain ⟨n,d⟩ := calamanco_cover A fun y => (y:ℝ)
  refine calamanco_finite (n:=n) b r g l ?_
  intro y hy
  have p : y ≤ 2^n := by exact_mod_cast d y hy
  exact p.trans (Nat.le_mul_of_pos_right _ g)

lemma calamanco_count (q : S ⊆ carbasineGood N H)
    (v : ∀ x ∈ S, ∃ y ∈ A, CarbasineHit H y x) :
    (S.card:ℝ) ≤ calamancoVisits N H A := by
  have f := verel_union (a:=fun _ => (1:ℝ)) (fun _ => by norm_num) v
  simp only [sum_const,nsmul_eq_mul,mul_one] at f
  refine le_trans f (sum_le_sum fun y _ => ?_)
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ q))

end CollatzConjecture.Ceiling.SquareRootHighLists

namespace CollatzConjecture.Ceiling.SquareRootHighLists
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes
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


def CalamancoHit (H y x : ℕ) :=
  ∃ t, collatzStep^[t] x = y ∧ ∀ i ≤ t, H < collatzStep^[i] x

noncomputable def calamancoOrd (N H y : ℕ) :=
  (carbasineGood N H).filter (CalamancoHit H y)

lemma calamanco_next (q : CarbasineHit H y (shortcutStep x)) (h : H < x) :
    CarbasineHit H y x := by
  obtain ⟨t,a,b⟩ := q
  refine ⟨t+1,by rwa [Function.iterate_succ_apply],?_⟩
  intro i hi
  cases i with
  | zero => exact h
  | succ i =>
    rw [Function.iterate_succ_apply]
    exact b _ (by omega)

lemma calamanco_move (m : collatzStep^[t] x = y)
    (w : ∀ i ≤ t, H < collatzStep^[i] x) :
    CarbasineHit H y x ∨ ∃ u, y = 3*u+1 ∧ CarbasineHit H u x := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    have h : H < x := w 0 (Nat.zero_le _)
    by_cases q : x = y
    · exact Or.inl ⟨0,q,fun i hi => by rw [show i = 0 by omega];exact h⟩
    have d : 0 < t := by
      by_contra! p
      rw [show t = 0 by omega] at m
      exact q m
    by_cases p : y = 3*x+1
    · exact Or.inr ⟨x,p,0,rfl,fun i hi => by rw [show i = 0 by omega];exact h⟩
    have r : ∃ n, 0 < n ∧ n ≤ t ∧ T x = collatzStep^[n] x := by
      rcases Nat.even_or_odd x with ⟨v,rfl⟩|o
      · exact ⟨1,by decide,d,by rw [← two_mul,T_even];simp [collatzStep]⟩
      have j : collatzStep x = 3*x+1 := by
        rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
      have l : 2 ≤ t := by
        by_contra! z
        rw [show t = 1 by omega,Function.iterate_one,j] at m
        exact p m.symm
      refine ⟨2,by decide,l,?_⟩
      change T x = collatzStep (collatzStep x)
      rw [j,← T_odd o]
      simp [collatzStep]
    obtain ⟨n,u,l,f⟩ := r
    have a : collatzStep^[t-n] (T x) = y := by
      rwa [f,← Function.iterate_add_apply,Nat.sub_add_cancel l]
    have b (i) (v : i ≤ t-n) : H < collatzStep^[i] (T x) := by
      rw [f,← Function.iterate_add_apply]
      exact w _ (by omega)
    rcases ih (t-n) (by omega) a b with k|⟨z,e,k⟩
    · exact Or.inl (calamanco_next k h)
    · exact Or.inr ⟨z,e,calamanco_next k h⟩

noncomputable def calamancoSources (A : Finset ℕ) :=
  (A.filter fun y => y = 3*((y-1)/3)+1).image fun y => (y-1)/3

lemma calamanco_sources (y u : ℕ) (p : y ∈ A) (q : y = 3*u+1) :
    u ∈ calamancoSources A := by
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨p,by omega⟩,by omega⟩

end CollatzConjecture.Ceiling.SquareRootHighLists

namespace CollatzConjecture.Ceiling.SquareRootHighLists
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes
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


lemma calamanco_source_mem (p : u ∈ calamancoSources A) : 3*u+1 ∈ A := by
  obtain ⟨y,h,rfl⟩ := mem_image.mp p
  obtain ⟨m,e⟩ := mem_filter.mp h
  exact e ▸ m

lemma calamanco_source_card (A : Finset ℕ) : (calamancoSources A).card ≤ A.card :=
  card_image_le.trans (card_filter_le ..)

lemma calamanco_peak (N H : ℕ) (h : y ∈ A) :
    ((calamancoOrd N H y).card:ℝ) ≤ ((carbasineVisits N H y).card:ℝ) +
    ∑ u ∈ (calamancoSources A).filter (fun u => y = 3*u+1),
      ((carbasineVisits N H u).card:ℝ) := by
  let U := (calamancoSources A).filter fun u => y = 3*u+1
  let V := carbasineVisits N H
  have p : calamancoOrd N H y ⊆ V y ∪ U.biUnion V := by
    intro x hx
    obtain ⟨g,t,m,w⟩ := mem_filter.mp hx
    rcases calamanco_move m w with a|⟨u,b,a⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨g,a⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨u,mem_filter.mpr ⟨calamanco_sources y u h b,b⟩,mem_filter.mpr ⟨g,a⟩⟩)
  have f : (calamancoOrd N H y).card ≤ (V y).card + ∑ u ∈ U, (V u).card :=
    (card_le_card p).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_biUnion_le _))
  exact_mod_cast f

lemma calamanco_ordinary (N H : ℕ) (A : Finset ℕ) :
    ∑ y ∈ A, ((calamancoOrd N H y).card:ℝ) ≤
    calamancoVisits N H A + calamancoVisits N H (calamancoSources A) := by
  refine le_trans (sum_le_sum (fun y hy => calamanco_peak N H hy)) ?_
  rw [sum_add_distrib]
  refine add_le_add_right ?_ _
  simp only [sum_filter]
  rw [sum_comm]
  unfold calamancoVisits
  refine sum_le_sum fun u hu => ?_
  simp [calamanco_source_mem hu]

lemma calamanco_change (g : 0 < K) (m : A.card ≤ S.card) :
    Real.sqrt (A.card/(((K+2)/3:ℕ):ℝ)) ≤ 2*Real.sqrt (S.card/(K:ℝ)) := by
  let L := (K+2)/3
  have a : 0 < L := by unfold L; omega
  have b : 0 < (L:ℝ) := by exact_mod_cast a
  change Real.sqrt (A.card/(L:ℝ)) ≤ _
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have l : (K:ℝ) ≤ 4*L := by exact_mod_cast (show K ≤ 4*L by unfold L; omega)
  have t := mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr m) l (by positivity) (by positivity)
  field_simp
  linarith only [t]

end CollatzConjecture.Ceiling.SquareRootHighLists

namespace CollatzConjecture.Ceiling.SquareRootHighLists
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes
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


/-- The expected number of distinct listed sites met before the floor on good paths. -/
theorem calamanco_scores :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H K : ℕ} {A : Finset ℕ}, 0 < K →
    (∀ y ∈ A, K < y) →
    ∑ y ∈ A, ((calamancoOrd N H y).card:ℝ) ≤ B*N * Real.sqrt (A.card/(K:ℝ)) := by
  obtain ⟨B,b,r⟩ := calamanco_lists
  refine ⟨3*B,by positivity,?_⟩
  intro N H K A g h
  have v := r (N:=N) (H:=H) (A:=A) g (fun y hy => (h y hy).le)
  have f (u) (hu : u ∈ calamancoSources A) : (K+2)/3 ≤ u := by
    have := h _ (calamanco_source_mem hu)
    omega
  have u := r (N:=N) (H:=H) (by omega : 0 < (K+2)/3) f
  have t := u.trans (mul_le_mul_of_nonneg_left
    (calamanco_change g (calamanco_source_card A)) (by positivity))
  exact (calamanco_ordinary N H A).trans ((add_le_add v t).trans_eq (by ring))

/-- The exceptional set is the same for all K and A, with no upper bound on the sites. -/
theorem calamanco_common :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H n : ℕ}, 2^(20*n) ≤ H →
      ∃ E : Finset ℕ, E ⊆ Icc 1 N ∧ (E.card:ℝ) ≤ B*N/2^n ∧
        ∀ {K : ℕ} {A : Finset ℕ}, 0 < K → (∀ y ∈ A, K < y) →
          ∑ y ∈ A, (((Icc 1 N \ E).filter (CalamancoHit H y)).card:ℝ) ≤
            B*N * Real.sqrt (A.card/(K:ℝ)) := by
  obtain ⟨D,a,h⟩ := carbasine_bad
  obtain ⟨F,b,r⟩ := calamanco_scores
  refine ⟨D+F,by positivity,?_⟩
  intro N H n p
  refine ⟨carbasineBad H N,filter_subset ..,le_trans (h p) ?_,?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right b.le) (by positivity)) (by positivity)
  intro K A g v
  exact le_trans (r g v) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left a.le) (by positivity)) (by positivity))

/-- All starts are charged for at most one hit, even on an exceptional path. -/
theorem calamanco_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H K n : ℕ} {A S : Finset ℕ},
      2^(20*n) ≤ H → 0 < K → (∀ y ∈ A, K < y) →
      S ⊆ Icc 1 N → (∀ x ∈ S, ∃ y ∈ A, CalamancoHit H y x) →
      (S.card:ℝ) ≤ B*N*(1/(2:ℝ)^n + Real.sqrt (A.card/(K:ℝ))) := by
  obtain ⟨B,b,r⟩ := calamanco_common
  refine ⟨B,b,?_⟩
  intro N H K n A S p g v q h
  obtain ⟨E,_,e,m⟩ := r (N:=N) p
  have t : S ⊆ E ∪ A.biUnion (fun y => (Icc 1 N \ E).filter (CalamancoHit H y)) := by
    intro x hx
    by_cases u : x ∈ E
    · exact mem_union_left _ u
    obtain ⟨y,hy,k⟩ := h x hx
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨y,hy,mem_filter.mpr ⟨mem_sdiff.mpr ⟨q hx,u⟩,k⟩⟩)
  have j := (card_le_card t).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have w := Nat.cast_le (α:=ℝ) |>.mpr j
  rw [Nat.cast_add,Nat.cast_sum] at w
  exact w.trans ((add_le_add e (m g v)).trans_eq (by ring))

end CollatzConjecture.Ceiling.SquareRootHighLists

namespace CollatzConjecture.Ceiling.SquareRootHighLists
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes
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


lemma calamanco_real (p : 0 < H) (h : H ≤ (2^(n+1))^20) :
    1/(2:ℝ)^n ≤ 2/(H:ℝ)^((1:ℝ)/20) := by
  have v : (H:ℝ) ≤ ((2:ℝ)^(n+1))^20 := by exact_mod_cast h
  have t := Real.rpow_le_rpow (by positivity) v
    (by norm_num : (0:ℝ) ≤ ((20:ℕ):ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by decide),pow_succ'] at t
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (1:ℝ)/20 = ((20:ℕ):ℝ)⁻¹ by norm_num]
  exact t

lemma calamanco_root (p : 0 < H) : ∃ n : ℕ, 2^(20*n) ≤ H ∧
    1/(2:ℝ)^n ≤ 2/(H:ℝ)^((1:ℝ)/20) := by
  let k := Nat.log 2 H
  refine ⟨k/20,le_trans ?_ (Nat.pow_log_le_self 2 p.ne'),calamanco_real p ?_⟩
  · exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  rw [← pow_mul]
  exact le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le
    (Nat.pow_le_pow_right (by decide) (by unfold k; omega))

/-- Uniform power form. The hidden constant is independent of every displayed parameter. -/
theorem calamanco_power :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H K : ℕ} {A S : Finset ℕ},
      0 < H → 0 < K → (∀ y ∈ A, K < y) →
      S ⊆ Icc 1 N → (∀ x ∈ S, ∃ y ∈ A, CalamancoHit H y x) →
      (S.card:ℝ) ≤ B*N*(1/(H:ℝ)^((1:ℝ)/20) + Real.sqrt (A.card/(K:ℝ))) := by
  obtain ⟨B,b,r⟩ := calamanco_bound
  refine ⟨2*B,by positivity,?_⟩
  intro N H K A S p g v q h
  obtain ⟨n,l,t⟩ := calamanco_root p
  refine le_trans (r l g v q h) ?_
  rw [mul_assoc (2:ℝ) B,mul_assoc (2:ℝ),mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have f := Real.sqrt_nonneg (A.card/(K:ℝ))
  rw [show 2/(H:ℝ)^((1:ℝ)/20) = 2*(1/(H:ℝ)^((1:ℝ)/20)) by ring] at t
  linarith only [t,f]

end CollatzConjecture.Ceiling.SquareRootHighLists

namespace CollatzConjecture.Ceiling.SquareRootHighLists
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper PassageCount GeometricRecordClock RetainedRecordBounds BinaryGainOccupation SquareRootClock FiniteRecordMajorant RecordBandCubes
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


/-- Multiple distinct visits improve the regular term by their full multiplicity. -/
theorem calamanco_many :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H K n r : ℕ} {A S : Finset ℕ},
      2^(20*n) ≤ H → 0 < K → (∀ y ∈ A, K < y) → 0 < r →
      S ⊆ Icc 1 N → (∀ x ∈ S, r ≤ (A.filter fun y => CalamancoHit H y x).card) →
      (S.card:ℝ) ≤ B*N*(1/(2:ℝ)^n + Real.sqrt (A.card/(K:ℝ))/r) := by
  obtain ⟨B,b,v⟩ := calamanco_common
  refine ⟨B,b,?_⟩
  intro N H K n r A S p g w d u h
  obtain ⟨E,_,e,m⟩ := v (N:=N) p
  let V := S \ E
  have f : V ⊆ Icc 1 N \ E := by
    intro x hx
    exact mem_sdiff.mpr ⟨u (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have a : (V.card:ℝ)*r ≤ B*N * Real.sqrt (A.card/(K:ℝ)) := by
    have j (x) (hx : x ∈ V) :
        (r:ℝ) ≤ ∑ y ∈ A, if CalamancoHit H y x then (1:ℝ) else 0 := by
      rw [sum_boole]
      exact Nat.cast_le.mpr (h x (mem_sdiff.mp hx).1)
    have z := sum_le_sum j
    rw [sum_const,nsmul_eq_mul,sum_comm] at z
    refine z.trans (le_trans ?_ (m g w))
    refine sum_le_sum fun y _ => ?_
    rw [sum_boole]
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ f))
  have k : (S.card:ℝ) ≤ E.card + (V.card:ℝ) := by
    exact_mod_cast (show S.card ≤ E.card + V.card from
      (card_le_card (show S ⊆ E ∪ V by
        intro x hx
        by_cases q : x ∈ E
        · exact mem_union_left _ q
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,q⟩))).trans
        (card_union_le ..))
  exact k.trans ((add_le_add e ((le_div_iff₀ (by positivity)).mpr a)).trans_eq (by ring))

end CollatzConjecture.Ceiling.SquareRootHighLists
