import Collatz.Community.Ledger.TerminalCallerAlignment
import Collatz.Community.Ledger.LateHighTrace
import Collatz.Community.Ledger.FirstEntranceSquare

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
How low can an arbitrary visitor price be before the running minimum falls?

For Anton Shakov, Alfred Rossi and Matthew Hart, building on their
work on arbitrary visitor clocks and simultaneous savings. This adds
a quadratic cost to step 1 of n-f9697f79f2. It uses the project
BinaryGainOccupation, LateHighTrace, PassageCount and FirstEntranceSquare
estimates. No use of a stochastic independence or asymptotic pair law.

Write M=2^R and H=2^(R+d) for d positive and 150*d <= R.
* warp_visitor_image. All positive seeds strictly below M together
  reach at most 6295 H / 2^(2d) distinct sites in [H/2,H).
* warp_visitor_count. Among all starts through N the number admitting
  such a visitor before ever falling below H is at most
  C N / 2^(5 floor(2d/7)), with C absolute.
Neither clock is bounded, including on periodic or escaping components.

On the last rise out of the cheap interval count short visits by
the binary gain occupation bound. A long visit requires a slow launch.
Except at globally rare sites there are at most 150*d possible sites
per such launch, because a good site forces the end of that segment.
Finally an intersection before falling below H persists to the
first entrance below H, with a nonentrance fully charged.

No assertion about a particular old terminal or a Collatz step.
-/

namespace CollatzConjecture.Ceiling.ArbitraryVisitorPrices
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment LateHighTrace BinaryGainOccupation PassageCount FirstEntranceSquare UniformPassagePower ComponentContrast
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


/-- A visitor from the bottom interval, with no bound on its own date. -/
def warpAdmits (K y : ℕ) := ∃ j a : ℕ, 0 < a ∧ a ≤ K ∧ T^[j] a = y

/-- A second visitor is free to continue along the common future. -/
theorem warpAdmits.after (g : warpAdmits K (T^[i] x)) (h : i ≤ j) :
    warpAdmits K (T^[j] x) := by
  obtain ⟨r,a,p,b,z⟩ := g
  refine ⟨j-i+r,a,p,b,?_⟩
  rw [Function.iterate_add_apply,z,← Function.iterate_add_apply,Nat.sub_add_cancel h]

/-- Shortest witness over *all* eligible seeds. It has no positive
return to the bottom interval even if the original orbit was periodic. -/
theorem warpAdmits.anchor (g : warpAdmits K y) :
    ∃ x ∈ Icc 1 K, ∃ j, T^[j] x = y ∧
      ∀ i, 0 < i → i ≤ j → K < T^[i] x := by
  obtain ⟨z,t,h,p⟩ := Nat.find_spec g
  refine ⟨z,mem_Icc.mpr ⟨t,h⟩,Nat.find g,p,?_⟩
  intro i b c
  by_contra! e
  have v := Nat.find_min' g (m:=Nat.find g-i)
    ⟨T^[i] z, warp_T_pos t _,e,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel c,p]⟩
  omega

end CollatzConjecture.Ceiling.ArbitraryVisitorPrices

namespace CollatzConjecture.Ceiling.ArbitraryVisitorPrices
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment LateHighTrace BinaryGainOccupation PassageCount FirstEntranceSquare UniformPassagePower ComponentContrast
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


/-- Start a segment on its first upcrossing, after the last cheap seed. -/
def warpSegment (M x j y : ℕ) :=
  T^[j] x = y ∧ ∀ i ≤ j, M ≤ T^[i] x

theorem warpAdmits.segment (g : warpAdmits (M-1) y) (p : M ≤ y) :
    ∃ x < 2*M, ∃ j, warpSegment M x j y := by
  obtain ⟨x,u,j,f,q⟩ := g.anchor
  obtain ⟨v,a⟩ := mem_Icc.mp u
  cases j with
  | zero =>
    rw [Function.iterate_zero_apply] at f
    omega
  | succ j =>
    have w : T x < 2*M := by
      rcases Nat.even_or_odd x with e|e
      · obtain ⟨k,rfl⟩ := e
        rw [← two_mul,T_even]
        omega
      have := T_odd e
      omega
    refine ⟨T x,w,j,by rwa [← Function.iterate_succ_apply],fun i hi => ?_⟩
    rw [← Function.iterate_succ_apply]
    have := q i.succ (by omega) (by omega)
    omega

/-- At most one short-return target of each remaining age on a segment. -/
def warpBack (M L y : ℕ) := ∃ i ≤ L, T^[i] y < M

lemma warpSegment.window (a : warpSegment M x i y) (b : warpSegment M x j z)
    (c : warpBack M L y) : j < i+L := by
  obtain ⟨k,p,h⟩ := c
  rw [← a.1,← Function.iterate_add_apply] at h
  by_contra! e
  exact h.not_ge (b.2 _ (by omega))

end CollatzConjecture.Ceiling.ArbitraryVisitorPrices

namespace CollatzConjecture.Ceiling.ArbitraryVisitorPrices
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment LateHighTrace BinaryGainOccupation PassageCount FirstEntranceSquare UniformPassagePower ComponentContrast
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


lemma warp_segment_span (w : ∀ y ∈ S, ∃ i, warpSegment M x i y)
    (b : ∀ y ∈ S, warpBack M L y) : S.card ≤ L := by
  by_cases g : S.Nonempty
  · choose! f hf using w
    obtain ⟨y,a,c⟩ := exists_min_image S f g
    calc
      _ ≤ (Ico (f y) (f y+L)).card := by
        apply card_le_card_of_injOn f
        · exact fun z e => mem_Ico.mpr
            ⟨c z e, (hf y a).window (hf z e) (b y a)⟩
        intro u p v q h
        rw [← (hf u p).1,← (hf v q).1,h]
      _ = L := by rw [Nat.card_Ico]; omega
  rw [not_nonempty_iff_eq_empty.mp g,card_empty]
  exact Nat.zero_le _

/-- All short-return sites accessible without a new low cut. -/
theorem warp_segment_count (w : ∀ y ∈ S, ∃ x ∈ A, ∃ i, warpSegment M x i y)
    (b : ∀ y ∈ S, warpBack M L y) : S.card ≤ L*A.card := by
  choose! f hf gf using w
  apply card_le_mul_card_image_of_maps_to (f:=f) hf
  intro x _
  refine warp_segment_span (x:=x) ?_ (fun y e => b y (mem_filter.mp e).1)
  intro y e
  rw [← (mem_filter.mp e).2]
  exact gf y (mem_filter.mp e).1

end CollatzConjecture.Ceiling.ArbitraryVisitorPrices

namespace CollatzConjecture.Ceiling.ArbitraryVisitorPrices
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment LateHighTrace BinaryGainOccupation PassageCount FirstEntranceSquare UniformPassagePower ComponentContrast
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


/-- Jointly count targets seen at any short date. The time sum is
absorbed by the fair occupation bound, with no factor L. -/
theorem warp_short_image (a : 0 < K) (b : 0 < M) (l : 2^L ≤ M)
    (w : ∀ y ∈ S, ∃ x ≤ M, 0 < x ∧ ∃ t < L,
      t < Nat.log 2 x ∧ K < 12*y ∧ T^[t] x = y) :
    (S.card:ℝ)*K ≤ 1536*(M:ℝ)^2 := by
  let X := (K:ℝ)/(24*M)
  have p : 0 < X := by unfold X; positivity
  let Q (s : ℕ × ℕ) (y : ℕ) :=
    ∃ x ≤ M, x%2^s.1 = s.2 ∧ T^[s.1] x = y
  have v (y) (u : y ∈ S) : ∃ s ∈ verelWords X L, Q s y := by
    obtain ⟨x,g,d,t,k,e,f,z⟩ := w y u
    subst y
    exact ⟨(t,x%2^t),verel_mem.mpr ⟨k,Nat.mod_lt _ (by positivity),valois_gain d g e f⟩,
      x,g,rfl,rfl⟩
  have d := verel_union (a:=fun _ => (1:ℝ)) (fun _ => by norm_num) v
  simp only [sum_const,nsmul_eq_mul,mul_one] at d
  have h : (S.card:ℝ) ≤ 2*M*∑ s ∈ verelWords X L, verelMass s := by
    refine le_trans d ?_
    rw [mul_sum]
    refine sum_le_sum fun s u => ?_
    let F := (range (M+1)).filter fun x => x%2^s.1 = s.2
    have q : S.filter (Q s) ⊆ F.image (T^[s.1]) := by
      intro y g
      obtain ⟨x,t,f,e⟩ := (mem_filter.mp g).2
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr (by omega),f⟩,e⟩
    refine (Nat.cast_le.mpr ((card_le_card q).trans card_image_le)).trans ?_
    exact seraphine_residue (u:=s.2) (fun _ e => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp e).1))
      (fun _ e => (mem_filter.mp e).2)
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (verel_mem.mp u).1.le).trans l)
  have r := h.trans (mul_le_mul_of_nonneg_left (verel_words p L) (by positivity))
  rw [← le_div_iff₀ (by positivity : 0 < (K:ℝ))]
  refine r.trans_eq ?_
  unfold X
  field_simp
  ring

end CollatzConjecture.Ceiling.ArbitraryVisitorPrices

namespace CollatzConjecture.Ceiling.ArbitraryVisitorPrices
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment LateHighTrace BinaryGainOccupation PassageCount FirstEntranceSquare UniformPassagePower ComponentContrast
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


/-- The fair block at the launch or at the target. -/
theorem warp_no_return (r : 7 ≤ R) (u : 150*d ≤ k) (v : k ≤ R+d)
    (w : ∀ x ∈ S, x < 2^k) (a : ∀ x ∈ S, ¬ warpBack (2^R) (150*d) x) :
    (S.card:ℝ)*2^(6*d) ≤ 2^k := by
  let m := 2^(k-150*d)
  have f : 2^(150*d)*m = 2^k := by
    unfold m
    rw [← pow_add,Nat.add_sub_of_le u]
  have z : S ⊆ range (2^(150*d)*m) := by
    rw [f]
    exact fun x g => mem_range.mpr (w x g)
  have q (x) (g : x ∈ S) : 93*d < shortcutOddCount (150*d) x :=
    lt_of_not_ge fun b => a x g (good_crossing (w x g) v r b)
  exact (rare_150 z q).trans_eq (by exact_mod_cast f)

noncomputable def warpStuck (R d : ℕ) :=
  (range (2^(R+1))).filter fun x => ¬warpBack (2^R) (150*d) x

lemma warp_long_segment (p : 0 < d) (r : 7 ≤ R) (v : 150*d ≤ R)
    (b : ∀ y ∈ S, warpBack (2^R) (150*d) y)
    (q : ∀ y ∈ S, ∃ x < 2*2^R, ∃ t, 150*d ≤ t ∧ warpSegment (2^R) x t y) :
    (S.card:ℝ)*2^(6*d) ≤ (150*(d:ℝ))*2^(R+1) := by
  have a : ∀ y ∈ S, ∃ x ∈ warpStuck R d, ∃ t, warpSegment (2^R) x t y := by
    intro y e
    obtain ⟨x,h,t,l,g⟩ := q y e
    refine ⟨x,mem_filter.mpr ⟨mem_range.mpr (by rw [pow_succ]; omega),?_⟩,t,g⟩
    rintro ⟨i,u,z⟩
    exact z.not_ge (g.2 _ (u.trans l))
  have g : ((warpStuck R d).card:ℝ)*2^(6*d) ≤ 2^(R+1) :=
    warp_no_return (R:=R) r (by omega) (by omega)
      (fun _ e => mem_range.mp (mem_filter.mp e).1) (fun _ e => (mem_filter.mp e).2)
  have h : (S.card:ℝ) ≤ 150*d*((warpStuck R d).card:ℝ) := by
    exact_mod_cast warp_segment_count a b
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left g (by positivity)))

end CollatzConjecture.Ceiling.ArbitraryVisitorPrices

namespace CollatzConjecture.Ceiling.ArbitraryVisitorPrices
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment LateHighTrace BinaryGainOccupation PassageCount FirstEntranceSquare UniformPassagePower ComponentContrast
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


/-- The factor 2^(-2d) for the segment with room for all its bits. -/
lemma warp_brief (l : 150*d ≤ R)
    (w : ∀ y ∈ S, 2^(R+d) ≤ 2*y)
    (u : ∀ y ∈ S, ∃ x < 2*2^R, ∃ t < 150*d, warpSegment (2^R) x t y) :
    (S.card:ℝ)*2^(2*d) ≤ 6144*2^(R+d) := by
  let M := 2*2^R
  have g : 0 < M := by unfold M; positivity
  have h : 2^(150*d) ≤ M :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) l).trans (by unfold M; omega)
  have f : (S.card:ℝ)*2^(R+d) ≤ 1536*(M:ℝ)^2 := by
    have q := warp_short_image (K:=2^(R+d)) (L:=150*d) (S:=S) (by positivity) g h
    rw [Nat.cast_pow,Nat.cast_ofNat] at q
    apply q
    intro y e
    obtain ⟨x,a,t,b,c⟩ := u y e
    have z : 2^R ≤ x := c.2 0 (Nat.zero_le _)
    have p : 0 < x := lt_of_lt_of_le (by positivity) z
    have v := Nat.le_log_of_pow_le (by decide : 1 < 2) z
    have r := w y e
    have j : 0 < (2:ℕ)^(R+d) := by positivity
    exact ⟨x,a.le,p,t,b,by omega,by omega,c.1⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^R)
  unfold M at f
  push_cast at f
  rw [pow_add] at f ⊢
  rw [two_mul d,pow_add]
  linarith only [mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ (2:ℝ)^d)]

end CollatzConjecture.Ceiling.ArbitraryVisitorPrices

namespace CollatzConjecture.Ceiling.ArbitraryVisitorPrices
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment LateHighTrace BinaryGainOccupation PassageCount FirstEntranceSquare UniformPassagePower ComponentContrast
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


lemma warp_extended (p : 0 < d) (r : 7 ≤ R) (v : 150*d ≤ R)
    (b : ∀ y ∈ S, warpBack (2^R) (150*d) y)
    (q : ∀ y ∈ S, ∃ x < 2*2^R, ∃ t, 150*d ≤ t ∧ warpSegment (2^R) x t y) :
    (S.card:ℝ)*2^(2*d) ≤ 150*2^(R+d) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(4*d))
  rw [mul_assoc,← pow_add,show 2*d+4*d = 6*d by omega]
  refine (warp_long_segment p r v b q).trans ?_
  have h : (d:ℝ) ≤ 2^(4*d) := by
    exact_mod_cast ((Nat.lt_two_pow_self (n:=d)).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 4*d)))
  rw [mul_right_comm _ (d:ℝ)]
  apply mul_le_mul _ h (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)

/-- A split of an arbitrary finite sample with one common price scale. -/
lemma warp_separate (P : ℕ → Prop) (E : 0 ≤ X) (F : ℝ)
    (a : ∀ U : Finset ℕ, U ⊆ S → (∀ y ∈ U, P y) → (U.card:ℝ)*X ≤ Y)
    (b : ∀ U : Finset ℕ, U ⊆ S → (∀ y ∈ U, ¬ P y) → (U.card:ℝ)*X ≤ F) :
    (S.card:ℝ)*X ≤ Y+F := by
  have g : (S.card:ℝ) ≤ ((S.filter P).card:ℝ)+((S.filter (fun y => ¬P y)).card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=S) P).ge
  have h := mul_le_mul_of_nonneg_right g E
  rw [add_mul] at h
  exact h.trans (add_le_add (a _ (filter_subset _ _) fun _ e => (mem_filter.mp e).2)
    (b _ (filter_subset _ _) fun _ e => (mem_filter.mp e).2))

end CollatzConjecture.Ceiling.ArbitraryVisitorPrices

namespace CollatzConjecture.Ceiling.ArbitraryVisitorPrices
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment LateHighTrace BinaryGainOccupation PassageCount FirstEntranceSquare UniformPassagePower ComponentContrast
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


/-- Distinct targets seen by arbitrarily long paths out of the first
2^R-1 positive integers. The source-to-target ratio is squared. -/
theorem warp_visitor_image (p : 0 < d) (v : 150*d ≤ R)
    (w : ∀ y ∈ S, 2^(R+d) ≤ 2*y) (z : ∀ y ∈ S, y < 2^(R+d))
    (q : ∀ y ∈ S, warpAdmits (2^R-1) y) :
    (S.card:ℝ)*2^(2*d) ≤ 6295*2^(R+d) := by
  let P (y : ℕ) := ∃ x < 2*2^R, ∃ t < 150*d, warpSegment (2^R) x t y
  have r : 7 ≤ R := by omega
  have h : (S.card:ℝ)*2^(2*d) ≤
      (6144*2^(R+d)+150*2^(R+d))+2^(R+d) := by
    refine warp_separate (warpBack (2^R) (150*d)) (by positivity) _ ?_ ?_
    · intro U u b
      refine warp_separate P (by positivity) _ ?_ ?_
      · exact fun A a c => warp_brief v (fun y e => w y (u (a e))) c
      intro A a c
      refine warp_extended p r v (fun y e => b y (a e)) ?_
      intro y e
      have j : 2*2^R ≤ (2:ℕ)^(R+d) := by
        rw [mul_comm,← pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have f := j.trans (w y (u (a e)))
      obtain ⟨x,g,t,k⟩ := (q y (u (a e))).segment (by omega)
      exact ⟨x,g,t,le_of_not_gt fun l => c y e ⟨x,g,t,l,k⟩,k⟩
    intro U u b
    refine le_trans ?_ (warp_no_return r (by omega) le_rfl (fun y e => z y (u e)) b)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  linarith only [h]

end CollatzConjecture.Ceiling.ArbitraryVisitorPrices

namespace CollatzConjecture.Ceiling.ArbitraryVisitorPrices
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment LateHighTrace BinaryGainOccupation PassageCount FirstEntranceSquare UniformPassagePower ComponentContrast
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


/-- Some visit, before ever going below H, is also on a path out of
the positive integers through K. Neither clock is bounded. -/
def warpLowPrice (H K x : ℕ) := ∃ i,
  (∀ j ≤ i, H ≤ T^[j] x) ∧ warpAdmits K (T^[i] x)

theorem warpLowPrice.gate (q : warpLowPrice H K x) :
    HalfAbove H (SelectedBelow H (lowerMarks H (warpAdmits K))) x := by
  obtain ⟨i,u,v⟩ := q
  have a : H ≤ x := u 0 (Nat.zero_le _)
  refine ⟨by omega,?_⟩
  intro t y z
  have b : i < t := by
    by_contra! h
    have := u t h
    rw [z.1] at this
    exact z.2.1.not_ge this
  have e : H ≤ 2*y := by
    cases t with
    | zero => omega
    | succ t =>
      have f := z.2.2 t (by omega)
      have g := z.1
      rw [Function.iterate_succ_apply'] at g
      rcases Nat.even_or_odd (T^[t] x) with h|h
      · obtain ⟨k,c⟩ := h
        rw [c,← two_mul,T_even] at g
        omega
      have := T_odd h
      omega
  exact mem_filter.mpr ⟨mem_range.mpr z.2.1,e,z.1 ▸ v.after b.le⟩

lemma warp_gate_price (p : 0 < d) (v : 150*d ≤ R) (u : 7*n ≤ 2*d) :
    targetPrice (2^(R+d)) n
      (SelectedBelow (2^(R+d)) (lowerMarks (2^(R+d)) (warpAdmits (2^R-1)))) ≤ 6296 := by
  let A := lowerMarks (2^(R+d)) (warpAdmits (2^R-1))
  have g : (A.card:ℝ)*2^(2*d) ≤ 6295*2^(R+d) :=
    warp_visitor_image p v (fun _ z => (mem_filter.mp z).2.1)
      (fun _ z => mem_range.mp (mem_filter.mp z).1) (fun _ z => (mem_filter.mp z).2.2)
  have f := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) u)
    (Nat.cast_nonneg (α:=ℝ) A.card)).trans g
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Nat.cast (2^(R+d)) : ℝ))
  refine (targetPrice_count (H:=2^(R+d)) n (by positivity) A).trans ?_
  push_cast
  linarith only [f]

end CollatzConjecture.Ceiling.ArbitraryVisitorPrices

namespace CollatzConjecture.Ceiling.ArbitraryVisitorPrices
open Finset Filter Topology InvariantDensity TaoDensity TerminalCallerAlignment LateHighTrace BinaryGainOccupation PassageCount FirstEntranceSquare UniformPassagePower ComponentContrast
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


/-- All starts through N. With H = 2^(R+d) and discount 2^d, neither
clock bounded, the reciprocal saving has exponent 10/7 up to rounding. -/
theorem warp_visitor_count :
    ∃ B : ℝ, 0 < B ∧ ∀ (R d N : ℕ), 0 < d → 150*d ≤ R →
      ∀ S : Finset ℕ, S ⊆ Icc 1 N →
        (∀ x ∈ S, warpLowPrice (2^(R+d)) (2^R-1) x) →
        (S.card:ℝ)*2^(5*(2*d/7)) ≤ B*N := by
  obtain ⟨B,p,c⟩ := local_sample
  refine ⟨B*6296,by positivity,?_⟩
  intro R d N q h S u v
  let H := 2^(R+d)
  let A := lowerMarks H (warpAdmits (2^R-1))
  have a : ScaledRule (R+d) H (SelectedBelow H A) :=
    ⟨Nat.pow_le_pow_right (by decide) (by omega),le_rfl,selected_rule _ _⟩
  have b : S ⊆ population (HalfAbove H (SelectedBelow H A)) N :=
    fun x e => mem_filter.mpr ⟨u e,(v x e).gate⟩
  have f := c (R+d) H (2*d/7) (by omega) (by omega) _ a N
  refine (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card b)) (by positivity)).trans (f.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (warp_gate_price q h (by omega)) p.le) (by positivity)

end CollatzConjecture.Ceiling.ArbitraryVisitorPrices
