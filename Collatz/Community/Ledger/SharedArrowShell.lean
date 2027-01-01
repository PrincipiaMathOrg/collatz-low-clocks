import Collatz.Community.Ledger.SharedArrowTransfer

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
# Control of the unmarked interval by a single unmarked lower shell

In response to the project progress critic on OrdinaryArrowThreshold.
Write H=2^(20j), N >= H, n >= 33j, H*2^n >= 2N. The table records
up to n ordinary arrows per start on [N,2N), stopping at 8.

* lapis_bound. Let c=onyxScan N n count interval starts reaching 8
  using the pooled arrows. Let D=lapisScan N n j count sites failing
  to reach 8 on [H/2,H) in the very same table. Then
     max(1-c/N-B/2^j,0)^(p+1) <= C*(D/H)^p
  for every fixed positive integer p and all large j.
* lapis_shell. The same holds for any label preserved on recorded
  arrows from sites at least H, even a group chosen after recording.
* lapis_free. For unbounded sample ratio and ANY q >= 1, transfer
  labels invariant under the shortcut above H from below H with a
  q^5 loss and arbitrary inverse power remainder. Small q relative
  to j uses a single parity window and FullOccupation. Large q uses
  CommonOrbitTwentieth. Optimize at the observed set size to get
  lapis_power. Extremely sparse marks cost a separate power term.

Uses the first-landing, occupation, shortcut and ordinary clock
arguments of the community. The bound on D/H is still open.
-/

namespace CollatzConjecture.Ceiling.SharedArrowShell
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival OrdinarySurvivalLimit SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin RareOctaveFlux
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

def lapisLate (j q N : ℕ) :=
  (Icc 1 N).filter fun x => cragH j ≤ T^[350*q] x

lemma lapis_late (b : 1 ≤ q) (l : 350*q ≤ 20*j) (u : cragH j ≤ N)
    (v : N ≤ 2^(4*q)*cragH j) :
    ((lapisLate j q N).card:ℝ) ≤ 2*N*((175:ℝ)/176)^q := by
  let m := N/2^(350*q)+1
  have d : 0 < (2:ℕ)^(350*q) := by positivity
  have f : N < 2^(350*q)*m := by
    unfold m
    rw [mul_add,mul_one]
    have := Nat.mod_add_div N (2^(350*q))
    have := Nat.mod_lt N d
    omega
  have g : 2^(350*q)*m ≤ 2*N := by
    unfold m
    rw [mul_add,mul_one]
    have e : 2^(350*q) ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) l).trans u
    have := Nat.mul_div_le N (2^(350*q))
    omega
  have h : lapisLate j q N ⊆ range (2^(350*q)*m) :=
    fun x r => mem_range.mpr ((mem_Icc.mp (mem_filter.mp r).1).2.trans_lt f)
  have c := gulf_rare h (m:=q) (by
    intro x p
    have e : x < 2^(4*q+20*j+1) := by
      have k := (mem_Icc.mp (mem_filter.mp p).1).2.trans v
      rw [pow_succ',pow_add]
      exact k.trans_lt (lt_two_mul_self (by unfold cragH;positivity))
    by_contra! r
    have a := gulf_drop e (by omega : 350*q ≤ 4*q+20*j+1)
      (by omega : 4*q+20*j+1+1 ≤ 20*j+71*q) r
    exact a.not_ge (mem_filter.mp p).2)
  rw [show ((175:ℝ)/176)=(176/175:ℝ)⁻¹ by norm_num,inv_pow,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact c.trans (by exact_mod_cast g)

end CollatzConjecture.Ceiling.SharedArrowShell

namespace CollatzConjecture.Ceiling.SharedArrowShell
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival OrdinarySurvivalLimit SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin RareOctaveFlux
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma lapis_price (l : 1 ≤ q) (u : 0 ≤ X) :
    X+28*(350*(q:ℝ)+1)^2*(4*X) ≤ 10^8*(q:ℝ)^5*X := by
  have b : (1:ℝ) ≤ q := by exact_mod_cast l
  have c : 350*(q:ℝ)+1 ≤ 351*q := by linarith only [b]
  have z : X ≤ (q:ℝ)^5*X := le_mul_of_one_le_left u (one_le_pow₀ b)
  calc
    _ ≤ (q:ℝ)^5*X+28*(351*(q:ℝ))^2*(4*X) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ b (show 2 ≤ 5 by decide)) u,show 0 ≤ (q:ℝ)^5*X by positivity]

lemma lapis_count (b : 1 ≤ j) (p : facetStable (cragH j) P) (h : 1 ≤ q) (l : 350*q ≤ 20*j)
    (u : cragH j ≤ N) (v : N ≤ 2^(4*q)*cragH j) :
    positiveStartsFraction P N ≤ 10^8*(q:ℝ)^5*cragBase j P + 2*((175:ℝ)/176)^q := by
  have m : population P N ⊆ (population P (cragH j-1) ∪
      cragReach P j j N (350*q)) ∪ lapisLate j q N := by
    intro x g
    obtain ⟨w,a⟩ := mem_filter.mp g
    obtain ⟨r,_⟩ := mem_Icc.mp w
    rcases lt_or_ge (T^[350*q] x) (cragH j) with k|k
    · apply mem_union_left
      rcases lt_or_ge x (cragH j) with y|y
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨r,by omega⟩,a⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨w,y,a,350*q,le_rfl,k⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨w,k⟩)
  have f := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card m).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)))
  simp only [Nat.cast_add] at f
  have z := crag_bottom b p N (350*q)
  push_cast at z
  have i : ((population P (cragH j-1)).card:ℝ) ≤ cragBase j P * N := by
    have e : (0:ℝ) < cragH j := by exact_mod_cast crag_pos j
    unfold cragBase
    conv_lhs => rw [← div_mul_cancel₀ ((population P (cragH j-1)).card:ℝ) e.ne']
    gcongr
  rw [← population_rate,div_le_iff₀ (by exact_mod_cast (crag_pos j).trans_le u)]
  linarith only [f,z,i,lapis_late h l u v,mul_le_mul_of_nonneg_right
    (lapis_price h (cragBase_nn j P)) (Nat.cast_nonneg (α:=ℝ) N)]

end CollatzConjecture.Ceiling.SharedArrowShell

namespace CollatzConjecture.Ceiling.SharedArrowShell
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival OrdinarySurvivalLimit SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin RareOctaveFlux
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

/-- Small q relative to the bit length. One parity window covers the
reference sample. Use the relative law only to transfer from there. -/
lemma lapis_short (a : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧
    ∀ q j N, D ≤ q → 1 ≤ j → 350*q ≤ 20*j → cragH j ≤ N →
    ∀ P : ℕ → Prop, facetStable (cragH j) P →
      positiveStartsFraction P N ≤ 3*10^8*(q:ℝ)^5*cragBase j P + C/(q:ℝ)^a := by
  obtain ⟨D,C,d,v,g⟩ := pool_law a (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨E,i,f⟩ := headland_exp a (by norm_num : (0:ℝ) ≤ 175/176) (by norm_num)
  refine ⟨D,4*C+6*E,d,by positivity,?_⟩
  intro q j N u b z l P p
  let L := 2^(4*q)*cragH j
  have e : cragH j ≤ L := Nat.le_mul_of_pos_left _ (by positivity)
  have k : 2^(6*q) ≤ L := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 6*q ≤ 20*j by omega)).trans e
  have o := f q (d.trans_le u)
  rw [add_div,mul_div_assoc (4:ℝ),mul_div_assoc (6:ℝ)]
  rcases le_or_gt N L with h|h
  · have m := lapis_count b p (d.trans_le u) z l h
    linarith only [m,o,show 0 ≤ (q:ℝ)^5*cragBase j P from
      mul_nonneg (by positivity) (cragBase_nn ..),
      show 0 ≤ C/(q:ℝ)^a by positivity,show 0 ≤ E/(q:ℝ)^a by positivity]
  obtain ⟨r,t⟩ := facet_mean p
  have v₁ := (abs_le.mp (g _ _ _ u k (le_refl L) _ p _ t)).1
  have v₂ := (abs_le.mp (g _ _ _ u (k.trans h.le) h.le _ p _ t)).2
  have m := lapis_count b p (d.trans_le u) z e (le_refl L)
  linarith only [v₁,v₂,m,o]

end CollatzConjecture.Ceiling.SharedArrowShell

namespace CollatzConjecture.Ceiling.SharedArrowShell
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival OrdinarySurvivalLimit SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin RareOctaveFlux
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma lapis_long (a : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧
    ∀ q j N, D ≤ q → 1 ≤ j → 20*j ≤ 350*q → cragH j ≤ N →
    ∀ P : ℕ → Prop, facetStable (cragH j) P →
      positiveStartsFraction P N ≤ 10^26*(q:ℝ)^5*(cragBase j P + cragRate j) + C/(q:ℝ)^a := by
  obtain ⟨D,C,d,v,g⟩ := crag_all a
  refine ⟨D,C,d,v,?_⟩
  intro q j N u b z l P p
  have t := g (70*q) j N (by omega) b (by omega) l P p
  have f : 0 < q := by omega
  apply t.trans
  refine add_le_add (mul_le_mul_of_nonneg_right ?_
    (add_nonneg (cragBase_nn ..) (cragRate_pos _).le))
    (div_le_div_of_nonneg_left v.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) a))
  push_cast
  linarith only [show 0 ≤ (q:ℝ)^5 by positivity]

end CollatzConjecture.Ceiling.SharedArrowShell

namespace CollatzConjecture.Ceiling.SharedArrowShell
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival OrdinarySurvivalLimit SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin RareOctaveFlux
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

/-- For a predicate preserved above H, each member below H is charged
once. q is free, even below the bit length. -/
theorem lapis_free (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q j N : ℕ, 1 ≤ q → 1 ≤ j → cragH j ≤ N →
    ∀ P : ℕ → Prop, facetStable (cragH j) P →
      positiveStartsFraction P N ≤ 10^26*(q:ℝ)^5*(cragBase j P+cragRate j) + B/(q:ℝ)^a := by
  obtain ⟨D,C,d,v,g⟩ := lapis_short a
  obtain ⟨E,F,e,i,k⟩ := lapis_long a
  let B := C+F+((D+E:ℕ):ℝ)^a
  have b : 0 < B := by unfold B;positivity
  refine ⟨B,b,?_⟩
  intro q j N h y l P p
  have o := cragBase_nn j P
  have s := cragRate_pos j
  have t₀ : 0 ≤ ((D+E:ℕ):ℝ)^a := by positivity
  have c₀ : C ≤ B := by unfold B;linarith only [i,t₀]
  have k₀ : F ≤ B := by unfold B;linarith only [v,t₀]
  rcases le_or_gt (D+E) q with t|t
  · rcases le_total (350*q) (20*j) with r|r
    · refine (g q j N (by omega) y r l P p).trans (add_le_add ?_
        (div_le_div_of_nonneg_right c₀ (by positivity)))
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (le_add_of_nonneg_right s.le) o (by positivity)
    exact (k q j N (by omega) y r l P p).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right k₀ (by positivity)))
  refine (prob_le N P).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr t.le) a).trans
    (le_add_of_nonneg_left (add_nonneg v.le i.le))

end CollatzConjecture.Ceiling.SharedArrowShell

namespace CollatzConjecture.Ceiling.SharedArrowShell
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival OrdinarySurvivalLimit SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin RareOctaveFlux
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma lapis_choose (h : 0 < X) (v : X ≤ 1) (p : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧ 1 ≤ (q:ℝ)^(5*(p+1))*X ∧
      (q:ℝ)^(5*(p+1))*X ≤ 2^(5*(p+1)) := by
  let k := 5*(p+1)
  have f : ∃ q : ℕ, 1 ≤ (q:ℝ)^k*X := by
    obtain ⟨q,u⟩ := exists_nat_gt (1/X)
    have b : 1 ≤ (q:ℝ) := (one_le_div h).mpr v |>.trans u.le
    rw [div_lt_iff₀ h] at u
    exact ⟨q,u.le.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ b (show k ≠ 0 by unfold k;omega)) h.le)⟩
  let q := Nat.find f
  have b : 1 ≤ (q:ℝ)^k*X := Nat.find_spec f
  have l : 1 ≤ q := by
    by_contra! a
    have := show q=0 by omega
    rw [this,Nat.cast_zero,zero_pow (by unfold k;omega),zero_mul] at b
    exact (by norm_num : ¬(1:ℝ) ≤ 0) b
  refine ⟨q,l,b,?_⟩
  by_cases e : q=1
  · rw [e,Nat.cast_one,one_pow,one_mul]
    exact v.trans (one_le_pow₀ (by norm_num))
  have g : (q:ℝ) ≤ 2*((q-1:ℕ):ℝ) := by exact_mod_cast (show q ≤ 2*(q-1) by omega)
  have w : ((q-1:ℕ):ℝ)^k * X ≤ 1 :=
    (lt_of_not_ge (Nat.find_min f (show q-1 < q by omega))).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) g k) h.le).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) w

end CollatzConjecture.Ceiling.SharedArrowShell

namespace CollatzConjecture.Ceiling.SharedArrowShell
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival OrdinarySurvivalLimit SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin RareOctaveFlux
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

lemma lapis_balance (p : ℕ) (u : 0 < X) (v : X ≤ 1) (c : 0 < C) (y : 0 ≤ Y)
    (w : ∀ q : ℕ, 1 ≤ q → Y ≤ 2*10^26*(q:ℝ)^5*X + C/(q:ℝ)^(5*p)) :
    Y^(p+1) ≤ ((2*10^26+C)^(p+1)*2^(5*(p+1)))*X^p := by
  obtain ⟨q,h,b,t⟩ := lapis_choose u v p
  have g : 0 < q := h
  have z : C/(q:ℝ)^(5*p) ≤ C*((q:ℝ)^5*X) := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ C*((q:ℝ)^(5*(p+1))*X) := le_mul_of_one_le_right c.le b
      _ = _ := by rw [Nat.mul_succ,pow_add];ring
  have r : Y ≤ (2*10^26+C)*((q:ℝ)^5*X) := by linarith only [w q h,z]
  refine (pow_le_pow_left₀ y r (p+1)).trans ?_
  calc
    _ = (2*10^26+C)^(p+1)*((q:ℝ)^(5*(p+1))*X)*X^p := by
      rw [mul_pow,mul_pow,← pow_mul,pow_succ X]
      ring
    _ ≤ _ := by gcongr

lemma lapis_base (j : ℕ) (P : ℕ → Prop) : cragBase j P ≤ 1 := by
  rw [cragBase,div_le_iff₀ (by exact_mod_cast crag_pos j),one_mul]
  have b : (population P (cragH j-1)).card ≤ cragH j :=
    (card_filter_le ..).trans (by rw [Nat.card_Icc];omega)
  exact_mod_cast b

end CollatzConjecture.Ceiling.SharedArrowShell

namespace CollatzConjecture.Ceiling.SharedArrowShell
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival OrdinarySurvivalLimit SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin RareOctaveFlux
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

/-- Simultaneous power control on every sample, with a separate
power price covering all predicates with very few lower sites. -/
theorem lapis_power (p : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ j N, 1 ≤ j → cragH j ≤ N →
    ∀ P : ℕ → Prop, facetStable (cragH j) P →
      (max (positiveStartsFraction P N - B/2^j) 0)^(p+1) ≤ C*(cragBase j P)^p := by
  obtain ⟨B,h,u⟩ := crag_thin 0 (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨C,c,f⟩ := lapis_free (5*p)
  refine ⟨B,(2*10^26+C)^(p+1)*2^(5*(p+1)),h,by positivity,?_⟩
  intro j N b l P w
  have x := cragBase_nn j P
  rcases le_or_gt (cragBase j P) (cragRate j) with r|r
  · have t : positiveStartsFraction P N ≤ B/2^j := by
      apply u j N b l P w
      rw [cragRate_eq,cragBase,div_le_div_iff_of_pos_right (by exact_mod_cast crag_pos j)] at r
      simpa only [pow_zero,mul_one,one_mul] using r
    rw [max_eq_right (sub_nonpos.mpr t),zero_pow (by omega)]
    positivity
  have y : 0 ≤ positiveStartsFraction P N := by rw [← population_rate]; positivity
  have z : max (positiveStartsFraction P N-B/2^j) 0 ≤ positiveStartsFraction P N :=
    max_le (sub_le_self _ (by positivity)) y
  refine (pow_le_pow_left₀ (le_max_right _ _) z (p+1)).trans
    (lapis_balance p ((cragRate_pos _).trans r) (lapis_base ..) c y ?_)
  intro q i
  exact (f q j N i b l P w).trans (add_le_add (by
    linarith only [mul_le_mul_of_nonneg_left r.le
      (show 0 ≤ (q:ℝ)^5 by positivity)]) le_rfl)

end CollatzConjecture.Ceiling.SharedArrowShell

namespace CollatzConjecture.Ceiling.SharedArrowShell
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival OrdinarySurvivalLimit SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin RareOctaveFlux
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

def LapisHalf (j : ℕ) (P : ℕ → Prop) (x : ℕ) := cragH j ≤ 2*x ∧ P x

noncomputable def lapisCount (j : ℕ) (P : ℕ → Prop) :=
  ((Ico (cragH j/2) (cragH j)).filter P).card

lemma lapis_half (r : AgateRule N n j P) : AgateRule N n j (LapisHalf j P) := by
  intro x f h
  have a : x ≤ 2*collatzStep x := by
    rw [collatzStep]
    split
    · rename_i e
      have := Nat.even_iff.mp e
      omega
    omega
  exact ⟨fun g => ⟨by omega,(r x f h).mp g.2⟩,
    fun g => ⟨h.trans a,(r x f h).mpr g.2⟩⟩

lemma lapis_half_count (b : 1 ≤ j) (P : ℕ → Prop) :
    cragBase j (BerylPull (cragH j) (LapisHalf j P)) = (lapisCount j P:ℝ)/cragH j := by
  have g : cragH j = 2*2^(20*j-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 20*j)]
    rfl
  have k := crag_two b
  have v : population (BerylPull (cragH j) (LapisHalf j P)) (cragH j-1) =
      (Ico (cragH j/2) (cragH j)).filter P := by
    ext x
    simp only [population,mem_filter,mem_Icc,mem_Ico]
    constructor
    · rintro ⟨⟨a,u⟩,e⟩
      obtain ⟨w,z⟩ := (beryl_pull (show x < cragH j by omega)).mp e
      exact ⟨⟨by omega,by omega⟩,z⟩
    rintro ⟨⟨a,u⟩,e⟩
    exact ⟨⟨by omega,by omega⟩,(beryl_pull u).mpr ⟨by omega,e⟩⟩
  rw [cragBase,v,lapisCount]

lemma lapis_read (l : cragH j ≤ N) (r : AgateRule N n j P) :
    onyxMean N P ≤ onyxMean N (BerylAvoid N n j) +
      2*positiveStartsFraction (BerylPull (cragH j) (LapisHalf j P)) (2*N) := by
  have b : onyxMean N P ≤ onyxMean N (LapisHalf j P) :=
    onyx_order fun _ g h => ⟨by have := (mem_Ico.mp g).1;omega,h⟩
  exact b.trans ((sub_le_iff_le_add.mp (abs_le.mp (agate_onyx (lapis_half r))).2).trans
    (add_le_add le_rfl (beryl_one ((crag_pos j).trans_le l) _)))

end CollatzConjecture.Ceiling.SharedArrowShell

namespace CollatzConjecture.Ceiling.SharedArrowShell
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival OrdinarySurvivalLimit SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin RareOctaveFlux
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

/-- The measured loss on one low shell controls every original start.
All constants are independent of N, n and the labeling of the table. -/
theorem lapis_shell (p : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ,
    cragH j ≤ N → 2*N ≤ cragH j*2^n → 33*j ≤ n →
    ∀ P : ℕ → Prop, AgateRule N n j P →
      (max (onyxMean N P-B/2^j) 0)^(p+1) ≤ C*((lapisCount j P:ℝ)/cragH j)^p := by
  obtain ⟨B,h,w⟩ := beryl_mass
  obtain ⟨D,C,d,c,u⟩ := lapis_power p
  refine ⟨B+2*D,2^(p+1)*C,by positivity,by positivity,?_⟩
  filter_upwards [w,eventually_ge_atTop 1] with j f b N n l v q P r
  let A := BerylPull (cragH j) (LapisHalf j P)
  have x : 16 < cragH j :=
    lt_of_lt_of_le (by decide : 16 < 2^5)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ 20*j))
  have z := f N n (x.trans_le l) v q
  have y := u j (2*N) b (by omega) A (beryl_stable _ _)
  unfold A at y
  rw [lapis_half_count b] at y
  let W := max (positiveStartsFraction A (2*N)-D/2^j) 0
  have e : max (onyxMean N P-(B+2*D)/2^j) 0 ≤ 2*W := by
    refine max_le ?_ (mul_nonneg (by norm_num) (le_max_right ..))
    rw [add_div,mul_div_assoc]
    have a : onyxMean N P ≤ onyxMean N (BerylAvoid N n j) +
      2*positiveStartsFraction A (2*N) := lapis_read l r
    linarith only [a,z,show positiveStartsFraction A (2*N)-D/2^j ≤ W from le_max_left ..]
  apply (pow_le_pow_left₀ (le_max_right _ _) e (p+1)).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left y (by positivity)

end CollatzConjecture.Ceiling.SharedArrowShell

namespace CollatzConjecture.Ceiling.SharedArrowShell
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival OrdinarySurvivalLimit SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin RareOctaveFlux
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

/-- Count sites failing to reach 8 in the unchanged table.
This is the shell [H/2,H), including the lower endpoint. -/
def lapisScan (N n j : ℕ) :=
  let S := onyxSources N n
  ((Ico (cragH j/2) (cragH j)).filter (fun x => onyxBurn S S.card x ≠ true)).card

lemma lapis_scan (N n j : ℕ) :
    lapisScan N n j = lapisCount j (fun x => ¬OnyxMark N n x) := by
  have g : (· ∈ onyxSources N n) = OnyxArrow N n := by
    funext z
    exact propext (onyx_sources N n z)
  simp only [lapisScan,lapisCount]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter]
  refine and_congr_right (fun _ => ?_)
  apply not_congr
  rw [OnyxMark,topaz_accept,onyx_burn,← g]
  exact ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,
    fun b => ⟨_,onyx_rank_bound b,(topaz_spec b).1⟩⟩

lemma lapis_miss (b : 0 < N) (n : ℕ) :
    onyxMean N (fun x => ¬OnyxMark N n x) = 1-(onyxScan N n:ℝ)/N := by
  rw [onyx_scan,← onyx_fraction,onyxMass,onyxMean,onyxMean]
  have v (x : ℕ) : flag (¬OnyxMark N n x) = 1-flag (OnyxMark N n x) := by
    by_cases h : OnyxMark N n x <;> simp [flag,h]
  simp only [v,sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,
    show 2*N-N=N by omega,sub_div,div_self (by positivity : (N:ℝ) ≠ 0)]

end CollatzConjecture.Ceiling.SharedArrowShell

namespace CollatzConjecture.Ceiling.SharedArrowShell
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast FirstLandingSurvival OrdinarySurvivalLimit SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin RareOctaveFlux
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

variable {F₁ : ℕ → Prop} {h H₀ : ℕ}

/-- A direct upper bound for the unmarked fraction of the interval
using failures on just one lower shell of the same table. -/
theorem lapis_bound (p : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ,
    cragH j ≤ N → 2*N ≤ cragH j*2^n → 33*j ≤ n →
      (max (1-(onyxScan N n:ℝ)/N-B/2^j) 0)^(p+1) ≤ C*((lapisScan N n j:ℝ)/cragH j)^p := by
  obtain ⟨B,C,h,c,w⟩ := lapis_shell p
  refine ⟨B,C,h,c,?_⟩
  filter_upwards [w,eventually_ge_atTop 1] with j f b N n l v q
  rw [← lapis_miss ((crag_pos j).trans_le l),lapis_scan]
  exact f N n l v q _ fun x a t => not_congr (agate_branch N n j b x a t)

end CollatzConjecture.Ceiling.SharedArrowShell
