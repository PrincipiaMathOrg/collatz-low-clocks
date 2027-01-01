import Collatz.Community.Ledger.TritLayerBounds
import Collatz.Community.Ledger.SimultaneousRecordTail
import Collatz.Community.Ledger.TiltedRecordUpper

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
Finite occupation bound and joint record tail. Under fair shortcut parity words the sum over all dates of the mass where the gain exceeds A is at most 32/A. For record prefixes one obtains an additional eighth power of decay in the normalised affine displacement. An elementary version of the first estimate in Plasma AI L13779, proof (4), for the application to sparse high visits.
-/

namespace CollatzConjecture.Ceiling.BinaryGainOccupation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper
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

/-- Gain of a shortcut word. -/
noncomputable def verelGain (t x : ℕ) :=
  (3:ℝ)^shortcutOddCount t x / 2^t

lemma verel_pos (t x : ℕ) : 0 < verelGain t x := by unfold verelGain; positivity

/-- Linear up to one and square root thereafter. -/
noncomputable def verelCost (X : ℝ) := min X (Real.sqrt X)

lemma verel_nn (a : 0 ≤ X) : 0 ≤ verelCost X :=
  le_min a (Real.sqrt_nonneg ..)

lemma verel_sqrt (a : 0 ≤ X) :
    Real.sqrt (X/2) + Real.sqrt (3*X/2) ≤ 2*(31/32)*Real.sqrt X := by
  rw [show X/2 = X*(1/2) by ring, show 3*X/2 = X*(3/2) by ring,
    Real.sqrt_mul a,Real.sqrt_mul a,← mul_add,mul_comm (2*(31/32))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have f : Real.sqrt (1/2) ≤ 71/100 := Real.sqrt_le_iff.mpr (by norm_num)
  have g : Real.sqrt (3/2) ≤ 49/40 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith only [f,g]

lemma verel_drop (a : 0 ≤ X) :
    verelCost (X/2) + verelCost (3*X/2) + (if 1 ≤ X then (1:ℝ)/16 else 0)
      ≤ 2*verelCost X := by
  unfold verelCost
  split_ifs with h
  · have g := Real.one_le_sqrt.mpr h
    have d : Real.sqrt X ≤ X := Real.sqrt_le_iff.mpr ⟨a,by nlinarith only [h]⟩
    rw [min_eq_right d]
    exact (add_le_add_left (add_le_add (min_le_right ..) (min_le_right ..)) _).trans
      (by linarith only [g,verel_sqrt a])
  have d : X ≤ Real.sqrt X := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt a]
    nlinarith only [a,h]
  rw [min_eq_left d,add_zero]
  exact (add_le_add (min_le_left ..) (min_le_left ..)).trans_eq (by ring)

end CollatzConjecture.Ceiling.BinaryGainOccupation

namespace CollatzConjecture.Ceiling.BinaryGainOccupation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper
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

noncomputable def verelMean (t : ℕ) (f : ℝ → ℝ) :=
  (∑ x ∈ range (2^t), f (verelGain t x))/2^t

lemma verel_next (f : ℝ → ℝ) (t : ℕ) : verelMean (t+1) f =
    (∑ x ∈ range (2^t), (f (verelGain t x / 2) + f (3 * verelGain t x / 2)))/2^(t+1) := by
  have v := word_expand (fun _ q => f ((3:ℝ)^q/2^(t+1))) t
  rw [verelMean]
  congr 1
  unfold verelGain
  rw [v]
  refine sum_congr rfl fun x _ => ?_
  rw [pow_succ' (3:ℝ),pow_succ (2:ℝ)]
  congr 2 <;> ring

lemma verel_zero (f : ℝ → ℝ) : verelMean 0 f = f 1 := by
  simp [verelMean,verelGain,shortcutOddCount]

theorem verel_root (t : ℕ) : verelMean t Real.sqrt ≤ (31/32)^t := by
  induction t with
  | zero => rw [verel_zero,Real.sqrt_one,pow_zero]
  | succ t ih =>
    rw [verel_next,pow_succ' (31/32:ℝ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 31/32))
    refine le_trans (div_le_div_of_nonneg_right (sum_le_sum
      (fun x _ => verel_sqrt (verel_pos t x).le)) (by positivity)) ?_
    rw [verelMean,← mul_sum,pow_succ]
    exact le_of_eq (by ring)

noncomputable def verelHigh (X : ℝ) (t : ℕ) :=
  (range (2^t)).filter fun x => X ≤ verelGain t x

lemma verel_debit (a : 0 < X) (t : ℕ) :
    verelMean (t+1) (fun u => verelCost (u/X)) +
      (verelHigh X t).card / (2:ℝ)^t / 32 ≤
    verelMean t (fun u => verelCost (u/X)) := by
  have z (x : ℕ) : verelCost (verelGain t x / 2 / X) +
      verelCost (3 * verelGain t x / 2 / X) +
      (if X ≤ verelGain t x then (1:ℝ) else 0)/16 ≤ 2*verelCost (verelGain t x/X) := by
    have d := verel_drop (div_nonneg (verel_pos t x).le a.le)
    simp only [le_div_iff₀ a,one_mul] at d
    rw [show verelGain t x / 2 / X = verelGain t x / X / 2 by ring,
      show 3 * verelGain t x / 2 / X = 3 * (verelGain t x / X) / 2 by ring]
    simpa only [ite_div,zero_div] using d
  have u := sum_le_sum (s:=range (2^t)) fun i _ => z i
  rw [sum_add_distrib,← sum_div,sum_boole,← mul_sum] at u
  rw [verel_next,verelMean,verelHigh,pow_succ]
  have fin (x y z g : ℝ) (hg : 0 < g) (l : x+z/16 ≤ 2*y) :
      x/(g*2)+z/g/32 ≤ y/g := by
    field_simp
    linarith only [l]
  exact fin _ _ _ _ (by positivity) u

end CollatzConjecture.Ceiling.BinaryGainOccupation

namespace CollatzConjecture.Ceiling.BinaryGainOccupation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper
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

/-- No upper limit on the number of dates being charged. -/
theorem verel_time (a : 0 < X) (L : ℕ) :
    (∑ t ∈ range L, (verelHigh X t).card / (2:ℝ)^t) ≤ 32/X := by
  let f : ℝ → ℝ := fun u => verelCost (u/X)
  have w : (∑ t ∈ range L, (verelHigh X t).card / (2:ℝ)^t) / 32 +
      verelMean L f ≤ 1/X := by
    induction L with
    | zero =>
      rw [sum_range_zero,zero_div,zero_add,verel_zero]
      exact min_le_left ..
    | succ L ih =>
      rw [sum_range_succ]
      have h : verelMean (L+1) f + (verelHigh X L).card / (2:ℝ)^L / 32 ≤
          verelMean L f := verel_debit a L
      linarith only [h,ih]
  have r : 0 ≤ verelMean L f := div_nonneg
    (sum_nonneg fun x _ => verel_nn (div_nonneg (verel_pos L x).le a.le)) (by positivity)
  rw [show (32:ℝ)/X = 32*(1/X) by ring]
  linarith only [w,r]

noncomputable def verelWords (X : ℝ) (L : ℕ) :=
  (range L).biUnion fun t => ({t} : Finset ℕ) ×ˢ verelHigh X t

lemma verel_mem {a : ℕ × ℕ} : a ∈ verelWords X L ↔
    a.1 < L ∧ a.2 < 2^a.1 ∧ X ≤ verelGain a.1 a.2 := by
  simp only [verelWords,mem_biUnion,mem_product,mem_singleton,verelHigh,mem_filter,mem_range]
  exact ⟨fun ⟨t,h,q,u⟩ => ⟨q.symm ▸ h,q.symm ▸ u⟩,fun ⟨h,u⟩ => ⟨_,h,rfl,u⟩⟩

noncomputable def verelMass (a : ℕ × ℕ) := 1/(2:ℝ)^a.1

lemma verel_mass_pos (a : ℕ × ℕ) : 0 < verelMass a := by
  unfold verelMass
  positivity

theorem verel_words (a : 0 < X) (L : ℕ) :
    ∑ p ∈ verelWords X L, verelMass p ≤ 32/X := by
  rw [verelWords,sum_biUnion]
  · refine le_trans ?_ (verel_time a L)
    refine sum_le_sum fun t _ => ?_
    rw [sum_product,sum_singleton]
    simp [verelMass,div_eq_mul_inv]
  intro i _ j _ h
  refine disjoint_left.mpr fun p l r => ?_
  exact h ((mem_singleton.mp (mem_product.mp l).1).symm.trans
    (mem_singleton.mp (mem_product.mp r).1))

end CollatzConjecture.Ceiling.BinaryGainOccupation

namespace CollatzConjecture.Ceiling.BinaryGainOccupation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper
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

lemma verel_coprime (a b : ℕ) : (2^a).Coprime (3^b) :=
  ((show Nat.Coprime 2 3 by decide).pow_left a).pow_right b

lemma verel_split (p : x < 2^(i+j)) (q : y < 2^(i+j))
    (h : x%2^i = y%2^i)
    (v : shortcutStep^[i] x % 2^j = shortcutStep^[i] y % 2^j) : x = y := by
  have a : interceptAt i x = interceptAt i y := by
    rw [← loden_residue x i,h,loden_residue]
  have b : shortcutOddCount i x = shortcutOddCount i y := by
    rw [← shortcutOddCount_mod_pow i x,h,shortcutOddCount_mod_pow]
  have m : Nat.ModEq (2^(i+j)) (2^i * shortcutStep^[i] x)
      (2^i * shortcutStep^[i] y) := by
    rw [pow_add]
    exact Nat.ModEq.mul_left' _ (show Nat.ModEq (2^j) (shortcutStep^[i] x)
      (shortcutStep^[i] y) from v)
  rw [← intercept_sum,← intercept_sum,a,b] at m
  exact (Nat.ModEq.cancel_left_of_coprime (verel_coprime ..)
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) m)).eq_of_lt_of_lt p q

lemma verel_add (i j x : ℕ) :
    verelGain (i+j) x = verelGain i x * verelGain j (shortcutStep^[i] x) := by
  rw [verelGain,verelGain,verelGain,shortcutOddCount_add,pow_add,pow_add,div_mul_div_comm]

lemma verel_mod (t x : ℕ) : verelGain t (x%2^t) = verelGain t x := by
  rw [verelGain,verelGain,shortcutOddCount_mod_pow]

lemma verel_intercept (i j x : ℕ) :
    interceptAt (i+j) x = 3^shortcutOddCount j (shortcutStep^[i] x) * interceptAt i x +
      2^i * interceptAt j (shortcutStep^[i] x) := by
  apply Nat.add_right_cancel (m:=3^shortcutOddCount (i+j) x*x)
  rw [intercept_sum,shortcutOddCount_add,pow_add,pow_add,show shortcutStep^[i+j] x = shortcutStep^[j] (shortcutStep^[i] x) by rw [Nat.add_comm i,Function.iterate_add_apply]]
  have a := congrArg (fun z => 3^shortcutOddCount j (shortcutStep^[i] x) * z)
    (intercept_sum i x)
  have b := congrArg (fun z => 2^i * z) (intercept_sum j (shortcutStep^[i] x))
  linarith only [a,b]

end CollatzConjecture.Ceiling.BinaryGainOccupation

namespace CollatzConjecture.Ceiling.BinaryGainOccupation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper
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


lemma verel_inject {α β : Type*} {S : Finset α} {U : Finset β} {f : α → β}
    {w : β → ℝ} {a : α → ℝ} (n : ∀ b, 0 ≤ w b)
    (p : ∀ x ∈ S, f x ∈ U) (h : Set.InjOn f S)
    (l : ∀ x ∈ S, a x ≤ w (f x)) :
    ∑ x ∈ S, a x ≤ ∑ y ∈ U, w y := by
  refine le_trans (sum_le_sum l) ?_
  rw [← sum_image h]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr p) fun b _ _ => n b

lemma verel_union {α β : Type*} {S : Finset α} {U : Finset β}
    {a : α → ℝ} {R : β → α → Prop} [∀ y, DecidablePred (R y)]
    (n : ∀ x, 0 ≤ a x)
    (h : ∀ x ∈ S, ∃ y ∈ U, R y x) :
    ∑ x ∈ S, a x ≤ ∑ y ∈ U, ∑ x ∈ S.filter (R y), a x := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨y,hy,r⟩ := h x hx
  refine le_trans ?_ (single_le_sum (f:=fun y => if R y x then a x else 0)
    (fun z _ => ite_nonneg (n x) le_rfl) hy)
  simp [r]

def verelTail (i : ℕ) (p : ℕ × ℕ) :=
  (p.1-i,shortcutStep^[i] p.2 % 2^(p.1-i))

def VerelPrefix (i u : ℕ) (p : ℕ × ℕ) :=
  i ≤ p.1 ∧ p.2 % 2^i = u

lemma verel_tail_inj {S : Finset (ℕ × ℕ)}
    (p : ∀ a ∈ S, a.2 < 2^a.1)
    (h : ∀ a ∈ S, VerelPrefix i u a) :
    Set.InjOn (verelTail i) S := by
  intro a ha b hb e
  have v := h a ha
  have w := h b hb
  obtain ⟨r,s⟩ := Prod.mk.inj e
  have g : a.1 = b.1 := by have := v.1; have := w.1; omega
  apply Prod.ext g
  rw [← r] at s
  apply verel_split (i:=i) (j:=a.1-i) _ _ (v.2.trans w.2.symm) s
  · rw [Nat.add_sub_of_le v.1]; exact p a ha
  · rw [Nat.add_sub_of_le v.1,g]; exact p b hb

lemma verel_mul {a : ℕ × ℕ} (h : VerelPrefix i u a) :
    verelGain a.1 a.2 = verelGain i u * verelGain (verelTail i a).1 (verelTail i a).2 := by
  unfold verelTail
  dsimp only
  rw [← h.2,verel_mod,verel_mod,← verel_add,Nat.add_sub_of_le h.1]

end CollatzConjecture.Ceiling.BinaryGainOccupation

namespace CollatzConjecture.Ceiling.BinaryGainOccupation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper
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


/-- Pay for all continuations of a fixed prefix, including the empty continuation. -/
theorem verel_branch {S : Finset (ℕ × ℕ)} (a : 0 < X)
    (p : ∀ b ∈ S, b.2 < 2^b.1)
    (h : ∀ b ∈ S, VerelPrefix i u b)
    (l : ∀ b ∈ S, X ≤ verelGain b.1 b.2) :
    ∑ b ∈ S, verelMass b ≤ 32/X * (verelGain i u / 2^i) := by
  let L := S.sup Prod.fst + 1
  have g := verel_pos i u
  have r := div_pos a g
  have q (b) (hb : b ∈ S) : verelTail i b ∈ verelWords (X / verelGain i u) L := by
    refine verel_mem.mpr ⟨?_,Nat.mod_lt _ (by positivity),?_⟩
    · exact lt_of_le_of_lt (Nat.sub_le b.1 i)
        (Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hb))
    · rw [div_le_iff₀ g,mul_comm,← verel_mul (h b hb)]
      exact l b hb
  refine le_trans (verel_inject (w:=fun b => verelMass b / 2^i)
    (fun b => div_nonneg (verel_mass_pos b).le (by positivity)) q
    (verel_tail_inj p h) ?_) ?_
  swap
  · rw [← sum_div]
    refine le_trans (div_le_div_of_nonneg_right (verel_words r L) (by positivity)) ?_
    exact le_of_eq (by field_simp)
  · intro b hb
    change 1/(2:ℝ)^b.1 ≤ 1/(2:ℝ)^(b.1-i)/2^i
    rw [← div_mul_eq_div_div,← pow_add,Nat.sub_add_cancel (h b hb).1]

lemma verel_geom (a : 0 < X) (b : X < 1) (L : ℕ) :
    ∑ i ∈ range L, X^i ≤ 1/(1-X) := by
  rw [le_div_iff₀ (sub_pos.mpr b),show 1-X= -(X-1) by ring,mul_neg,geom_sum_mul]
  linarith only [pow_pos a L]

end CollatzConjecture.Ceiling.BinaryGainOccupation

namespace CollatzConjecture.Ceiling.BinaryGainOccupation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper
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


def VerelAlive (t x : ℕ) := ∀ i ≤ t, boltonC^i ≤ verelGain i x

noncomputable def verelStretch (t x : ℕ) :=
  1 + (interceptAt t x:ℝ) / 3^shortcutOddCount t x

lemma verel_stretch_one (t x : ℕ) : 1 ≤ verelStretch t x := by
  unfold verelStretch
  exact le_add_of_nonneg_right (by positivity)

lemma verel_affine (t x : ℕ) :
    verelGain t x * (verelStretch t x - 1 + x) = (shortcutStep^[t] x : ℝ) := by
  have e : (interceptAt t x:ℝ) + 3^shortcutOddCount t x * x =
      2^t * (shortcutStep^[t] x:ℝ) := by exact_mod_cast intercept_sum t x
  rw [verelGain,verelStretch]
  field_simp
  linarith only [e]

lemma verel_inverse (t x : ℕ) :
    coutilR t (shortcutOddCount t x) = 1/verelGain t x := by
  simp [coutilR,verelGain]

lemma verel_stretch (t x : ℕ) :
    verelStretch t x ≤ 1 + ∑ i ∈ range t, 1/verelGain i x := by
  have p := coutil_total x t
  change coutilR t (shortcutOddCount t x) * (shortcutStep^[t] x : ℝ) ≤ _ at p
  simp only [verel_inverse,← verel_affine t x] at p
  rw [← mul_assoc,one_div,inv_mul_cancel₀ (verel_pos t x).ne',one_mul] at p
  linarith only [p]

def VerelSmall (Y : ℝ) (i u : ℕ) :=
  boltonC^i ≤ verelGain i u ∧ Y/4000 * (999/1000)^i ≤ 1/verelGain i u

lemma verel_small (a : 2 ≤ Y) (p : VerelAlive t x)
    (s : Y ≤ verelStretch t x) :
    ∃ i < t, VerelSmall Y i (x % 2^i) := by
  by_contra! h
  have r : 0 < Y/4000 := by linarith only [a]
  have l : ∑ i ∈ range t, 1/verelGain i x ≤
      ∑ i ∈ range t, Y/4000 * (999/1000)^i := by
    refine sum_le_sum fun i hi => le_of_not_ge ?_
    intro d
    apply h i (mem_range.mp hi)
    unfold VerelSmall
    rw [verel_mod]
    exact ⟨p i (mem_range.mp hi).le,d⟩
  rw [← mul_sum] at l
  have m := mul_le_mul_of_nonneg_left (verel_geom (by norm_num : (0:ℝ) < 999/1000)
    (by norm_num) t) r.le
  linarith only [a,s,verel_stretch t x,l,m]

end CollatzConjecture.Ceiling.BinaryGainOccupation

namespace CollatzConjecture.Ceiling.BinaryGainOccupation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper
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


noncomputable def verelR : ℝ := 999/1000 * boltonC

lemma verel_rpos : 0 < verelR := by norm_num [verelR,boltonC]

lemma verel_rate : (0:ℝ) < (31/32)/verelR^8 ∧ (31/32)/verelR^8 < 1 := by
  norm_num [verelR,boltonC]

lemma verel_root_cut (a : 0 < X) (p : 0 ≤ Z) (q : Z ≤ 1) (u : Z*X ≤ 1) :
    Z^8 * X ≤ Real.sqrt X := by
  have v : Z^15 * (Z*X) ≤ 1 :=
    (mul_le_of_le_one_left (mul_nonneg p a.le) (pow_le_one₀ p q)).trans u
  apply Real.le_sqrt_of_sq_le
  calc
    _ = (Z^15 * (Z*X)) * X := by ring
    _ ≤ X := mul_le_of_le_one_left a.le v

lemma verel_light (a : 0 < Y) (p : VerelSmall Y i u) :
    verelGain i u ≤ (4000/Y)^8 / (verelR^8)^i * Real.sqrt (verelGain i u) := by
  have h := verel_pos i u
  have hc : 0 < boltonC := by norm_num [boltonC]
  let z := Y/4000 * (999/1000)^i
  have v : z * verelGain i u ≤ 1 := (le_div_iff₀ h).mp p.2
  have r : 0 < z := by unfold z; positivity
  have g : z * boltonC^i ≤ 1 := (mul_le_mul_of_nonneg_left p.1 r.le).trans v
  have l : z * boltonC^i * verelGain i u ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h.le) v
    exact mul_le_of_le_one_right r.le (pow_le_one₀ hc.le (by norm_num [boltonC]))
  have q := verel_root_cut h (show 0 ≤ z*boltonC^i by positivity) g l
  have w : z*boltonC^i = Y/4000 * verelR^i := by rw [verelR,mul_pow,← mul_assoc]
  rw [w,mul_pow,div_pow,← pow_mul,Nat.mul_comm i,pow_mul] at q
  have hr := verel_rpos
  rw [div_pow]
  field_simp at q ⊢
  linarith only [q]

end CollatzConjecture.Ceiling.BinaryGainOccupation

namespace CollatzConjecture.Ceiling.BinaryGainOccupation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper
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


def VerelCut (Y : ℝ) (i : ℕ) (p : ℕ × ℕ) :=
  i ≤ p.1 ∧ VerelSmall Y i (p.2%2^i)

lemma verel_slice {S : Finset (ℕ × ℕ)} (a : 0 < X) (b : 0 < Y)
    (p : ∀ s ∈ S, s.2 < 2^s.1)
    (l : ∀ s ∈ S, X ≤ verelGain s.1 s.2) (i : ℕ) :
    ∑ s ∈ S.filter (VerelCut Y i), verelMass s ≤
      32/X * (4000/Y)^8 * ((31/32)/verelR^8)^i := by
  let R (u : ℕ) (s : ℕ × ℕ) := VerelPrefix i u s ∧ VerelSmall Y i u
  have n (s) (hs : s ∈ S.filter (VerelCut Y i)) :
      ∃ u ∈ range (2^i), R u s := by
    obtain ⟨_,q,e⟩ := mem_filter.mp hs
    exact ⟨_,mem_range.mpr (Nat.mod_lt _ (by positivity)),⟨q,rfl⟩,e⟩
  let d := 32/X * ((4000/Y)^8/(verelR^8)^i)
  have hr := verel_rpos
  have hd : 0 < d := by unfold d; positivity
  refine le_trans (verel_union (fun s => (verel_mass_pos s).le) n) ?_
  have step (u : ℕ) : ∑ s ∈ (S.filter (VerelCut Y i)).filter (R u), verelMass s ≤
      d * (Real.sqrt (verelGain i u) / 2^i) := by
    by_cases v : VerelSmall Y i u
    · refine le_trans (verel_branch (i:=i) (u:=u) a
        (fun s hs => p s (mem_filter.mp (mem_filter.mp hs).1).1)
        (fun _ hs => (mem_filter.mp hs).2.1)
        (fun s hs => l s (mem_filter.mp (mem_filter.mp hs).1).1)) ?_
      refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (verel_light b v) (by positivity)) (by positivity : 0 ≤ 32/X)) ?_
      exact le_of_eq (by unfold d; ring)
    · have h : (S.filter (VerelCut Y i)).filter (R u) = ∅ := by
        ext s
        simp [R,v]
      rw [h,sum_empty]
      positivity
  refine le_trans (sum_le_sum (fun u _ => step u)) ?_
  rw [← mul_sum,← sum_div]
  refine le_trans (mul_le_mul_of_nonneg_left (verel_root i) hd.le) ?_
  exact le_of_eq (by unfold d; rw [div_pow (31/32:ℝ)]; ring)

end CollatzConjecture.Ceiling.BinaryGainOccupation

namespace CollatzConjecture.Ceiling.BinaryGainOccupation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier JointGridLaw TritCollision TritLayerBounds SimultaneousRecordTail TiltedRecordUpper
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


noncomputable def verelB : ℝ := 32*4000^8/(1-(31/32)/verelR^8)

lemma verel_bpos : 0 < verelB :=
  div_pos (by norm_num) (sub_pos.mpr verel_rate.2)

lemma verel_cover (a : VerelAlive t x) (h : Y ≤ verelStretch t x) :
    ∃ i ≤ t, VerelSmall Y i (x%2^i) := by
  rcases le_total 2 Y with e|e
  · obtain ⟨i,hi,q⟩ := verel_small e a h
    exact ⟨i,hi.le,q⟩
  refine ⟨0,Nat.zero_le _,?_⟩
  norm_num [VerelSmall,verelGain,shortcutOddCount]
  linarith only [e]

/-- Joint finite tail for word gain and affine displacement on record prefixes. -/
theorem verel_bound {S : Finset (ℕ × ℕ)} (a : 0 < X) (b : 0 < Y)
    (p : ∀ s ∈ S, s.2 < 2^s.1)
    (q : ∀ s ∈ S, VerelAlive s.1 s.2)
    (l : ∀ s ∈ S, X ≤ verelGain s.1 s.2)
    (d : ∀ s ∈ S, Y ≤ verelStretch s.1 s.2) :
    ∑ s ∈ S, verelMass s ≤ verelB/(X*Y^8) := by
  let L := S.sup Prod.fst + 1
  have n (s) (hs : s ∈ S) : ∃ i ∈ range L, VerelCut Y i s := by
    obtain ⟨i,h,v⟩ := verel_cover (q s hs) (d s hs)
    exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le
      (h.trans (le_sup (f:=Prod.fst) hs))),h,v⟩
  refine le_trans (verel_union (fun s => (verel_mass_pos s).le) n) ?_
  refine le_trans (sum_le_sum (fun i _ => verel_slice a b p l i)) ?_
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left
    (verel_geom verel_rate.1 verel_rate.2 L) (by positivity)) ?_
  exact le_of_eq (by unfold verelB; ring)

end CollatzConjecture.Ceiling.BinaryGainOccupation
