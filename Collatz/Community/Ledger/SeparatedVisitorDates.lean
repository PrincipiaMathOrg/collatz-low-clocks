import Collatz.Community.Ledger.ArbitraryVisitorPrices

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
Separated dates in the two-arm price problem.

A finite form of Alfred Rossi's argument c27f1c47 for the contraction
and induction discussion with Anton Shakov and Matthew Hart. Uses
ArbitraryVisitorPrices, BinaryGainOccupation and the community finite
trit and binary word estimates. No limiting law for first labels,
ordinary Syracuse density, independence or upper visitor clock.

Write h=24n and H=2^(R+d). Look for a word of length h ending at
a target y, allowed by the trit congruence, of gain at least 2^(2n).
* warp_fresh_block bounds positive tests in a fresh t-bit block
  (t >= 3h) using the finite trit square estimate.
* warp_cold_union bounds DISTINCT targets in [H/2,H) reached from
  below 2^R which fail the test, with a saving (7/8)^n on top of
  the quadratic price. Visitors may take arbitrarily many steps.
* warp_separated_dates combines the estimates. Multiplicity K for
  the later target and address count for the earlier selection are
  explicit, independent hypotheses. No payment on an earlier arm is
  presumed to last until the later date.

The result supplies one counting step. It does not sum over labels,
supply a conditioned distribution, or settle a Collatz descent.
-/

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


/-- The trit address of a possible last word, tested without any
restriction on the preceding value. -/
def warpAddress (k u y : ℕ) :=
  Nat.ModEq (3^shortcutOddCount k u) (2^k*y) (interceptAt k u)

def warpPasses (k : ℕ) (X : ℝ) (y : ℕ) :=
  ∃ u ∈ range (2^k), X ≤ verelGain k u ∧ warpAddress k u y

noncomputable def warpScreen (k : ℕ) (X : ℝ) :=
  (range (3^k)).filter (warpPasses k X)

lemma warp_address_const (a : warpAddress k u y) (b : warpAddress k u z) :
    Nat.ModEq (3^shortcutOddCount k u) y z :=
  Nat.ModEq.cancel_left_of_coprime (verel_coprime _ _).symm (a.trans b.symm)

lemma warp_address_card (g : S ⊆ range (3^k))
    (p : ∀ y ∈ S, warpAddress k u y) :
    S.card*3^shortcutOddCount k u ≤ 3^k := by
  let j := shortcutOddCount k u
  have q : 3^(k-j)*3^j = (3:ℕ)^k := by
    rw [← pow_add,Nat.sub_add_cancel (shortcutOddCount_le k u)]
  rw [← q]
  apply Nat.mul_le_mul_right
  refine le_trans ?_ (card_range _).le
  apply card_le_card_of_injOn (fun y => y/3^j)
  · intro y h
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by positivity),q]
    exact mem_range.mp (g h)
  intro y h z f e
  have l : y%3^j = z%3^j := warp_address_const (p _ h) (p _ f)
  have w := Nat.mod_add_div y (3^j)
  change y/3^j = z/3^j at e
  rw [e,l,Nat.mod_add_div] at w
  exact w.symm

theorem warp_screen_mem (p : X ≤ verelGain k x) :
    shortcutStep^[k] x % 3^k ∈ warpScreen k X := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),x%2^k,
    mem_range.mpr (Nat.mod_lt _ (by positivity)),by rwa [verel_mod],?_⟩
  rw [warpAddress,shortcutOddCount_mod_pow,loden_residue]
  have z : Nat.ModEq (3^k) (shortcutStep^[k] x % 3^k) (shortcutStep^[k] x) :=
    Nat.mod_mod _ _
  refine ((z.of_dvd (pow_dvd_pow _ (shortcutOddCount_le k x))).mul_left _).trans ?_
  rw [← intercept_sum]
  simp [Nat.ModEq,Nat.add_mod]

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


lemma warp_address_fee (g : S ⊆ range (3^k)) (a : 0 ≤ X)
    (p : ∀ y ∈ S, X ≤ verelGain k u ∧ warpAddress k u y) :
    (S.card:ℝ)*X^2 ≤ 3^shortcutOddCount k u * ((3:ℝ)^k / 4^k) := by
  by_cases f : S.Nonempty
  · obtain ⟨y,h⟩ := f
    have q : (S.card:ℝ)*3^shortcutOddCount k u ≤ 3^k := by
      exact_mod_cast warp_address_card (u:=u) g (fun z e => (p z e).2)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a (p y h).1 2)
      (Nat.cast_nonneg _)).trans ?_
    have d := mul_le_mul_of_nonneg_right q
      (by positivity : 0 ≤ (3:ℝ)^shortcutOddCount k u / 4^k)
    rw [verelGain,div_pow,← pow_mul (2:ℝ),mul_comm k 2,pow_mul (2:ℝ),show (2:ℝ)^2=4 by norm_num]
    simp only [div_eq_mul_inv] at d ⊢
    linarith only [d]
  rw [not_nonempty_iff_eq_empty.mp f,card_empty,Nat.cast_zero,zero_mul]
  positivity

/-- All potential high-gain d-step suffixes together occupy at
most the reciprocal square of the gain in trit space. -/
theorem warp_screen_card (a : 0 ≤ X) (k : ℕ) :
    ((warpScreen k X).card:ℝ)*X^2 ≤ 3^k := by
  let R (u y : ℕ) := X ≤ verelGain k u ∧ warpAddress k u y
  have v (y) (e : y ∈ warpScreen k X) : ∃ u ∈ range (2^k), R u y :=
    (mem_filter.mp e).2
  have f := verel_union (a:=fun _ => X^2) (fun _ => sq_nonneg _) v
  simp only [sum_const,nsmul_eq_mul] at f
  refine f.trans ?_
  have g : warpScreen k X ⊆ range (3^k) := filter_subset _ _
  refine (sum_le_sum (s:=range (2^k)) (fun u _ => warp_address_fee (u:=u)
    (show (warpScreen k X).filter (R u) ⊆ range (3^k) from
      Subset.trans (filter_subset _ _) g) a (fun _ e => (mem_filter.mp e).2))).trans_eq ?_
  have d := sum_shortcutOddCount_pow_dyadic (3:ℝ) k 1
  rw [mul_one,one_smul,show (1:ℝ)+3=4 by norm_num] at d
  rw [← sum_mul,d,mul_div_cancel₀ _ (by positivity)]

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


/-- Once enough odd departures have occurred, trits at the new
site are independent of the unread bits of the original site. -/
lemma warp_trit_stable (a : k ≤ shortcutOddCount t x)
    (b : x % 2^t = y % 2^t) :
    Nat.ModEq (3^k) (shortcutStep^[t] x) (shortcutStep^[t] y) := by
  apply Nat.ModEq.cancel_left_of_coprime (verel_coprime t k).symm
  have f : interceptAt t x = interceptAt t y := by
    rw [← loden_residue x t,b,loden_residue]
  have g : shortcutOddCount t x = shortcutOddCount t y := by
    rw [← shortcutOddCount_mod_pow t x,b,shortcutOddCount_mod_pow]
  rw [← intercept_sum,← intercept_sum,f,← g]
  apply Nat.ModEq.of_dvd (pow_dvd_pow _ a)
  simp [Nat.ModEq,Nat.add_mod]

lemma warp_word_value (p : PerTrit k F) (a : k ≤ shortcutOddCount t x) :
    wordTrit k F (interceptAt t x) (shortcutOddCount t x) =
      F (2^t*shortcutStep^[t] x) := by
  have z : h 0 0 = 1 := by simpa using h_sum 0
  rw [wordTrit,Nat.sub_eq_zero_of_le a,tritMean]
  simp only [pow_zero,sum_range_one,z,one_mul,mul_zero,add_zero,div_one]
  refine p _ _ (Nat.ModEq.of_dvd (pow_dvd_pow _ a) ?_)
  rw [← intercept_sum]
  simp [Nat.ModEq,Nat.add_mod]

lemma warp_word_nn (p : ∀ i, 0 ≤ F i) (k b j : ℕ) :
    0 ≤ wordTrit k F b j := by
  rw [wordTrit,tritMean]
  exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (h_nonneg ..) (p _)) (by positivity)

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


/-- Any residue set after enough odd departures, at any fixed date.
No assumption on how the input is extended beyond the t low bits. -/
theorem warp_trit_selection (g : S ⊆ range (2^t)) (q : A ⊆ range (3^k))
    (p : ∀ x ∈ S, k ≤ shortcutOddCount t x)
    (w : ∀ x ∈ S, shortcutStep^[t] x % 3^k ∈ A) :
    (S.card:ℝ) ≤ 2^t * ((∑ z ∈ A, h k z)/3^k) := by
  obtain ⟨v,u⟩ := trit_undo k t
  let F (i : ℕ) : ℝ := if (v*i)%3^k ∈ A then 1 else 0
  have r : PerTrit k F := by
    intro x y e
    unfold F
    rw [show v*x%3^k = v*y%3^k from e.mul_left v]
  have z (x : ℕ) : F (2^t*x) = if x%3^k ∈ A then (1:ℝ) else 0 := by
    have d : Nat.ModEq (3^k) (v*(2^t*x)) x := by
      simpa only [mul_assoc,one_mul] using u.mul_right x
    unfold F
    rw [show v*(2^t*x)%3^k = x%3^k from d]
  have m : (tritMean k fun x => F (2^t*x)) = (∑ x ∈ A, h k x)/3^k := by
    unfold tritMean
    congr 1
    have l : (range (3^k)).filter (fun x => x ∈ A) = A := by
      ext x
      exact ⟨fun e => (mem_filter.mp e).2,fun e => mem_filter.mpr ⟨q e,e⟩⟩
    refine Eq.trans ?_ (congrArg (fun U : Finset ℕ => ∑ x ∈ U, h k x) l)
    rw [sum_filter]
    refine sum_congr rfl fun x e => ?_
    simp only [z,Nat.mod_eq_of_lt (mem_range.mp e),mul_ite,mul_one,mul_zero]
  rw [← m,← word_law r]
  calc
    _ = ∑ _x ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ S, wordTrit k F (interceptAt t x) (shortcutOddCount t x) := by
      refine sum_le_sum fun x e => ?_
      rw [warp_word_value r (p x e),z,ite_eq_left (w x e)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg g
      (fun _ _ _ => warp_word_nn (fun _ => by unfold F; split <;> norm_num) ..)

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


/-- The fair binary price of screening positive for a large
inverse gain after at least k odd letters. -/
theorem warp_trit_screen (g : S ⊆ range (2^t)) (q : 0 < X)
    (p : ∀ x ∈ S, k ≤ shortcutOddCount t x)
    (w : ∀ x ∈ S, shortcutStep^[t] x % 3^k ∈ warpScreen k X) :
    (S.card:ℝ)*X ≤ 2^t*((3/2:ℝ)*(k+1)) := by
  let A := warpScreen k X
  have v : A ⊆ range (3^k) := filter_subset _ _
  have f := (warp_trit_selection g v p w).trans
    (mul_le_mul_of_nonneg_left (trit_card_scaled le_rfl v) (by positivity))
  have a : Real.sqrt ((A.card:ℝ)/3^k) * X ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,Real.sq_sqrt (by positivity),one_pow,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity),one_mul]
    exact warp_screen_card q.le _
  refine (mul_le_mul_of_nonneg_right f q.le).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) a) (by positivity)

lemma warp_deficient (g : S ⊆ range (2^t))
    (p : ∀ x ∈ S, shortcutOddCount t x < k) :
    (S.card:ℝ) ≤ 2^t * (2^k*(3/4:ℝ)^t) := by
  have f := sum_shortcutOddCount_pow_dyadic (1/2:ℝ) t 1
  rw [mul_one,one_smul] at f
  have g₁ : ∑ x ∈ S, (1/2:ℝ)^shortcutOddCount t x ≤ (1+1/2:ℝ)^t :=
    (sum_le_sum_of_subset_of_nonneg g (fun _ _ _ => by positivity)).trans_eq f
  have b := (sum_le_sum (s:=S) (f:=fun _ => (1/2:ℝ)^k) fun x e =>
    pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (p x e).le).trans g₁
  rw [sum_const,nsmul_eq_mul,one_div,inv_pow,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at b
  refine b.trans_eq ?_
  rw [mul_comm _ ((2:ℝ)^k),mul_left_comm ((2:ℝ)^t),← mul_pow]
  norm_num

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


lemma warp_deficient_power (a : 72*n ≤ t) :
    (2:ℝ)^(24*n)*(3/4:ℝ)^t*2^(2*n) ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) a)
      (by positivity)) (by positivity)).trans ?_
  rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- A finite fair block of at least 3d bits, for d=24n. All lifts
respecting the distinct input residues are allowed. -/
theorem warp_fresh_block (b : 72*n ≤ t)
    (g : Set.InjOn (fun x => x%2^t) S)
    (p : ∀ x ∈ S, shortcutStep^[t] x % 3^(24*n) ∈ warpScreen (24*n) (2^(2*n))) :
    (S.card:ℝ)*2^(2*n) ≤ 2^t*((3/2:ℝ)*((24*n:ℕ)+1)+1) := by
  let A := S.image (fun x => x%2^t)
  have f : A ⊆ range (2^t) := by
    intro x e
    obtain ⟨y,_,rfl⟩ := mem_image.mp e
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [← card_image_of_injOn g,mul_add,mul_one]
  refine warp_separate (fun x => 24*n ≤ shortcutOddCount t x) (by positivity) _ ?_ ?_
  · intro U u v
    refine warp_trit_screen (Subset.trans u f) (by positivity) v ?_
    intro x e
    obtain ⟨y,l,q⟩ := mem_image.mp (u e)
    have z := warp_trit_stable (k:=24*n) (t:=t) (x:=x) (y:=y) (v x e)
      ((Nat.mod_eq_of_lt (mem_range.mp (f (u e)))).trans q.symm)
    exact (show shortcutStep^[t] y%3^(24*n) = shortcutStep^[t] x%3^(24*n) from z.symm) ▸ p y l
  intro U u v
  have w := warp_deficient (Subset.trans u f) (k:=24*n)
    (fun x e => lt_of_not_ge (v x e))
  refine (mul_le_mul_of_nonneg_right w (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (warp_deficient_power b)

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


noncomputable def warpLight (n : ℕ) :=
  (range (2^(24*n))).filter fun v => verelGain (24*n) v < 2^(2*n)

lemma warp_light_root (h : x ∈ warpLight n) :
    verelGain (24*n) x ≤ 2^n * Real.sqrt (verelGain (24*n) x) := by
  have v := verel_pos (24*n) x
  have p := (mem_filter.mp h).2
  have u : Real.sqrt (verelGain (24*n) x) ≤ 2^n := by
    refine (Real.sqrt_le_iff ..).mpr ⟨by positivity,?_⟩
    rw [← pow_mul,mul_comm n 2]
    exact p.le
  exact le_trans (Real.mul_self_sqrt v.le).symm.le
    (mul_le_mul_of_nonneg_right u (Real.sqrt_nonneg _))

/-- The fair probability reweighted by the gain of the last block.
This is the actual suffix bias, obtained by finite summation. -/
theorem warp_light_rate (n : ℕ) :
    (∑ v ∈ warpLight n, verelGain (24*n) v)/2^(24*n) ≤ (7/8:ℝ)^n := by
  have f : ∑ v ∈ warpLight n, verelGain (24*n) v ≤
      2^n * ∑ v ∈ range (2^(24*n)), Real.sqrt (verelGain (24*n) v) := by
    have q := sum_le_sum (s:=warpLight n) (fun v e => warp_light_root (x:=v) e)
    rw [← mul_sum] at q
    exact q.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Real.sqrt_nonneg _))
        (by positivity))
  refine (div_le_div_of_nonneg_right f (by positivity)).trans ?_
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (seraphine_root _) (by positivity)).trans ?_
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by have := seraphine_pos; positivity) (by norm_num [boltonR]) _

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


def warpHead (d : ℕ) (s : ℕ × ℕ) := (s.1-d, s.2 % 2^(s.1-d))
def warpLast (d : ℕ) (s : ℕ × ℕ) := shortcutStep^[s.1-d] s.2 % 2^d

lemma warp_last_mod (p : d ≤ t) (x : ℕ) :
    warpLast d (t,x%2^t) = warpLast d (t,x) := by
  let i := t-d
  have g : i+d=t := Nat.sub_add_cancel p
  have f : (x%2^t)%2^i = x%2^i :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (show i ≤ t by unfold i; omega))
  have a : interceptAt i (x%2^t) = interceptAt i x := by
    rw [← loden_residue (x%2^t) i,f,loden_residue]
  have b : shortcutOddCount i (x%2^t) = shortcutOddCount i x := by
    rw [← shortcutOddCount_mod_pow i (x%2^t),f,shortcutOddCount_mod_pow]
  have z : Nat.ModEq (2^t) (2^i * shortcutStep^[i] (x%2^t)) (2^i * shortcutStep^[i] x) := by
    rw [← intercept_sum,← intercept_sum,a,b]
    exact ((Nat.mod_modEq _ _).mul_left _).add_left _
  rw [← g,pow_add] at z
  rw [Nat.ModEq,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at z
  rw [← pow_add,g] at z
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i) z

lemma warp_split_code {s : ℕ × ℕ} (p : s ∈ verelWords X L) (a : d ≤ s.1) :
    warpHead d s ∈ verelWords (X/verelGain d (warpLast d s)) L := by
  obtain ⟨i,u,v⟩ := verel_mem.mp p
  refine verel_mem.mpr ⟨by unfold warpHead; dsimp; omega,Nat.mod_lt _ (by positivity),?_⟩
  simp only [warpHead,warpLast,verel_mod]
  rw [div_le_iff₀ (verel_pos ..),← verel_add,Nat.sub_add_cancel a]
  exact v

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


lemma warp_head_inj {s z : ℕ × ℕ} (a : d ≤ s.1) (b : d ≤ z.1)
    (u : s ∈ verelWords X L) (v : z ∈ verelWords X L)
    (p : warpLast d s = warpLast d z) (q : warpHead d s = warpHead d z) :
    s = z := by
  obtain ⟨i,x⟩ := s
  obtain ⟨j,y⟩ := z
  simp only [warpHead,Prod.mk.injEq] at q
  change d ≤ i at a
  change d ≤ j at b
  have g : i=j := by omega
  subst j
  have h : i-d+d=i := Nat.sub_add_cancel a
  have x₁ : x < 2^(i-d+d) := h.symm ▸ ((verel_mem.mp u).2.1 : x < 2^i)
  have y₁ : y < 2^(i-d+d) := h.symm ▸ ((verel_mem.mp v).2.1 : y < 2^i)
  exact Prod.ext rfl (verel_split x₁ y₁ q.2 p)

lemma warp_mass_last {s : ℕ × ℕ} (a : d ≤ s.1) :
    verelMass s = verelMass (warpHead d s)/2^d := by
  simp only [verelMass,warpHead,div_div,← pow_add,Nat.sub_add_cancel a]

lemma warp_fixed_last {U : Finset (ℕ × ℕ)} (a : 0 < X) (p : U ⊆ verelWords X L)
    (g : ∀ s ∈ U, d ≤ s.1) (v : ∀ s ∈ U, warpLast d s = x) :
    ∑ s ∈ U, verelMass s ≤ (32/X)*verelGain d x/2^d := by
  have j : Set.InjOn (warpHead d) U :=
    fun s u z w e => warp_head_inj (g s u) (g z w) (p u) (p w)
      ((v s u).trans (v z w).symm) e
  have h (s) (e : s ∈ U) :
      warpHead d s ∈ verelWords (X/verelGain d x) L := by
    rw [← v s e]
    exact warp_split_code (p e) (g s e)
  have l := verel_inject (a:=fun s => verelMass s)
    (w:=fun r => verelMass r/2^d) (fun s => div_nonneg
      (verel_mass_pos _).le (by positivity)) h j (fun s e => (warp_mass_last (g s e)).le)
  refine l.trans ?_
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have r := verel_words (div_pos a (verel_pos d x)) L
  rwa [div_div_eq_mul_div, mul_div_right_comm] at r

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


noncomputable def warpCold (n : ℕ) (X : ℝ) (L : ℕ) :=
  (verelWords X L).filter fun s => 24*n ≤ s.1 ∧ warpLast (24*n) s ∈ warpLight n

lemma warp_cold_mem (v : X ≤ verelGain t x) (q : 24*n ≤ t) (u : t < L)
    (e : shortcutStep^[t] x % 3^(24*n) ∉ warpScreen (24*n) (2^(2*n))) :
    (t,x%2^t) ∈ warpCold n X L := by
  refine mem_filter.mpr ⟨verel_mem.mpr ⟨u,Nat.mod_lt _ (by positivity),
    by rwa [verel_mod]⟩,q,?_⟩
  rw [warp_last_mod q]
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  rw [warpLast,verel_mod]
  by_contra! p
  have b := warp_screen_mem p
  rw [← Function.iterate_add_apply,Nat.add_sub_of_le q] at b
  exact e b

/-- All short dates are paid simultaneously at the later site, when
the final word misses the high gain screen. -/
theorem warp_cold_words (a : 0 < X) (n L : ℕ) :
    ∑ s ∈ warpCold n X L, verelMass s ≤ 32/X * (7/8:ℝ)^n := by
  have g : ∀ s ∈ warpCold n X L, ∃ v ∈ warpLight n, warpLast (24*n) s = v :=
    fun s e => ⟨_,(mem_filter.mp e).2.2,rfl⟩
  have w := verel_union (R:=fun v s => warpLast (24*n) s = v)
    (a:=verelMass) (fun s => (verel_mass_pos s).le) g
  refine w.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (warp_light_rate n) (by positivity : 0 ≤ 32/X))
  rw [← mul_div_assoc,mul_sum,Finset.sum_div]
  refine sum_le_sum fun v _ => ?_
  exact warp_fixed_last a (fun _ e => (mem_filter.mp (mem_filter.mp e).1).1)
    (fun _ e => (mem_filter.mp (mem_filter.mp e).1).2.1) (fun _ e => (mem_filter.mp e).2)

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


lemma warp_high_gain (b : 0 < M) (l : 2^t ≤ M) (m : x ≤ M)
    (a : H ≤ shortcutStep^[t] x) :
    (H:ℝ)/(2*M) ≤ verelGain t x := by
  have g := (shortcut_affine_bounds x t).2
  rw [odds_count] at g
  have p := (Nat.mul_le_mul_left (2^t) a).trans (g.trans
    (Nat.mul_le_mul_left _ (by omega : x+2^t ≤ 2*M)))
  rw [verelGain, div_le_div_iff₀ (by positivity) (by positivity),mul_comm (H:ℝ)]
  exact_mod_cast p

/-- Distinct actual endpoints paid from the lower sample, with
all allowed visitor dates pooled. Only the screen failures are kept. -/
theorem warp_cold_sites (h : 0 < H) (b : 0 < M)
    (g : ∀ y ∈ S, H ≤ y)
    (p : ∀ y ∈ S, y % 3^(24*n) ∉ warpScreen (24*n) (2^(2*n)))
    (w : ∀ y ∈ S, ∃ x ≤ M, ∃ t, 24*n ≤ t ∧ 2^t ≤ M ∧ shortcutStep^[t] x = y) :
    (S.card:ℝ)*H ≤ 128*(M:ℝ)^2 * (7/8:ℝ)^n := by
  let X := (H:ℝ)/(2*M)
  have f : 0 < X := by unfold X; positivity
  let R (s : ℕ × ℕ) (y : ℕ) := 2^s.1 ≤ M ∧
    ∃ x ≤ M, x%2^s.1 = s.2 ∧ shortcutStep^[s.1] x = y
  have r (y) (u : y ∈ S) : ∃ s ∈ warpCold n X M, R s y := by
    obtain ⟨x,a,t,c,l,z⟩ := w y u
    have d := g _ u
    have e := p _ u
    subst y
    exact ⟨(t,x%2^t),warp_cold_mem (warp_high_gain b l a d) c
      (lt_of_lt_of_le Nat.lt_two_pow_self l) e,l,x,a,rfl,rfl⟩
  have v := verel_union (a:=fun _ => (1:ℝ)) (fun _ => by norm_num) r
  simp only [sum_const,nsmul_eq_mul,mul_one] at v
  have z : (S.card:ℝ) ≤ 2*M*∑ s ∈ warpCold n X M, verelMass s := by
    refine v.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    by_cases q : (S.filter (R s)).Nonempty
    · obtain ⟨y,e⟩ := q
      let F := (range (M+1)).filter fun x => x%2^s.1 = s.2
      have j : S.filter (R s) ⊆ F.image (shortcutStep^[s.1]) := by
        intro a u
        obtain ⟨x,l,d,o⟩ := (mem_filter.mp u).2.2
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr (by omega),d⟩,o⟩
      refine (Nat.cast_le.mpr ((card_le_card j).trans card_image_le)).trans ?_
      exact seraphine_residue (u:=s.2)
        (fun _ p => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp p).1))
        (fun _ p => (mem_filter.mp p).2) (mem_filter.mp e).2.1
    rw [not_nonempty_iff_eq_empty.mp q,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (verel_mass_pos s).le
  rw [← le_div_iff₀ (by positivity : 0 < (H:ℝ))]
  refine (z.trans (mul_le_mul_of_nonneg_left (warp_cold_words f n M)
    (by positivity))).trans_eq ?_
  unfold X
  field_simp
  ring

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


/-- Each address in A gets a full fair block in the upper bound.
Missing lifts and further selections require no correction. -/
theorem warp_screen_classes {f u : ℕ → ℕ} (a : 72*n ≤ t)
    (w : ∀ x ∈ S, f x ∈ A)
    (q : ∀ i ∈ A, Set.InjOn (fun x => u x%2^t) (S.filter fun x => f x = i))
    (p : ∀ x ∈ S, shortcutStep^[t] (u x) % 3^(24*n) ∈ warpScreen (24*n) (2^(2*n))) :
    (S.card:ℝ)*2^(2*n) ≤ A.card*(2^t*((3/2:ℝ)*((24*n:ℕ)+1)+1)) := by
  have b (i) (v : i ∈ A) :
      ((S.filter fun x => f x = i).card:ℝ)*2^(2*n) ≤
        2^t*((3/2:ℝ)*((24*n:ℕ)+1)+1) := by
    let B := S.filter fun x => f x = i
    have e : Set.InjOn u B :=
      fun x l y r h => q i v l r (congrArg (fun z => z%2^t) h)
    rw [← card_image_of_injOn e]
    apply warp_fresh_block a
    · intro x l y r h
      obtain ⟨z,k,rfl⟩ := mem_image.mp l
      obtain ⟨d,j,rfl⟩ := mem_image.mp r
      exact congrArg u (q i v k j h)
    intro x g
    obtain ⟨z,k,rfl⟩ := mem_image.mp g
    exact p z (mem_filter.mp k).1
  have z := sum_le_sum (s:=A) b
  rw [← sum_mul,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,sum_const,nsmul_eq_mul] at z
  rwa [filter_eq_self.mpr w] at z

lemma warp_cold_restore {f : ℕ → ℕ} (h : 0 < H) (b : 0 < M)
    (g : ∀ x ∈ S, H ≤ f x)
    (p : ∀ x ∈ S, f x % 3^(24*n) ∉ warpScreen (24*n) (2^(2*n)))
    (w : ∀ x ∈ S, ∃ y ≤ M, ∃ j, 24*n ≤ j ∧ 2^j ≤ M ∧ shortcutStep^[j] y = f x)
    (v : ∀ y, (S.filter fun x => f x = y).card ≤ K) :
    (S.card:ℝ)*H ≤ K*(128*(M:ℝ)^2 * (7/8:ℝ)^n) := by
  have e : (S.card:ℝ) ≤ K*((S.image f).card:ℝ) := by
    exact_mod_cast card_le_mul_card_image_of_maps_to
      (f:=f) (t:=S.image f) (fun x a => mem_image_of_mem f a) K (fun y _ => v y)
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply warp_cold_sites h b
  · intro y l
    obtain ⟨x,a,rfl⟩ := mem_image.mp l
    exact g x a
  · intro y l
    obtain ⟨x,a,rfl⟩ := mem_image.mp l
    exact p x a
  intro y l
  obtain ⟨x,a,rfl⟩ := mem_image.mp l
  exact w x a

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


lemma warp_growth (x t : ℕ) : shortcutStep^[t] x ≤ 2^t*x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    have v (x : ℕ) : T x ≤ 2*x := by
      rcases Nat.even_or_odd x with g|g
      · obtain ⟨i,rfl⟩ := g
        rw [← two_mul,T_even]
        omega
      have := T_odd g
      obtain ⟨a,p⟩ := g
      omega
    exact (v _).trans (Nat.mul_le_mul_left _ ih)

lemma warp_cold_brief (l : 150*d ≤ R) (a : 24*n < d)
    (w : ∀ y ∈ S, 2^(R+d) ≤ 2*y)
    (p : ∀ y ∈ S, y % 3^(24*n) ∉ warpScreen (24*n) (2^(2*n)))
    (u : ∀ y ∈ S, ∃ x < 2*2^R, ∃ t < 150*d, warpSegment (2^R) x t y) :
    (S.card:ℝ)*2^(2*d) ≤ 1024*2^(R+d)*(7/8:ℝ)^n := by
  have v (y : ℕ) (e : y ∈ S) : ∃ x ≤ 2*2^R, ∃ j, 24*n ≤ j ∧
      2^j ≤ 2*2^R ∧ shortcutStep^[j] x = y := by
    obtain ⟨x,b,t,g,k⟩ := u y e
    have q := (Nat.pow_le_pow_right (by decide : 0 < 2) (g.le.trans l))
    refine ⟨x,b.le,t,?_,by omega,k.1⟩
    have s : 2^(R+d) < (2:ℕ)^(R+t+2) := calc
      _ ≤ 2*y := w y e
      _ ≤ 2*(2^t*x) := Nat.mul_le_mul_left _ (k.1 ▸ warp_growth x t : y ≤ 2^t*x)
      _ < 2*(2^t*(2*2^R)) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left b (by positivity)) (by decide)
      _ = _ := by rw [pow_add,pow_add]; ring
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp s
    omega
  have f : ∀ y ∈ S, 2^(R+d-1) ≤ y := by
    intro y e
    have z := w y e
    rw [show R+d=(R+d-1)+1 by omega,pow_succ] at z
    omega
  have z := warp_cold_sites (by positivity) (by positivity) f p v
  push_cast at z
  have c := mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (2:ℝ)^(d+1))
  rw [mul_assoc,← pow_add,show R+d-1+(d+1)=R+2*d by omega,pow_add] at c
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^R)
  rw [pow_add _ R d]
  rw [pow_succ (2:ℝ) d] at c
  linarith only [c]

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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


lemma warp_cold_late (l : 150*d ≤ R) (a : 24*n < d)
    (w : ∀ y ∈ S, y < 2^(R+d))
    (u : ∀ y ∈ S, ∃ x < 2*2^R, ∃ t, 150*d ≤ t ∧ warpSegment (2^R) x t y) :
    (S.card:ℝ)*2^(2*d) ≤ 151*2^(R+d)*(7/8:ℝ)^n := by
  have v : (S.card:ℝ)*2^(2*d+n) ≤ 150*2^(R+d)+2^(R+d) := by
    refine warp_separate (warpBack (2^R) (150*d)) (by positivity) _ ?_ ?_
    · intro U q b
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(4*d-n))
      rw [mul_assoc,← pow_add,show 2*d+n+(4*d-n) = 6*d by omega]
      refine (warp_long_segment (d:=d) (by omega) (by omega) l b
        (fun y e => u y (q e))).trans ?_
      have h : (d:ℝ) ≤ 2^(4*d-n) := by
        exact_mod_cast ((Nat.lt_two_pow_self (n:=d)).le.trans
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 4*d-n)))
      rw [mul_right_comm _ (d:ℝ)]
      apply mul_le_mul _ h (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
    intro U q b
    refine le_trans ?_ (warp_no_return (by omega) (by omega) le_rfl (fun y e => w y (q e)) b)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  rw [pow_add _ (2*d) n,← mul_assoc,← le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)] at v
  refine v.trans ?_
  rw [div_eq_mul_inv,← inv_pow]
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity) (by positivity)

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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

/-- Suppression on the complement of the trit test, uniformly over
all possible arrival dates of the small visitor. -/
theorem warp_cold_union (l : 150*d ≤ R) (a : 24*n < d)
    (w : ∀ y ∈ S, 2^(R+d) ≤ 2*y) (z : ∀ y ∈ S, y < 2^(R+d))
    (q : ∀ y ∈ S, warpAdmits (2^R-1) y)
    (p : ∀ y ∈ S, y % 3^(24*n) ∉ warpScreen (24*n) (2^(2*n))) :
    (S.card:ℝ)*2^(2*d) ≤ 1175*2^(R+d)*(7/8:ℝ)^n := by
  let P (y : ℕ) := ∃ x < 2*2^R, ∃ t < 150*d, warpSegment (2^R) x t y
  have h : (S.card:ℝ)*2^(2*d) ≤
      1024*2^(R+d)*(7/8:ℝ)^n+151*2^(R+d)*(7/8:ℝ)^n := by
    refine warp_separate P (by positivity) _ ?_ ?_
    · intro U u b
      exact warp_cold_brief l a (fun y e => w y (u e)) (fun y e => p y (u e)) b
    intro U u b
    refine warp_cold_late l a (fun y e => z y (u e)) ?_
    intro y e
    have j : 2*2^R ≤ (2:ℕ)^(R+d) := by
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have f := j.trans (w y (u e))
    obtain ⟨x,g,t,k⟩ := (q y (u e)).segment (by omega)
    exact ⟨x,g,t,le_of_not_gt fun c => b y e ⟨x,g,t,c,k⟩,k⟩
  linarith only [h]

lemma warp_all_restore {f : ℕ → ℕ} (l : 150*d ≤ R) (a : 24*n < d)
    (w : ∀ x ∈ S, 2^(R+d) ≤ 2*f x) (z : ∀ x ∈ S, f x < 2^(R+d))
    (q : ∀ x ∈ S, warpAdmits (2^R-1) (f x))
    (p : ∀ x ∈ S, f x % 3^(24*n) ∉ warpScreen (24*n) (2^(2*n)))
    (v : ∀ y, (S.filter fun x => f x = y).card ≤ K) :
    (S.card:ℝ)*2^(2*d) ≤ K*(1175*2^(R+d)*(7/8:ℝ)^n) := by
  have e : (S.card:ℝ) ≤ K*((S.image f).card:ℝ) := by
    exact_mod_cast card_le_mul_card_image_of_maps_to
      (f:=f) (t:=S.image f) (fun x a => mem_image_of_mem f a) K (fun y _ => v y)
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply warp_cold_union l a <;> intro y h <;> obtain ⟨x,g,rfl⟩ := mem_image.mp h
  · exact w x g
  · exact z x g
  · exact q x g
  · exact p x g

end CollatzConjecture.Ceiling.SeparatedVisitorDates

namespace CollatzConjecture.Ceiling.SeparatedVisitorDates
open Finset Filter Topology InvariantDensity TaoDensity ArbitraryVisitorPrices LateHighTrace BinaryGainOccupation JointGridLaw TritLayerBounds TritCollision SquareRootClock SimultaneousRecordTail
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

/-- Separated dates, finite form of Rossi's two-way split. Give one
address in A to each class selected by the earlier observation. From
that address onward use t bits of the later arm, with injective low bits
within an address. K bounds exact multiplicity of the later target.
The incoming visitor to the later site can take arbitrarily many steps. -/
theorem warp_separated_dates {f u : ℕ → ℕ} (a : 72*n ≤ t)
    (l : 150*d ≤ R) (e : 24*n < d) (w : ∀ x ∈ S, f x ∈ A)
    (q : ∀ i ∈ A, Set.InjOn (fun x => u x%2^t) (S.filter fun x => f x = i))
    (b : ∀ x ∈ S, 2^(R+d) ≤ 2*shortcutStep^[t] (u x))
    (z : ∀ x ∈ S, shortcutStep^[t] (u x) < 2^(R+d))
    (p : ∀ x ∈ S, warpAdmits (2^R-1) (shortcutStep^[t] (u x)))
    (v : ∀ y, (S.filter fun x => shortcutStep^[t] (u x) = y).card ≤ K) :
    (S.card:ℝ) ≤ A.card*(2^t*((3/2:ℝ)*((24*n:ℕ)+1)+1))/2^(2*n)
      + K*(1175*2^(R+d)*(7/8:ℝ)^n)/2^(2*d) := by
  conv_lhs => rw [← mul_one (S.card:ℝ)]
  refine warp_separate (fun x =>
    shortcutStep^[t] (u x) % 3^(24*n) ∈ warpScreen (24*n) (2^(2*n))) zero_le_one _ ?_ ?_
  · intro U h c
    rw [mul_one, le_div_iff₀ (by positivity)]
    refine warp_screen_classes a (fun x g => w x (h g)) ?_ c
    intro i g x r y s j
    exact q i g (mem_filter.mpr ⟨h (mem_filter.mp r).1,(mem_filter.mp r).2⟩)
      (mem_filter.mpr ⟨h (mem_filter.mp s).1,(mem_filter.mp s).2⟩) j
  intro U h c
  rw [mul_one,le_div_iff₀ (by positivity)]
  refine warp_all_restore l e (fun x g => b x (h g)) (fun x g => z x (h g))
    (fun x g => p x (h g)) c ?_
  intro y
  exact le_trans (card_le_card fun x g =>
    mem_filter.mpr ⟨h (mem_filter.mp g).1,(mem_filter.mp g).2⟩) (v y)

end CollatzConjecture.Ceiling.SeparatedVisitorDates
