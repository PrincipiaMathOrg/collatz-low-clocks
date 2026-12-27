import Collatz.Community.Ledger.WeightedSquareRoot
import Collatz.Community.Ledger.BroadClockOrientation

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
# Exact forward implication and weighted signed test on the broad clock

For Anton Shakov n-a9bd8a5d1a sections 1 and 4, with n-221245c85d
and the broad sample in BroadClockOrientation (n-4001d3277d).

* spruce_criterion. a_k is exactly the number of positive n in
  [2^k, 2^(k+1)) reaching 1 with 3n+2 never reaching 1 divided by 2^k.
  Summability of a_k/sqrt(k) suffices for both open steps.
* spruce_bound and spruce_signed. Use the actual signed BroadClockOrientation
  score on both orders and the full multiplicities. Normalize by
  2^k M sqrt(k). If either open step fails, the raw partial sums
  tend to positive infinity, uniformly over all finite choices of U,M
  satisfying SpruceClock separately at each octave. This follows by
  summing a single uniform bound, with error O(k^(-5/4)).
* spruce_test. A cofinal upper bound on the signed prefixes is equivalent
  to both open steps. For the converse use any sufficiently late fixed
  starting octave. For any finite sample take one horizon large enough
  for all the finitely many B paths to have a negligible average score.

The chosen rows have distinct first entries strictly below 2^U
with both dates at most 150(k+3). The signed score sums the B arm's
complete 64-step blocks after the restart as in WholeOctaveBlocks.
No narrow-gap selection and no claimed proof of the signed upper.
-/

namespace CollatzConjecture.Ceiling.CriticalForwardScore
open Finset Filter Topology InvariantDensity TaoDensity WeightedSquareRoot BroadClockOrientation SelectedBlockTime WholeOctaveBlocks OrientedHarmonicMass PassageCount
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- The forward violations in section 1 of Anton Shakov n-a9bd8a5d1a.
Both endpoints and the denominator refer to the full input octave. -/
noncomputable def spruceRows (k : ℕ) :=
  (Ico (2^k) (2^(k+1))).filter fun n : ℕ => ReachesOne n ∧ ¬ ReachesOne (3*n+2)

noncomputable def spruceRate (k : ℕ) : ℝ := (spruceRows k).card / (2:ℝ)^k

def spruceP : AffineForm := ⟨1,0,by decide⟩
def spruceQ : AffineForm := ⟨3,2,by decide⟩

lemma spruce_pair : spruceP.norm ≠ spruceQ.norm := by
  rw [marj_odd _ (by decide),marj_odd _ (by decide)]
  intro h
  have t : 1 = (3:ℕ) := congrArg AffineForm.a h
  omega

lemma spruce_pay (n : ℕ) :
    marjPay reachesOneBool spruceP spruceQ n =
      if ReachesOne n ∧ ¬ReachesOne (3*n+2) then 1/(n:ℝ) else 0 := by
  have p : spruceP.evalNat n = n := by change ((1:ℤ)*n+0).toNat = n; simp
  have q : spruceQ.evalNat n = 3*n+2 := by change ((3:ℤ)*n+2).toNat = 3*n+2; omega
  have e (x : ℕ) : reachesOneBool x = decide (ReachesOne x) := rfl
  simp [marjPay,p,q,e]

lemma spruce_block (k : ℕ) :
    tulipBlock (marjPay reachesOneBool spruceP spruceQ) k ≤ spruceRate k := by
  unfold tulipBlock spruceRate spruceRows
  simp_rw [spruce_pay]
  rw [← sum_filter]
  refine (sum_le_sum (g:=fun _ => 1/(2:ℝ)^k) (fun n t => ?_)).trans_eq ?_
  · exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (mem_Ico.mp (mem_filter.mp t).1).1)
  · rw [sum_const,nsmul_eq_mul,mul_one_div]

end CollatzConjecture.Ceiling.CriticalForwardScore

namespace CollatzConjecture.Ceiling.CriticalForwardScore
open Finset Filter Topology InvariantDensity TaoDensity WeightedSquareRoot BroadClockOrientation SelectedBlockTime WholeOctaveBlocks OrientedHarmonicMass PassageCount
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- Divergence on the exact sample and in the prescribed orientation. -/
theorem spruce_forward (bad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit)) (B : ℝ) :
    ∃ k : ℕ, B < ∑ i ∈ range k, spruceRate i / Real.sqrt ((i:ℝ)+1) := by
  obtain ⟨p,q⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz bad
  have a (k : ℕ) : marjMass reachesOneBool spruceP spruceQ (2^k) ≤
      0 + 1 * ∑ i ∈ range k, spruceRate i := by
    rw [zero_add,one_mul,marjMass,← tulip_blocks _ (marj_zero ..)]
    exact sum_le_sum (fun i _ => spruce_block i)
  exact tulip_transfer reachesOneBool_finDefect p q spruce_pair (by norm_num) a B

/-- The denominator sqrt(k) in the brief, ignoring the harmless k = 0 term. -/
theorem spruce_criterion (h : Summable (fun k : ℕ => spruceRate k / Real.sqrt (k:ℝ))) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  by_contra f
  let a (k : ℕ) := spruceRate k / Real.sqrt (k:ℝ)
  let b (k : ℕ) := spruceRate k / Real.sqrt ((k:ℝ)+1)
  have p (k : ℕ) : 0 ≤ a k := by unfold a spruceRate; positivity
  obtain ⟨k,t⟩ := spruce_forward f ((∑' i, a i)+b 0)
  have r : ∑ i ∈ range k, b i ≤ (∑ i ∈ range k, a i) + b 0 := by
    have d : 0 ≤ b 0 := by unfold b spruceRate; positivity
    clear t
    induction k with
    | zero => simpa using d
    | succ k ih =>
      rw [sum_range_succ,sum_range_succ]
      by_cases e : k = 0
      · subst k
        simpa using p 0
      have j : b k ≤ a k :=
        div_le_div_of_nonneg_left (by unfold spruceRate; positivity)
          (by have : 0 < k := Nat.pos_of_ne_zero e; positivity)
          (Real.sqrt_le_sqrt (by linarith))
      linarith only [ih,j]
  exact t.not_ge (r.trans (add_le_add_left (h.sum_le_tsum (range k) (fun i _ => p i)) _))

end CollatzConjecture.Ceiling.CriticalForwardScore

namespace CollatzConjecture.Ceiling.CriticalForwardScore
open Finset Filter Topology InvariantDensity TaoDensity WeightedSquareRoot BroadClockOrientation SelectedBlockTime WholeOctaveBlocks OrientedHarmonicMass PassageCount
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- Normalize the signed estimate before taking any positive part. -/
lemma spruce_budget {A B X W R M t V P : ℝ} (a : 0 < A) (x : 0 < X)
    (w : 0 < W) (r : 0 < R) (m : 0 < M) (l : W ≤ R) (h : W*t ≤ B*M)
    (z : M*R*V ≤ A*X*(t+M/R)+10*R*P) :
    V/X/R ≤ A*(B+1)/(R*R*W)+10*(P/(X*M*R)) := by
  have i : W*(M/R) ≤ M :=
    (mul_le_mul_of_nonneg_right l (by positivity)).trans_eq (mul_div_cancel₀ _ r.ne')
  have j : W*(t+M/R) ≤ (B+1)*M := by rw [mul_add,add_mul,one_mul]; exact add_le_add h i
  have d : W*(M*R*V) ≤ A*X*((B+1)*M) + W*(10*R*P) := by
    refine (mul_le_mul_of_nonneg_left z w.le).trans ?_
    rw [mul_add,mul_left_comm W (A*X)]
    exact add_le_add (mul_le_mul_of_nonneg_left j (by positivity)) le_rfl
  apply le_of_mul_le_mul_left _ (show 0 < X*M*R*R*W by positivity)
  calc
    _ = W*(M*R*V) := by field_simp
    _ ≤ _ := d
    _ = _ := by field_simp

end CollatzConjecture.Ceiling.CriticalForwardScore

namespace CollatzConjecture.Ceiling.CriticalForwardScore
open Finset Filter Topology InvariantDensity TaoDensity WeightedSquareRoot BroadClockOrientation SelectedBlockTime WholeOctaveBlocks OrientedHarmonicMass PassageCount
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- Admissible choices can change with both the octave and the final cutoff.
The disjunction allows the immediate restart as well as a delayed restart. -/
def SpruceClock (k U M : ℕ) : Prop :=
  broadHeight k ≤ U ∧ U ≤ k/2 ∧ 252 ≤ M ∧ (150*U ≤ M/2 ∨ 2^U ≤ k^100) ∧ k ≤ 8*M^3

noncomputable def spruceScore (k U M : ℕ) : ℝ :=
  broadScore k U M / ((2:ℝ)^k * M * Real.sqrt k)

/-- All launch and restart choices have the same summable error term. -/
theorem spruce_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k U M : ℕ, 1032 ≤ k → SpruceClock k U M →
      spruceRate k / Real.sqrt k ≤ C*(1/(k:ℝ)^(1+1/4:ℝ)) + 10*spruceScore k U M := by
  obtain ⟨A,a,z⟩ := broad_estimate
  obtain ⟨B,b,e⟩ := broad_budget
  refine ⟨A*(B+1),by positivity,?_⟩
  rintro k U M j ⟨f,g,h,d,c⟩
  have t : 0 < k := by omega
  have m : 0 < M := by omega
  have l : (k:ℝ)^(1/4:ℝ) ≤ Real.sqrt k := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast t) (by norm_num)
  have w := spruce_budget a (by positivity) (by positivity) (by positivity) (by positivity)
    l (e k M t c) (z k U M j f g h d)
  rw [Real.mul_self_sqrt (by positivity)] at w
  rw [Real.rpow_add (by positivity),Real.rpow_one,mul_one_div]
  exact w

end CollatzConjecture.Ceiling.CriticalForwardScore

namespace CollatzConjecture.Ceiling.CriticalForwardScore
open Finset Filter Topology InvariantDensity TaoDensity WeightedSquareRoot BroadClockOrientation SelectedBlockTime WholeOctaveBlocks OrientedHarmonicMass PassageCount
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- Simultaneous lower bound at every later cutoff. -/
theorem spruce_tail (bad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit))
    (J : ℕ) (j : 0 < J) (B : ℝ) :
    ∃ K : ℕ, ∀ N ≥ K, B < ∑ k ∈ Ico J N, spruceRate k / Real.sqrt k := by
  let v (k : ℕ) := spruceRate k / Real.sqrt ((k:ℝ)+1)
  obtain ⟨K,t⟩ := spruce_forward bad ((∑ k ∈ range J, v k)+B)
  refine ⟨J+K,fun N z => ?_⟩
  have b : (∑ k ∈ range J, v k) + B < ∑ k ∈ range N, v k :=
    t.trans_le (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun i _ _ => by unfold spruceRate; positivity))
  rw [← sum_range_add_sum_Ico v (by omega : J ≤ N)] at b
  refine (lt_of_add_lt_add_left b).trans_le (sum_le_sum fun i e => ?_)
  have p := j.trans_le (mem_Ico.mp e).1
  exact div_le_div_of_nonneg_left (by unfold spruceRate; positivity)
    (by positivity) (Real.sqrt_le_sqrt (by linarith))

/-- If either open step fails, the raw, signed, discounted partial sums
diverge uniformly over all choices of the clocks on the finite sample. -/
theorem spruce_signed (bad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit))
    (J : ℕ) (j : 1032 ≤ J) (B : ℝ) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ U M : ℕ → ℕ, (∀ k ∈ Ico J N, SpruceClock k (U k) (M k)) →
      B < ∑ k ∈ Ico J N, spruceScore k (U k) (M k) := by
  obtain ⟨C,c,d⟩ := spruce_bound
  let f (k : ℕ) := C*(1/(k:ℝ)^(1+1/4:ℝ))
  have s : Summable f :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 1+1/4)).mul_left C
  obtain ⟨K,t⟩ := spruce_tail bad J (by omega) ((∑' i, f i)+10*B)
  refine ⟨K,fun N e U M h => ?_⟩
  have z := (t N e).trans_le (sum_le_sum fun k i =>
    d k (U k) (M k) (j.trans (mem_Ico.mp i).1) (h k i))
  rw [sum_add_distrib,← mul_sum _ _ (10:ℝ)] at z
  have y := s.sum_le_tsum (Ico J N) (fun i _ => by unfold f; positivity)
  change (∑' i, f i) + 10*B < (∑ i ∈ Ico J N, f i) + _ at z
  linarith only [z,y]

end CollatzConjecture.Ceiling.CriticalForwardScore

namespace CollatzConjecture.Ceiling.CriticalForwardScore
open Finset Filter Topology InvariantDensity TaoDensity WeightedSquareRoot BroadClockOrientation SelectedBlockTime WholeOctaveBlocks OrientedHarmonicMass PassageCount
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- If the B path reaches 1, every horizon has bounded total score
for that row. The bound can depend on the input. -/
lemma spruce_finish (h : NoNontrivialCycle ∧ NoDivergentOrbit)
    (k U x : ℕ) (u : 0 < k) : ∃ B : ℝ, ∀ M : ℕ, armScore k U M (3*x+2) ≤ B := by
  let v := launch k U (3*x+2)
  obtain ⟨i,t⟩ := (one_short v).mp
    (collatz_of_open_steps h.1 h.2 _ (launched _ _ (by omega)))
  refine ⟨3968*(i:ℝ),fun M => ?_⟩
  have y : TaoDensity.T^[i] v < k^100+1 := by rw [t];have := pow_pos u 100;omega
  have b := blocks_finish (k:=k) (M:=M) (lag_short y) t
  refine (arm_price k U M (by omega : 0 < 3*x+2)).2.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ?_) (by norm_num))
  dsimp only [blockNumber]
  change 64*blockLength k M (launch k U (3*x+2)) ≤ i at b
  split <;> omega

lemma spruce_upper (h : NoNontrivialCycle ∧ NoDivergentOrbit)
    (k U : ℕ) (u : 0 < k) : ∃ B : ℝ, ∀ M : ℕ, broadScore k U M ≤ B := by
  choose B b using (fun x => spruce_finish h k U x u)
  exact ⟨∑ x ∈ broadRows k U, B x,fun M => sum_le_sum (s:=broadRows k U) fun x _ => b x M⟩

end CollatzConjecture.Ceiling.CriticalForwardScore

namespace CollatzConjecture.Ceiling.CriticalForwardScore
open Finset Filter Topology InvariantDensity TaoDensity WeightedSquareRoot BroadClockOrientation SelectedBlockTime WholeOctaveBlocks OrientedHarmonicMass PassageCount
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- The converse uses only finite data and a sufficiently large horizon.
At any fixed k,U the same upper bound works for every later horizon. -/
lemma spruce_small (h : NoNontrivialCycle ∧ NoDivergentOrbit)
    (k U : ℕ) (u : 0 < k) (p : broadHeight k ≤ U) (q : U ≤ k/2)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, SpruceClock k U M ∧ spruceScore k U M ≤ ε := by
  obtain ⟨B,b⟩ := spruce_upper h k U u
  let d := ε * ((2:ℝ)^k * Real.sqrt k)
  have f : 0 < d := by unfold d; positivity
  obtain ⟨V,l⟩ := exists_nat_gt (B/d)
  filter_upwards [eventually_ge_atTop (252+300*U+k+V)] with M z
  have t : k ≤ 8*M^3 := by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) M
    omega
  have m : 0 < M := by omega
  refine ⟨⟨p,q,by omega,Or.inl (by omega),t⟩,?_⟩
  have v : (V:ℝ) ≤ M := by exact_mod_cast (show V ≤ M by omega)
  rw [spruceScore,div_le_iff₀ (by positivity)]
  exact (b M).trans (((div_lt_iff₀ f).mp (l.trans_le v)).le.trans_eq (by unfold d;ring))

end CollatzConjecture.Ceiling.CriticalForwardScore

namespace CollatzConjecture.Ceiling.CriticalForwardScore
open Finset Filter Topology InvariantDensity TaoDensity WeightedSquareRoot BroadClockOrientation SelectedBlockTime WholeOctaveBlocks OrientedHarmonicMass PassageCount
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- A cofinal upper bound on raw finite signed sums, choosing all clocks
again on every finite sample. In the forward implication even one common
horizon works for the entire sample and the upper cost can be one. -/
theorem spruce_test :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ J ≥ 1032, ∃ B : ℝ, ∀ T : ℕ, ∃ N ≥ T, ∃ U M : ℕ → ℕ,
        (∀ k ∈ Ico J N, SpruceClock k (U k) (M k)) ∧
        (∑ k ∈ Ico J N, spruceScore k (U k) (M k)) ≤ B := by
  constructor
  · intro h
    obtain ⟨L,l⟩ := broad_calendar
    let J := L+1032
    refine ⟨J,by unfold J;omega,1,fun N => ?_⟩
    let S := Ico J N
    let ε : ℝ := 1/((S.card:ℝ)+1)
    have t : ∀ᶠ M : ℕ in atTop, ∀ k ∈ S,
        SpruceClock k (broadU k) M ∧ spruceScore k (broadU k) M ≤ ε := by
      refine (eventually_all_finset S).mpr fun k i => ?_
      have j : L+1032 ≤ k := (mem_Ico.mp i).1
      obtain ⟨_,p,q,_⟩ := l k (by omega)
      exact spruce_small h k _ (by omega) p q (by unfold ε;positivity)
    obtain ⟨M,m⟩ := t.exists
    refine ⟨N,le_rfl,broadU,fun _ => M,fun k i => (m k i).1,?_⟩
    refine (sum_le_sum (s:=S) fun k i => (m k i).2).trans ?_
    unfold ε
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity)]
    linarith
  rintro ⟨J,j,B,t⟩
  by_contra f
  obtain ⟨K,r⟩ := spruce_signed f J j B
  obtain ⟨N,n,U,M,h,p⟩ := t K
  exact (r N n U M h).not_ge p

end CollatzConjecture.Ceiling.CriticalForwardScore
