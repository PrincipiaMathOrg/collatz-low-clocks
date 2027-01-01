import Collatz.Community.Ledger.ProgressionErasure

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
# Odd counts on translated intervals with a width cutoff

A form of the translated-interval argument in Anton Shakov's
n-221245c85d, pp. 6-11. Uses the trit comparison in ProgressionErasure.
No assumption on a joint law of two paths.

Write J_i(x) for the number of odd steps among the first i shortcut
steps. Take an interval of M consecutive integers, any p > 0 and
any subset S of that interval on which M*3^J_i / 2^i stays at least
2^(B*p) through date n. For any test 0 <= f <= 1, cedar_interval gives

    sum_{x in S} f(J_n(x))
      <= M * (cedarMean n f + C * (n+1) / p^A).

Here cedarMean averages over the whole 2^n period. The constants B,C
depend only on the arbitrarily chosen natural exponent A. In
particular, the right side is normalized by M, not by the size of S.
No claim of conditional independence or lower estimate on a subset.

Monitor width from date t onwards as well as at the final date. Take
a p-bit block. Erase the resulting progression over t = O_A(p) steps,
remembering both the odd count and the endpoint. The monitor in the
next interval only needs dates from p+t on. Round intervals outwards
to preserve the lower bound. After erasure recurse at date p, not
date p+t. Summing over the p-bit block preserves the full-word law.
-/

namespace CollatzConjecture.Ceiling.TranslatedOddCounts
open Finset Filter Topology ProgressionErasure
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


/-- Average over one exact period of the low parity word. -/
noncomputable def cedarMean (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ x ∈ range (2^n), f (shortcutOddCount n x)) / 2^n

lemma cedar_total (n : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (2^n), f (shortcutOddCount n x) = 2^n * cedarMean n f := by
  rw [cedarMean,mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]

lemma cedar_bounds (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n : ℕ) :
    0 ≤ cedarMean n f ∧ cedarMean n f ≤ 1 := by
  rw [cedarMean]
  refine ⟨div_nonneg (sum_nonneg (fun _ _ => (hf _).1)) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  refine (sum_le_sum (fun _ _ => (hf _).2)).trans ?_
  simp

lemma cedar_period (n j r : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range (2^n), f (shortcutOddCount n (3^j*x+r))) =
      2^n * cedarMean n f := by
  rw [← cedar_total]
  simpa only [shortcutOddCount_mod_pow] using
    gap_perm n j r (fun x => f (shortcutOddCount n x))

lemma cedar_convolve (p n : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (2^p), cedarMean n (fun j => f (shortcutOddCount p x + j)) =
      2^p * cedarMean (p+n) f := by
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^n ≠ 0)
  rw [← mul_assoc, mul_comm ((2:ℝ)^n) ((2:ℝ)^p),← pow_add,← cedar_total]
  have z := track_range 0 (2^n) (2^p) (fun x => f (shortcutOddCount (p+n) x))
  simp only [mul_zero,zero_add,Nat.Ico_zero_eq_range,← pow_add] at z
  rw [z,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← cedar_period n (shortcutOddCount p x) (shortcutStep^[p] x)]
  refine sum_congr rfl fun i _ => ?_
  simp only [shortcutOddCount_add,shortcutOddCount_add_pow,shortcutIterate_add_two_pow_mul]
  rw [Nat.add_comm (shortcutStep^[p] x)]

end CollatzConjecture.Ceiling.TranslatedOddCounts

namespace CollatzConjecture.Ceiling.TranslatedOddCounts
open Finset Filter Topology ProgressionErasure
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


/-- Record only paths whose unrounded interval width is still at least K
at each date from t on, and in any case at the final date. -/
def CedarSafe (t K W n x : ℕ) : Prop :=
  ∀ i ≤ n, t ≤ i ∨ i=n → K * 2^i ≤ W*3^shortcutOddCount i x

noncomputable def cedarKeep (t K W n : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  if CedarSafe t K W n x then f (shortcutOddCount n x) else 0

lemma cedar_nonneg (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (t K W n x : ℕ) :
    0 ≤ cedarKeep t K W n f x ∧ cedarKeep t K W n f x ≤ 1 := by
  unfold cedarKeep
  split
  · exact hf _
  · exact ⟨le_rfl,zero_le_one⟩

lemma cedar_shift (h : CedarSafe t K M (p+n) x)
    (w : M*3^shortcutOddCount p x ≤ (2:ℕ)^p*L) :
    CedarSafe t K L n (shortcutStep^[p] x) := by
  intro i hi q
  have b := h (p+i) (by omega) (by omega)
  rw [shortcutOddCount_add,pow_add,pow_add] at b
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^p)
  calc
    _ = K*(2^p*2^i) := by ring
    _ ≤ _ := b
    _ = M*3^shortcutOddCount p x * 3^shortcutOddCount i (shortcutStep^[p] x) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ w
    _ = _ := by ring

lemma cedar_width (h : CedarSafe t (2^t*K) M n x) : K ≤ M := by
  let i := min t n
  have b := h i (by unfold i; omega) (by unfold i; omega)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^i)
  have c : 3^i ≤ 2^t*2^i := calc
    _ ≤ 4^i := Nat.pow_le_pow_left (by decide) _
    _ = 2^i*2^i := by rw [← mul_pow]; norm_num
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (min_le_left ..))
  calc
    _ ≤ _ := Nat.mul_le_mul_right K c
    _ = 2^t*K*2^i := by ring
    _ ≤ _ := b
    _ ≤ M*3^i := Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) (shortcutOddCount_le i x))
    _ = _ := Nat.mul_comm ..

end CollatzConjecture.Ceiling.TranslatedOddCounts

namespace CollatzConjecture.Ceiling.TranslatedOddCounts
open Finset Filter Topology ProgressionErasure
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


/-- We can test every width from date t onwards from just the
number of odd steps and the terminal point at date t. -/
noncomputable def cedarTest (t K W n : ℕ) (f : ℕ → ℝ) (j y : ℕ) : ℝ :=
  if ∀ i ≤ n, K * 2^(t+i) ≤ W*3^(j+shortcutOddCount i y)
  then f (j+shortcutOddCount n y) else 0

lemma cedar_test_le (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (t K W n j y : ℕ) :
    |cedarTest t K W n f j y| ≤ 1 := by
  unfold cedarTest
  split
  · rw [abs_of_nonneg (hf _).1]
    exact (hf _).2
  · norm_num

lemma cedar_test (t K W n x : ℕ) (f : ℕ → ℝ) :
    cedarTest t K W n f (shortcutOddCount t x) (shortcutStep^[t] x) =
      cedarKeep t K W (t+n) f x := by
  have e : CedarSafe t K W (t+n) x ↔
      ∀ i ≤ n, K * 2^(t+i) ≤ W*3^(shortcutOddCount t x +
          shortcutOddCount i (shortcutStep^[t] x)) := by
    constructor
    · intro h i u
      rw [← shortcutOddCount_add]
      exact h (t+i) (by omega) (by omega)
    · intro h i u v
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ i by omega)
      rw [shortcutOddCount_add]
      exact h l (by omega)
  simp only [cedarTest,cedarKeep,e,shortcutOddCount_add]

lemma cedar_cover (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (w : M*3^shortcutOddCount p x ≤ (2:ℕ)^p*L) :
    cedarKeep t K M (p+n) f x ≤ cedarKeep t K L n
      (fun j => f (shortcutOddCount p x+j)) (shortcutStep^[p] x) := by
  unfold cedarKeep
  split
  · rename_i h
    rw [ite_eq_left (cedar_shift h w),shortcutOddCount_add]
  · split
    · exact (hf _).1
    · exact le_rfl

end CollatzConjecture.Ceiling.TranslatedOddCounts

namespace CollatzConjecture.Ceiling.TranslatedOddCounts
open Finset Filter Topology ProgressionErasure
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


lemma cedar_align {P Q : ℕ} (u : 0 < P) (w : P*Q ≤ M) (z : ℕ) :
    ∃ a U : ℕ, 0 < U ∧ Q ≤ U ∧ M ≤ P*U ∧ P*U ≤ M+2*P ∧
      Ico z (z+M) ⊆ Ico (P*a) (P*(a+U)) := by
  have v := Nat.div_add_mod M P
  have h := Nat.div_add_mod z P
  have c := Nat.mod_lt M u
  have d := Nat.mod_lt z u
  refine ⟨z/P,M/P+2,by positivity,?_,?_,?_,?_⟩
  · have l := (Nat.le_div_iff_mul_le u).mpr (show Q*P ≤ M by rwa [mul_comm])
    omega
  · rw [mul_add,mul_comm P 2]
    omega
  · rw [mul_add,mul_comm P 2]
    omega
  · intro x hx
    rw [mem_Ico] at hx ⊢
    rw [mul_add,mul_add,mul_comm P 2]
    omega

lemma cedar_padding {P Q : ℕ} (q : 0 < Q) (w : P*Q ≤ M) (v : P*U ≤ M+2*P)
    (hy : 0 ≤ Y) (a : X ≤ M) (b : X ≤ ((P:ℝ)*U)*Y) : X ≤ (M:ℝ)*(Y+2/Q) := by
  rcases le_total 1 Y with h|h
  · exact a.trans (le_mul_of_one_le_right (by positivity)
      (h.trans (le_add_of_nonneg_right (by positivity))))
  have e : (P:ℝ)*Q ≤ M := by exact_mod_cast w
  have d : (P:ℝ)*U ≤ (M:ℝ)+2*P := by exact_mod_cast v
  have c : (2:ℝ)*P ≤ M*(2/(Q:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [e]
  nlinarith only [b,c,mul_le_mul_of_nonneg_right d hy,
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg P : (0:ℝ) ≤ P)]

end CollatzConjecture.Ceiling.TranslatedOddCounts

namespace CollatzConjecture.Ceiling.TranslatedOddCounts
open Finset Filter Topology ProgressionErasure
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


lemma cedar_short (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (t K M n z : ℕ) :
    ∑ x ∈ Ico z (z+M), cedarKeep t K M n f x ≤ M := by
  refine (sum_le_sum (fun x _ => (cedar_nonneg hf t K M n x).2)).trans ?_
  simp

lemma cedar_padding_sum {P Q : ℕ} (u : 0 < P) (q : 0 < Q) (w : P*Q ≤ M)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hy : 0 ≤ Y)
    (g : ∀ a U : ℕ, 0 < U → Q ≤ U → M ≤ P*U →
        ∑ x ∈ Ico (P*a) (P*(a+U)), cedarKeep t K M n f x ≤ ((P:ℝ)*U)*Y) :
    ∑ x ∈ Ico z (z+M), cedarKeep t K M n f x ≤ (M:ℝ)*(Y+2/Q) := by
  obtain ⟨a,U,hU,l,h,v,j⟩ := cedar_align u w z
  exact cedar_padding q w v hy (cedar_short hf ..)
    ((sum_le_sum_of_subset_of_nonneg j (fun x _ _ => (cedar_nonneg hf ..).1)).trans
      (g a U hU l h))

lemma cedar_base {Q : ℕ} (q : 0 < Q) (w : 2^n*Q ≤ M)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ∑ x ∈ Ico z (z+M), cedarKeep t K M n f x ≤ (M:ℝ)*(cedarMean n f+2/Q) := by
  apply cedar_padding_sum (by positivity) q w hf (cedar_bounds hf n).1
  intro a U _ _ _
  rw [track_range]
  calc
    _ ≤ ∑ x ∈ range (2^n), ∑ _i ∈ range U, f (shortcutOddCount n x) := by
      refine sum_le_sum (fun x _ => sum_le_sum fun i _ => ?_)
      unfold cedarKeep
      split
      · rw [shortcutOddCount_add_pow]
      · exact (hf _).1
    _ = _ := by
      simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum,cedar_total]
      push_cast
      ring

end CollatzConjecture.Ceiling.TranslatedOddCounts

namespace CollatzConjecture.Ceiling.TranslatedOddCounts
open Finset Filter Topology ProgressionErasure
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


lemma cedar_low (a U p t : ℕ) (g : ℕ → ℝ) :
    (∑ z ∈ Ico (2^(p+t)*a) (2^(p+t)*(a+U)), g z) =
    ∑ x ∈ range (2^p), ∑ b ∈ Ico (2^t*a) (2^t*(a+U)), g (x+2^p*b) := by
  rw [pow_add,mul_assoc,mul_assoc,mul_add (2^t),track_range]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]

lemma cedar_row (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (w : M ≤ 2^(p+t)*U) (a K n x : ℕ) :
    (∑ b ∈ Ico (2^t*a) (2^t*(a+U)), cedarKeep t K M (p+(t+n)) f (x+2^p*b)) ≤
      trackSum t (shortcutOddCount p x) (shortcutStep^[p] x) a U
        (cedarTest t K (3^shortcutOddCount p x*(2^t*U)) n (fun j => f (shortcutOddCount p x+j))) := by
  unfold trackSum
  refine sum_le_sum fun b _ => ?_
  rw [cedar_test]
  have v : M*3^shortcutOddCount p (x+2^p*b) ≤ 2^p*(3^shortcutOddCount p x*(2^t*U)) := by
    rw [shortcutOddCount_add_pow]
    refine (Nat.mul_le_mul_right _ w).trans_eq ?_
    rw [pow_add]
    ring
  refine (cedar_cover hf v).trans_eq ?_
  simp only [shortcutOddCount_add_pow,shortcutIterate_add_two_pow_mul]
  rw [Nat.add_comm (shortcutStep^[p] x)]

lemma cedar_full (t K j n a U : ℕ) (f : ℕ → ℝ) :
    trackFull t j a U (cedarTest t K (3^j*(2^t*U)) n f) =
    ∑ x ∈ Ico (3^j*(2^t*a)) (3^j*(2^t*a)+3^j*(2^t*U)),
      cedarKeep t K (3^j*(2^t*U)) (t+n) f x := by
  rw [trackFull,mul_add,mul_add]
  exact sum_congr rfl fun x _ => cedar_test ..

end CollatzConjecture.Ceiling.TranslatedOddCounts

namespace CollatzConjecture.Ceiling.TranslatedOddCounts
open Finset Filter Topology ProgressionErasure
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


def CedarErase (p t : ℕ) (e : ℝ) : Prop :=
  ∀ j r a U : ℕ, j ≤ p → r ≤ 3*3^j → 0 < U →
    ∀ F : ℕ → ℕ → ℝ, (∀ i y, |F i y| ≤ 1) →
      |trackSum t j r a U F - trackFull t j a U F / 3^j| ≤
        (e * U + 20)*2^t

lemma cedar_available (A : ℕ) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < B ∧ 0 < C ∧ ∀ p : ℕ, 0 < p →
      CedarErase p (B*p) (C/(p:ℝ)^A) := by
  obtain ⟨B,C,hB,hC,h⟩ := track_erase A
  refine ⟨B,C,hB,hC,?_⟩
  intro p hp j r a U s v u F w
  refine (h (B*p) j r a U 3 (by positivity) (Nat.mul_le_mul_left _ s) u (by decide)
    v F w).trans ?_
  have l : (p:ℝ) ≤ (↑(B*p) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left p hB
  norm_num only [Nat.cast_ofNat,show (4:ℝ)*(3+2)=20 by norm_num]
  gcongr

lemma cedar_start {x p : ℕ} (u : x < 2^p) :
    shortcutStep^[p] x ≤ 3*3^shortcutOddCount p x := by
  have c := track_image (p:=0) (K:=1) (r:=0) u (by simp)
  simpa using c.le

lemma cedar_price {Q : ℕ} (q : 0 < Q) (w : Q ≤ U)
    (a : |X-Y/3^j| ≤ (ε*U+20)*2^t)
    (b : Y ≤ (3^j*(2^t*(U:ℝ)))*Z) :
    X ≤ 2^t*(U:ℝ)*(Z+(ε+20/Q)) := by
  have s : Y/3^j ≤ 2^t*(U:ℝ)*Z := by
    rw [div_le_iff₀ (by positivity)]
    exact b.trans_eq (by ring)
  have l : (20:ℝ) ≤ U*(20/(Q:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [show (Q:ℝ) ≤ U by exact_mod_cast w]
  linarith only [(abs_le.mp a).2,s,mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (2:ℝ)^t)]

end CollatzConjecture.Ceiling.TranslatedOddCounts

namespace CollatzConjecture.Ceiling.TranslatedOddCounts
open Finset Filter Topology ProgressionErasure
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


def CedarLaw (t K n : ℕ) (d : ℝ) : Prop :=
  ∀ M z : ℕ, ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
    ∑ x ∈ Ico z (z+M), cedarKeep t K M n f x ≤ (M:ℝ)*(cedarMean n f+d)

lemma cedar_pull {Q : ℕ} (h : CedarErase p t ε) (g : CedarLaw t K (t+n) δ)
    (u : x < 2^p) (q : 0 < Q) (v : Q ≤ U)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (w : M ≤ 2^(p+t)*U) (a : ℕ) :
    (∑ b ∈ Ico (2^t*a) (2^t*(a+U)), cedarKeep t K M (p+(t+n)) f (x+2^p*b)) ≤
      2^t*(U:ℝ)*((cedarMean (t+n) (fun j => f (shortcutOddCount p x+j))+δ)+(ε+20/Q)) := by
  let j := shortcutOddCount p x
  let f' (i : ℕ) := f (j+i)
  let W := 3^j*(2^t*U)
  have f₁ : ∀ i, 0 ≤ f' i ∧ f' i ≤ 1 := fun i => hf _
  refine (cedar_row hf w a K n x).trans ?_
  refine cedar_price q v (h j _ a U (shortcutOddCount_le p x) (cedar_start u)
    (q.trans_le v) (cedarTest t K W n f') (cedar_test_le f₁ t K W n)) ?_
  unfold W
  rw [cedar_full]
  have e := g W (3^j*(2^t*a)) f' f₁
  unfold W at e
  push_cast at e
  exact e

lemma cedar_collect {Q : ℕ} (h : CedarErase p t ε) (g : CedarLaw t K (t+n) δ)
    (q : 0 < Q) (v : Q ≤ U) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (w : M ≤ 2^(p+t)*U) (a : ℕ) :
    (∑ x ∈ Ico (2^(p+t)*a) (2^(p+t)*(a+U)), cedarKeep t K M (p+(t+n)) f x) ≤
      ((↑(2^(p+t) : ℕ):ℝ)*U)*(cedarMean (p+(t+n)) f+δ+(ε+20/Q)) := by
  rw [cedar_low]
  refine (sum_le_sum (fun x hx => cedar_pull h g (mem_range.mp hx) q v hf w a)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,cedar_convolve]
  simp only [sum_const,card_range,nsmul_eq_mul]
  push_cast
  rw [pow_add]
  ring

end CollatzConjecture.Ceiling.TranslatedOddCounts

namespace CollatzConjecture.Ceiling.TranslatedOddCounts
open Finset Filter Topology ProgressionErasure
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


lemma cedar_exact {Q : ℕ} (h : CedarErase p t ε) (e₀ : 0 ≤ ε) (p₀ : 0 < p) (q : 0 < Q)
    (n : ℕ) :
    CedarLaw t (2^t*(2^(p+t)*Q)) n (((n:ℝ)+1)*(ε+22/Q)) := by
  let K := 2^t*(2^(p+t)*Q)
  have e : 0 ≤ ε + 22/(Q:ℝ) := by positivity
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M z f hf
    by_cases w : 2^(p+t)*Q ≤ M
    · rcases le_total n (p+t) with l|l
      · have d : 2^n*Q ≤ M :=
          (Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide) l)).trans w
        refine (cedar_base q d hf).trans (mul_le_mul_of_nonneg_left
          (add_le_add_right ?_ _) (Nat.cast_nonneg _))
        have g : 2/(Q:ℝ) ≤ 22/Q := by gcongr; norm_num
        linarith only [g,e₀,mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) e]
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
        let δ := ((↑(t+r):ℝ)+1)*(ε+22/Q)
        have g : CedarLaw t K (t+r) δ := ih (t+r) (by omega)
        let Y := cedarMean (p+(t+r)) f + δ + (ε+20/Q)
        have y : 0 ≤ Y := by
          have b := (cedar_bounds hf (p+(t+r))).1
          unfold Y δ
          positivity
        rw [Nat.add_assoc]
        refine (cedar_padding_sum (by positivity) q w hf y (fun a U _ v w =>
          cedar_collect h g q v hf w a)).trans
            (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        have c : (1:ℝ) ≤ p := by exact_mod_cast p₀
        unfold Y δ
        push_cast
        linarith only [mul_le_mul_of_nonneg_right c e,
          show 20/(Q:ℝ)+2/Q = 22/Q by ring]
    · have a (x : ℕ) : cedarKeep t K M n f x = 0 := by
        exact ite_eq_right (fun b => w (cedar_width b))
      change ∑ x ∈ Ico z (z+M), cedarKeep t K M n f x ≤ _
      simp only [a,sum_const_zero]
      have g := (cedar_bounds hf n).1
      positivity

end CollatzConjecture.Ceiling.TranslatedOddCounts

namespace CollatzConjecture.Ceiling.TranslatedOddCounts
open Finset Filter Topology ProgressionErasure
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


lemma cedar_size (A B p : ℕ) :
    2^(B*p)*(2^(p+B*p)*(p:ℕ)^A) ≤ 2^((2*B+1+A)*p) := by
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=p)).le A))).trans_eq ?_
  rw [← pow_mul,← pow_add,← pow_add]
  congr 1
  ring

/-- Translated intervals with a lower cutoff on the effective width.
Any subset of paths surviving that cutoff is allowed, and the bound
uses the original interval length, not the size of the subset. -/
theorem cedar_interval (A : ℕ) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < B ∧ 0 < C ∧ ∀ p : ℕ, 0 < p → ∀ n z M : ℕ,
    ∀ S : Finset ℕ, S ⊆ Ico z (z+M) →
    (∀ x ∈ S, ∀ i ≤ n, 2^(B*p+i) ≤ M*3^shortcutOddCount i x) →
    ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
    (∑ x ∈ S, f (shortcutOddCount n x)) ≤
      (M:ℝ)*(cedarMean n f+((n:ℝ)+1)*(C/(p:ℝ)^A)) := by
  obtain ⟨B,C,hB,hC,g⟩ := cedar_available A
  refine ⟨2*B+1+A,C+22,by positivity,by positivity,?_⟩
  intro p hp n z M S s u f hf
  let K := 2^(B*p)*(2^(p+B*p)*p^A)
  have v (x : ℕ) (l : x ∈ S) : CedarSafe (B*p) K M n x := by
    intro i hi _
    refine (Nat.mul_le_mul_right _ (cedar_size A B p)).trans ?_
    rw [← pow_add]
    exact u x l i hi
  have b := cedar_exact (g p hp) (by positivity) hp (by positivity : 0 < p^A) n M z f hf
  have h : (∑ x ∈ S, f (shortcutOddCount n x)) =
      ∑ x ∈ S, cedarKeep (B*p) K M n f x := by
    refine sum_congr rfl fun x l => ?_
    rw [cedarKeep,ite_eq_left (v x l)]
  rw [h]
  refine (sum_le_sum_of_subset_of_nonneg s (fun x _ _ => (cedar_nonneg hf ..).1)).trans ?_
  push_cast at b
  rw [add_div]
  exact b

end CollatzConjecture.Ceiling.TranslatedOddCounts
