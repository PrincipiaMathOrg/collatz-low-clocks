import Collatz.Community.Ledger.DyadicClassTwoBalance
import Collatz.Community.Ledger.EntrancePeakBounds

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
# The two rational class-2 scores on the ordinary cut graph

Real-graph application of n-8be38715a5. For H >= 9232, mark
either escape from the box or failure to reach 1 inside it.
Use the dyadic level of the square and L = ((H / 2) + 1) / 3.

* spandex_witness. A marked x with 600 x^4 <= H forces
  score at least 1/(9 x^2).
* spandex_upper. If all positive starts up to K are clear and
  600 K^4 <= H then the absolute score is at most 4/K.
* spandex_bounded, spandex_complete. Arbitrarily small
  one-sided readings at unbounded heights characterize
  absence of divergence and the Collatz conjecture respectively.

An upper bound giving such readings remains open.
-/

namespace CollatzConjecture.Ceiling.ClassTwoSignCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors EntrancePeakBounds SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

variable {W₀ : ℕ → ℕ → Prop}

/-- A direct bounded check of the short initial segment used by the sign test. -/
def spandexCheck (H : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x ≤ H ∧ x = 1)
  | t+1, x => decide (x ≤ H) && (decide (x = 1) || spandexCheck H t (collatzStep x))

lemma spandex_inside (p : spandexCheck H t x = true) : Inside H x 1 := by
  induction t generalizing x with
  | zero =>
    simp only [spandexCheck,decide_eq_true_eq] at p
    rw [← p.2]
    exact Inside.refl p.1
  | succ t ih =>
    simp only [spandexCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at p
    rcases p with ⟨v,e|e⟩
    · rw [← e]
      exact Inside.refl v
    have d := ih e
    have w : collatzStep x ≤ H := by
      obtain ⟨i,_,h⟩ := d
      exact h 0 (Nat.zero_le i)
    exact (Inside.step v w).trans d

set_option maxHeartbeats 1600000 in
theorem spandex_checked : ∀ x ≤ 63, 0 < x → spandexCheck 9232 130 x = true := by
  decide +kernel

lemma spandex_clear (p : 9232 ≤ H) (q : 0 < x) (t : x < 64) : Inside H x 1 :=
  (spandex_inside (spandex_checked x (by omega) q)).mono p

end CollatzConjecture.Ceiling.ClassTwoSignCriterion

namespace CollatzConjecture.Ceiling.ClassTwoSignCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors EntrancePeakBounds SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

variable {W₀ : ℕ → ℕ → Prop}

variable {full : Bool}

lemma spandex_home (a : 4 ≤ H) : SilesiaGood full H 1 := by
  refine ⟨fun i => ?_,fun _ => ⟨0,rfl⟩⟩
  rcases iterate_one_mem i with v|v|v <;> omega

lemma spandex_full (a : 4 ≤ H) :
    SilesiaGood true H x ↔ Inside H x 1 := by
  constructor
  · intro h
    obtain ⟨i,u⟩ := h.2 rfl
    exact ⟨i,u,fun j _ => h.1 j⟩
  exact silesia_low (spandex_home a)

noncomputable def spandexMark (full : Bool) (H x : ℕ) : ℝ :=
  if 0 < x ∧ ¬SilesiaGood full H x then 1 else 0

def spandexL (H : ℕ) := (H/2+1)/3

noncomputable def spandexRaw (full : Bool) (H : ℕ) :=
  petershamRaw (spandexMark full H) (spandexL H)

lemma spandex_short (v : x < 3*spandexL H) (w : T x < 3*spandexL H) :
    Inside H x (T x) := by
  unfold spandexL at *
  have g : x ≤ H := by omega
  rcases Nat.even_or_odd x with e|e
  · have a : T x = collatzStep x := by rw [T,collatzStep,ite_eq_left e,ite_eq_left e]
    rw [a] at w ⊢
    exact Inside.step g (by omega)
  have m : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr e),T_odd e]
  have r : collatzStep (collatzStep x)=T x := by rw [m]; simp [collatzStep]
  have b := Inside.step g (by omega : collatzStep x ≤ H)
  have d := Inside.step (by omega : collatzStep x ≤ H)
    (by omega : collatzStep (collatzStep x) ≤ H)
  rw [r] at d
  exact b.trans d

lemma spandex_test (full : Bool) (a : 9232 ≤ H) :
    PetershamTest (spandexMark full H) (3*spandexL H) := by
  constructor
  · intro x
    unfold spandexMark
    split <;> norm_num
  · intro x
    unfold spandexMark
    split <;> norm_num
  · intro x w
    exact ite_eq_right fun p => p.2
      (silesia_low (spandex_home (by omega)) (spandex_clear a p.1 w))
  intro x v w
  have g := spandex_short v w
  have t : SilesiaGood full H (T x) ↔ SilesiaGood full H x := by
    refine ⟨fun z => silesia_low z g,fun z => silesia_tail z ?_⟩
    obtain ⟨i,d,_⟩ := g
    exact ⟨i,d⟩
  have b : 0 < T x ↔ 0 < x := by
    obtain ⟨i,d,_⟩ := g
    constructor
    · contrapose!
      intro z
      rw [show x = 0 by omega]
      norm_num [T]
    intro p
    rw [← d]
    exact iterate_collatzStep_pos p i
  simp only [spandexMark,b,t]

end CollatzConjecture.Ceiling.ClassTwoSignCriterion

namespace CollatzConjecture.Ceiling.ClassTwoSignCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors EntrancePeakBounds SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

variable {W₀ : ℕ → ℕ → Prop}

lemma spandex_growth (a : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n,a using Nat.le_induction with
  | base => decide
  | succ n a ih => rw [pow_succ 2 n]; nlinarith

lemma spandex_square (p : 81 ≤ L) :
    petershamLevel (3*L)^2 ≤ 27*L := by
  have t : 4 ≤ Nat.log 2 (3*L) := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using
      (Nat.log_mono_right (b:=2) (show 2^4 ≤ 3*L by omega))
  have a := (spandex_growth t).trans (Nat.pow_log_le_self _ (by omega))
  have b := petersham_log (by omega : 0 < 3*L)
  have w := Nat.pow_le_pow_left (show petershamLevel (3*L) ≤ 3*Nat.log 2 (3*L)
    by omega) 2
  rw [mul_pow] at w
  omega

lemma spandex_cost (p : 81 ≤ L) (v : 100*x^4 ≤ L) (u : 0 < x) :
    (petershamLevel (3*L):ℝ)/(5*(L:ℝ)) ≤ 1/(9*(x:ℝ)^2) := by
  have p' : 9*x^2*petershamLevel (3*L) ≤ 5*L := by
    have d := Nat.mul_le_mul v (spandex_square p)
    by_contra! h
    have a := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    nlinarith
  field_simp
  have a : (9:ℝ)*x^2*petershamLevel (3*L) ≤ 5*L := by exact_mod_cast p'
  linarith

variable {full : Bool}

lemma spandex_odd (u : 0 < x) (q : x ≤ H) (h : ¬SilesiaGood full H x) :
    ∃ y ≤ x, Odd y ∧ ¬SilesiaGood full H y := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.even_or_odd x with ⟨z,e⟩|o
    · have c : collatzStep x = z := by
        rw [show x = 2*z by omega]
        simp [collatzStep]
      have k := Inside.step q (by omega : collatzStep x ≤ H)
      rw [c] at k
      have t : ¬SilesiaGood full H z := fun g => h (silesia_low g k)
      obtain ⟨y,d,o,s⟩ := ih z (by omega) (by omega) (by omega) t
      exact ⟨y,by omega,o,s⟩
    exact ⟨x,le_rfl,o,h⟩

end CollatzConjecture.Ceiling.ClassTwoSignCriterion

namespace CollatzConjecture.Ceiling.ClassTwoSignCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors EntrancePeakBounds SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

variable {full : Bool}

theorem spandex_witness (a : 9232 ≤ H) (q : 0 < x)
    (u : 600*x^4 ≤ H) (v : ¬SilesiaGood full H x) :
    1/(9*(x:ℝ)^2) ≤ spandexRaw full H := by
  have t : 81 ≤ spandexL H := by unfold spandexL; omega
  have e : 100*x^4 ≤ spandexL H := by unfold spandexL; omega
  have g : x ≤ x^4 := Nat.le_self_pow (by decide) _
  obtain ⟨y,d,o,s⟩ := spandex_odd q (by omega : x ≤ H) v
  have yp : 0 < y := by rw [Nat.odd_iff] at o; omega
  have m : spandexMark full H y = 1 := ite_eq_left ⟨yp,s⟩
  have b := petersham_bill (spandex_test full a) le_rfl t o
    (by omega : y < 2*spandexL H)
  rw [m] at b
  have c : 1/(x:ℝ)^2 ≤ 1/(y:ℝ)^2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_left d 2)
  have f : 1/(9*(x:ℝ)^2) = 1/9*(1/(x:ℝ)^2) := by
    rw [div_mul_eq_div_div]; ring
  unfold spandexRaw
  linarith only [f,c,b,spandex_cost t e q]

/-- Every unbounded sequence of nonpositive readings clears all
fixed starts. No speed of divergence of the heights is assumed. -/
theorem spandex_cofinal (v : ∀ M : ℕ, ∃ H ≥ M, spandexRaw full H ≤ 0)
    (p : 0 < x) : ∃ H, SilesiaGood full H x := by
  obtain ⟨H,d,q⟩ := v (max 9232 (600*x^4))
  refine ⟨H,?_⟩
  by_contra n
  exact (not_lt.mpr ((spandex_witness (by omega) p (by omega) n).trans q)) (by positivity)

theorem spandex_escape (v : ∀ M : ℕ, ∃ H ≥ M, spandexRaw false H ≤ 0) :
    NoDivergentOrbit := by
  intro x p
  obtain ⟨H,h⟩ := spandex_cofinal v p
  exact ⟨H,h.1⟩

theorem spandex_collatz (v : ∀ M : ℕ, ∃ H ≥ M, spandexRaw true H ≤ 0) :
    ∀ x : ℕ, 0 < x → ∃ t, collatzStep^[t] x = 1 := by
  intro x p
  obtain ⟨H,h⟩ := spandex_cofinal v p
  exact h.2 rfl

end CollatzConjecture.Ceiling.ClassTwoSignCriterion

namespace CollatzConjecture.Ceiling.ClassTwoSignCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors EntrancePeakBounds SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

variable {W₀ : ℕ → ℕ → Prop}

lemma spandex_odd_mass (h : PetershamTest f N) (p : 3*L ≤ N) :
    petershamOdd f L = mousselineW f 0 (2*L) - mousselineW f 0 L/4 := by
  induction L with
  | zero => simp [petershamOdd,mousselineW]
  | succ L ih =>
    have e : f L = f (2*L) := by
      simpa only [T_even] using h.stable (2*L) (by omega) (by rw [T_even]; omega)
    rw [petershamOdd,sum_range_succ,← petershamOdd,ih (by omega)]
    have a := petersham_split f L
    rw [← e] at a
    push_cast at a
    linarith only [a,mousseline_next f L]

lemma spandex_below (h : PetershamTest f N) (p : 3*L ≤ N) (t : 0 < K)
    (u : 100*K^4 ≤ L) (v : ∀ x ≤ K, f x = 0) :
    petershamOdd f L ≤ 1/(K:ℝ) := by
  have g : K ≤ K^4 := Nat.le_self_pow (by decide) _
  have a : mousselineW f 0 (K+1) = 0 := by
    refine sum_eq_zero fun x m => ?_
    have d := (mem_Ico.mp m).2
    rw [v x (by omega),zero_div]
  have b := petersham_rim h (by omega : 2 ≤ K+1) (by omega : K+1 ≤ 2*L)
  rw [Nat.cast_succ,add_sub_cancel_right] at b
  rw [spandex_odd_mass h p,← mousseline_add f (Nat.zero_le (K+1)) (by omega : K+1 ≤ 2*L),a]
  have z : 0 ≤ mousselineW f 0 L :=
    sum_nonneg fun _ _ => div_nonneg (h.pos _) (by positivity)
  have e : (0:ℝ) ≤ 1/(((2*L:ℕ):ℝ)-1) :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ 2*L by omega)))
  linarith only [b,z,e]

lemma spandex_top (h : PetershamTest f N) (t : 81 ≤ L) :
    petershamEdge f L ≤ petershamLevel (3*L)/(5*(L:ℝ)) + 1/(L:ℝ) := by
  have a : 0 ≤ mousselineW (petershamMark f) (2*L) (3*L) := by
    refine sum_nonneg fun x _ => div_nonneg ?_ (by positivity)
    exact mul_nonneg (Nat.cast_nonneg _) (h.pos _)
  have b : mousselineW (petershamMark f) L (2*L) ≤
      petershamLevel (3*L)*mousselineW f L (2*L) := by
    unfold mousselineW
    rw [mul_sum]
    refine sum_le_sum fun x v => ?_
    have q := (mem_Ico.mp v).2
    have i : petershamLevel x ≤ petershamLevel (3*L) :=
      Nat.log_mono_right (Nat.pow_le_pow_left (by omega : x ≤ 3*L) 2)
    rw [petershamMark,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i) (h.pos _)) (by positivity)
  have c := petersham_rim h (by omega : 2 ≤ L) (by omega : L ≤ 2*L)
  have e : (81:ℝ) ≤ L := by exact_mod_cast t
  have d : 0 < (L:ℝ)-1 := by linarith
  have d₂ : (0:ℝ) < L*2-1 := by linarith
  have d₃ : (0:ℝ) < 2*L-1 := by linarith
  have w : mousselineW f L (2*L) ≤ (3:ℝ)/5*(1/L) := by
    refine c.trans ?_
    push_cast
    field_simp
    nlinarith
  have v := b.trans (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (petershamLevel (3*L))))
  have u : (petershamLevel (3*L):ℝ)/(5*(L:ℝ)) =
      (petershamLevel (3*L):ℝ) * (3/5*(1/(L:ℝ)))/3 := by rw [div_mul_eq_div_div]; ring
  unfold petershamEdge
  rw [u]
  linarith only [v,w,a,show 0 ≤ 1/(L:ℝ) by positivity]

end CollatzConjecture.Ceiling.ClassTwoSignCriterion

namespace CollatzConjecture.Ceiling.ClassTwoSignCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors EntrancePeakBounds SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

variable {W₀ : ℕ → ℕ → Prop}

variable {full : Bool}

theorem spandex_upper (a : 9232 ≤ H) (p : 0 < K) (u : 600*K^4 ≤ H)
    (v : ∀ x ≤ K, 0 < x → SilesiaGood full H x) :
    |spandexRaw full H| ≤ 4/(K:ℝ) := by
  let L := spandexL H
  have t : 81 ≤ L := by unfold L spandexL; omega
  have e : 100*K^4 ≤ L := by unfold L spandexL; omega
  have j : K ≤ L := (Nat.le_self_pow (by decide : 4 ≠ 0) K).trans (by omega)
  have f : ∀ x ≤ K, spandexMark full H x = 0 :=
    fun x d => ite_eq_right fun g => g.2 (v x d g.1)
  have h := spandex_test full a
  obtain ⟨i,l⟩ := petersham_sandwich h (le_refl (3*L))
  have b := spandex_below h (le_refl (3*L)) p e f
  have d := spandex_cost t e p
  have w : 1/(9*(K:ℝ)^2) ≤ 1/(K:ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast (show K ≤ 9*K^2 by nlinarith))
  have r : 1/(L:ℝ) ≤ 1/(K:ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast j)
  have z : 0 ≤ petershamOdd (spandexMark full H) L :=
    sum_nonneg fun _ _ => div_nonneg (h.pos _) (by positivity)
  change |petershamRaw (spandexMark full H) L| ≤ _
  rw [show 4/(K:ℝ) = 4*(1/(K:ℝ)) by ring, abs_le]
  constructor <;> linarith only [i,l,b,d,w,r,z,spandex_top h t,petersham_cost h t]

lemma spandex_all (h : ∀ x, 0 < x → ∃ H, SilesiaGood full H x) (K : ℕ) :
    ∃ B, ∀ H ≥ B, ∀ x ≤ K, 0 < x → SilesiaGood full H x := by
  induction K with
  | zero => exact ⟨0,fun _ _ _ a b => False.elim (by omega)⟩
  | succ K ih =>
    obtain ⟨B,w⟩ := ih
    obtain ⟨A,u⟩ := h (K+1) (by omega)
    refine ⟨max B A,fun H p x v e => ?_⟩
    rcases eq_or_lt_of_le v with rfl|b
    · exact ⟨fun i => (u.1 i).trans (by omega),u.2⟩
    exact w _ (by omega) _ (by omega) e

end CollatzConjecture.Ceiling.ClassTwoSignCriterion

namespace CollatzConjecture.Ceiling.ClassTwoSignCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors EntrancePeakBounds SignedClassTwoSeed QuadraticClassTwoSeed DyadicClassTwoBalance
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

variable {W₀ : ℕ → ℕ → Prop}

variable {full : Bool}

theorem spandex_limit (h : ∀ x, 0 < x → ∃ H, SilesiaGood full H x) :
    Tendsto (spandexRaw full) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨K,k⟩ := exists_nat_gt (4/ε)
  have p : 0 < K := by exact_mod_cast lt_trans (show (0:ℝ) < 4/ε by positivity) k
  obtain ⟨B,hB⟩ := spandex_all h K
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop 9232,
    eventually_ge_atTop (600*K^4)] with H b a u
  rw [Real.dist_eq,sub_zero]
  refine (spandex_upper a p u (hB H b)).trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ e] at k
  linarith

/-- A one-sided test, with no assumption that the score has a limit. -/
def SpandexSmall (full : Bool) :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ H ≥ M, spandexRaw full H < ε

theorem spandex_small : SpandexSmall full ↔ ∀ x, 0 < x → ∃ H, SilesiaGood full H x := by
  constructor
  · intro h x p
    obtain ⟨H,d,q⟩ := h (1/(9*(x:ℝ)^2)) (by positivity) (max 9232 (600*x^4))
    exact ⟨H,by_contra fun n => (not_lt.mpr (spandex_witness (by omega) p (by omega) n)) q⟩
  intro h ε p M
  obtain ⟨H,d,q⟩ := ((eventually_ge_atTop M).and
    ((spandex_limit h).eventually (gt_mem_nhds p))).exists
  exact ⟨H,d,q⟩

theorem spandex_complete : SpandexSmall true ↔
    ∀ x : ℕ, 0 < x → ∃ t, collatzStep^[t] x = 1 := by
  rw [spandex_small]
  constructor
  · intro h x p
    obtain ⟨_,v⟩ := h x p
    exact v.2 rfl
  intro h x p
  obtain ⟨H,j⟩ := reaches_fits (show One x from h x p)
  exact ⟨max H 4,(spandex_full (by omega)).mpr (j.mono (by omega))⟩

theorem spandex_bounded : SpandexSmall false ↔ NoDivergentOrbit := by
  rw [spandex_small]
  constructor
  · intro h x p
    obtain ⟨H,v⟩ := h x p
    exact ⟨H,v.1⟩
  intro h x p
  obtain ⟨H,v⟩ := h x p
  exact ⟨H,v,by simp⟩

end CollatzConjecture.Ceiling.ClassTwoSignCriterion
