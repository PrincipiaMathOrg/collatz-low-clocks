import Collatz.Community.Ledger.OddFirstHitCover
import Collatz.Community.Ledger.MedianGenerationBalance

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
# A bounded ancestor must arrive a full central odd clock earlier

Integer form of the necessary time bound in n-0a10163132, with
no central limit theorem. Fix a positive reciprocal mass threshold.
Use large A, any M with 4^M < 3^M*A, and central error K*(sqrt M+1).

* duck_mass and duck_finite. At any one of the bounded targets and a
  sufficiently late odd generation j, a heavy finite first-hit list must
  contain at least one x with 3^j*x <= 4^j*2^(k*(sqrt j+1))*target.
  Use the harmonic clock law and its exact second central moment.
* duck_lead. For a heavy first-hit generation n from inputs >= A
  to any odd y, some bounded odd ancestor arrives at y in i moves
  with n-i >= M minus the central error. The same earlier generation
  carries the original mass up to the tolerance in OddFirstHitCover.
* duck_both. If A itself first hits y at n then the odds and the evens
  used on the shortcut walk to y each number at least M minus this
  error. The second count uses y+1 <= (3/2)^i*(ancestor+1).
* duck_partners. At a nonperiodic y = U^n A every larger odd partner
  is automatically making its first visit. It costs at least
  2*log_base_(4/3)(A) - O(sqrt(log A)) shortcut steps from A to y
  to have even a fixed positive mass of such partners.

This does not prove that sufficient mass ever arrives or give the
Gaussian approximation. Repeated visits to periodic y are excluded.
-/

namespace CollatzConjecture.Ceiling.OddPartnerLead
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions HarmonicClockLaw RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance OddFirstHitCover MedianGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

def duckTail (j D s : ℕ) : ℝ := if 2*j+D < s then 1 else 0

lemma duck_test (j D : ℕ) : PineTest (duckTail j D) := by
  intro s
  rw [Set.mem_Icc,duckTail]
  split <;> norm_num

lemma duck_point (j D l : ℕ) :
    (D:ℝ)^2 * (pineLaw j l * duckTail j D (j+l+0)) ≤
      ((l:ℝ)-j)^2 * pineLaw j l := by
  have b := pine_nn j l
  rw [duckTail]
  split
  · rename_i h
    rw [mul_one]
    have v : (D:ℝ) ≤ l-j := le_sub_iff_add_le.mpr (by exact_mod_cast
      (show D+j ≤ l by omega))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) v 2) b
  rw [mul_zero,mul_zero]
  exact mul_nonneg (sq_nonneg _) b

lemma duck_ideal (u : 0 < j) (v : 0 < D) (b : 2*(j:ℝ) ≤ (D:ℝ)^2 * ε) :
    pineClock j (duckTail j D) 0 ≤ ε := by
  have a := (pine_clock_sum j 0 (duck_test j D)).mul_left ((D:ℝ)^2)
  have h := le_of_tendsto_of_tendsto' a.tendsto_sum_nat
    (pine_variance u).tendsto_sum_nat (fun m => sum_le_sum (fun l _ => duck_point j D l))
  exact le_of_mul_le_mul_left (h.trans b) (by positivity)

lemma duck_budget (e : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ j : ℕ, 2*(j:ℝ) ≤ (↑(k*(j.sqrt+1)):ℝ)^2 * ε := by
  obtain ⟨k,w⟩ := exists_nat_gt (2/ε)
  have q : 0 < k := Nat.cast_pos.mp (lt_trans (by positivity) w)
  refine ⟨k,q,fun j => ?_⟩
  have t : (j:ℝ) ≤ (↑(j.sqrt+1):ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' j).le
  have b : 2 ≤ (k:ℝ)^2 * ε := by
    have d : (1:ℝ) ≤ k := by exact_mod_cast q
    exact ((div_lt_iff₀ e).mp w).le.trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ d (by decide)) e.le)
  rw [Nat.cast_mul,mul_pow,mul_right_comm]
  exact mul_le_mul b t (by positivity) (by positivity)

end CollatzConjecture.Ceiling.OddPartnerLead

namespace CollatzConjecture.Ceiling.OddPartnerLead
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions HarmonicClockLaw RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance OddFirstHitCover MedianGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

lemma duck_mass (o : Odd y) (e : 0 < ε) (k : ℕ) (g : 0 < k)
    (b : ∀ j : ℕ, 2*(j:ℝ) ≤ (↑(k*(j.sqrt+1)):ℝ)^2 * ε) :
    ∀ᶠ j : ℕ in atTop,
      cedarMass {y} j 0 (duckTail j (k*(j.sqrt+1))) < 2*ε := by
  obtain ⟨f,p⟩ := density_list
  filter_upwards [harmonic_clock_tv (dahlia_set o) (weft_density p o) e,
    eventually_gt_atTop 0] with j t u
  let D := k*(j.sqrt+1)
  have w : scale*f y ≤ 1 :=
    (mul_le_of_le_one_right scale_pos.le (loom_one p _)).trans scale_small
  have a := (mul_le_of_le_one_left (pine_clock_test j (duck_test j D) 0).1 w).trans
    (duck_ideal u (by unfold D;positivity) (b j))
  linarith only [(abs_lt.mp (t _ (duck_test j D))).2,a]

lemma duck_witness (y : ℕ) (h : cedarMass {y} j 0 (duckTail j d) < ε)
    (g : ε < weftHits S j y) :
    ∃ x ∈ S, Odd x ∧ AshHit {y} j x ∧ cedarTime {y} x ≤ 2*j+d := by
  by_contra! a
  refine g.not_ge (le_trans ?_ h.le)
  have w := cedar_sum {y} j 0 (pine_test (duck_test j d))
  refine le_trans ?_ (w.sum_le_tsum S ?_)
  · refine sum_le_sum fun x m => ?_
    rw [cedarWeight,ite_eq_left (Nat.zero_le _)]
    by_cases v : Odd x ∧ AshHit {y} j x
    · rw [duckTail,ite_eq_left (a x m v.1 v.2),mul_one]
    rw [ashWeight,ite_eq_right v,zero_mul]
  intro x _
  rw [cedarWeight,ite_eq_left (Nat.zero_le _)]
  exact mul_nonneg (weft_nn ..) (duck_test ..).1

lemma duck_size (o : Odd y) (v : AshHit {y} j x)
    (b : cedarTime {y} x ≤ 2*j+d) :
    3^j * x ≤ 4^j * (2^d * y) := by
  obtain ⟨_,l,t⟩ := silk_height o v
  have h : (3:ℝ)^j*x ≤ 2^(2*j+d)*(y:ℝ) := by
    rw [← t]
    exact (mul_le_of_le_one_left (by positivity) l).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) b) (by positivity))
  rw [pow_add,pow_mul,show (2:ℝ)^2=4 by norm_num,mul_assoc] at h
  exact_mod_cast h

end CollatzConjecture.Ceiling.OddPartnerLead

namespace CollatzConjecture.Ceiling.OddPartnerLead
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions HarmonicClockLaw RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance OddFirstHitCover MedianGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

lemma duck_scale (q : 3*d ≤ n) : 2^d * 3^n ≤ 4^n := by
  obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le q
  rw [h,pow_add,pow_add,pow_mul,pow_mul,← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) d) (Nat.pow_le_pow_left (by decide) r)

lemma duck_compare (l : 4^M < 3^M * x) (t : 3^j * x ≤ 4^j * (2^d * y)) :
    M < j+3*(d+y) := by
  by_contra! h
  have v := duck_scale (n:=M-j) (d:=d+y) (by omega)
  rw [pow_add] at v
  have g : 4^M * 3^j < 3^M * (4^j * (2^d*y)) := calc
    _ < 3^M * x * 3^j := Nat.mul_lt_mul_of_pos_right l (by positivity)
    _ = 3^M * (3^j * x) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ t
  refine g.not_ge ?_
  calc
    _ ≤ 3^M * (4^j * (2^d*2^y)) := by gcongr; exact (Nat.lt_two_pow_self (n:=y)).le
    _ = (2^d*2^y*3^(M-j)) * 4^j * 3^j := by
      conv => lhs;rw [← Nat.sub_add_cancel (by omega : j ≤ M),pow_add]
      ring
    _ ≤ 4^(M-j) * 4^j * 3^j := by gcongr
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (by omega : j ≤ M)]

lemma duck_near (l : 4^M < 3^M * x)
    (t : 3^j * x ≤ 4^j * (2^(k*(j.sqrt+1))*y)) (q : y ≤ H) :
    M ≤ j + 3*(k+H)*(M.sqrt+1) := by
  rcases le_total M j with a|a
  · omega
  have z := duck_compare l t
  have v : k*(j.sqrt+1) ≤ k*(M.sqrt+1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.sqrt_le_sqrt a) 1)
  have w : y ≤ H*(M.sqrt+1) := q.trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [mul_assoc,add_mul]
  omega

end CollatzConjecture.Ceiling.OddPartnerLead

namespace CollatzConjecture.Ceiling.OddPartnerLead
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions HarmonicClockLaw RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance OddFirstHitCover MedianGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

lemma duck_finite (H : ℕ) (e : 0 < ε) :
    ∃ k L : ℕ, ∀ j ≥ L, ∀ a ≤ H, Odd a → ∀ S : Finset ℕ,
      ε < weftHits S j a → ∃ x ∈ S, 3^j * x ≤ 4^j * (2^(k*(j.sqrt+1))*a) := by
  obtain ⟨k,g,b⟩ := duck_budget (half_pos e)
  have w : ∀ᶠ j : ℕ in atTop, ∀ a ∈ range (H+1), Odd a →
      cedarMass {a} j 0 (duckTail j (k*(j.sqrt+1))) < ε := by
    refine (Finset.eventually_all _).mpr ?_
    intro a _
    by_cases o : Odd a
    · filter_upwards [duck_mass o (half_pos e) k g b] with j h _
      rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    exact Eventually.of_forall fun _ u => (o u).elim
  obtain ⟨L,h⟩ := eventually_atTop.1 w
  refine ⟨k,L,fun j l a v o S u => ?_⟩
  obtain ⟨x,m,_,r,t⟩ := duck_witness a (h j l a (mem_range.mpr (by omega)) o) u
  exact ⟨x,m,duck_size o r t⟩

theorem duck_lead (e : 0 < ε) :
    ∃ H K : ℕ, ∀ᶠ A : ℕ in atTop, ∀ M : ℕ, 4^M < 3^M * A →
      ∀ y, Odd y → ∀ n : ℕ, ∀ S : Finset ℕ,
        (∀ x ∈ S, A ≤ x) → 2*ε < weftHits S n y →
        ∃ a ≤ H, Odd a ∧ ∃ i < n, oddAdvance^[i] a = y ∧
          M ≤ n-i + K*(M.sqrt+1) ∧ ε < weftHits S (n-i) a ∧
          weftHits S n y ≤ weftHits S (n-i) a + ε := by
  obtain ⟨H,h⟩ := hem_lead e
  obtain ⟨k,L,w⟩ := duck_finite H e
  refine ⟨H,3*(k+H),?_⟩
  filter_upwards [h L] with A r M q y u n S v l
  obtain ⟨a,t,o,i,b,d,z,g⟩ := r y u n S v l
  obtain ⟨x,m,s⟩ := w (n-i) (by omega) a t o S z
  exact ⟨a,t,o,i,by omega,d,duck_near (q.trans_le (Nat.mul_le_mul_left _ (v x m))) s t,z,g⟩

end CollatzConjecture.Ceiling.OddPartnerLead

namespace CollatzConjecture.Ceiling.OddPartnerLead
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions HarmonicClockLaw RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance OddFirstHitCover MedianGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

lemma duck_jump (o : Odd a) : 2*(oddAdvance a+1) ≤ 3*(a+1) := by
  obtain ⟨k,d⟩ := spool_factor (T a)
  have f : oddAdvance a ≤ T a :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^k)).trans_eq d.symm
  have t := T_odd o
  omega

lemma duck_rise (o : Odd a) (i : ℕ) :
    2^i * (oddAdvance^[i] a + 1) ≤ 3^i*(a+1) := by
  induction i with
  | zero => simp
  | succ i h =>
    rw [Function.iterate_succ_apply',pow_succ,pow_succ',mul_assoc,mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ (duck_jump (spool_odd o i))) ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left 3 h

lemma duck_ratio (l : k ≤ n+d) : 2^n*3^k ≤ 2^(k+d)*3^n := by
  rcases le_total k n with b|b
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le b
    rw [pow_add,pow_add,pow_add]
    calc
      _ ≤ 2^k*3^r*3^k := by gcongr;norm_num
      _ = 2^k*1*(3^k*3^r) := by ring
      _ ≤ _ := by gcongr;exact Nat.one_le_pow _ _ (by decide)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [pow_add,pow_add,pow_add]
  calc
    _ ≤ 2^n*(3^n*(2^r*2^d)) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      exact le_trans (by rw [← mul_pow];exact Nat.pow_le_pow_left (by decide) r :
        3^r ≤ 2^r*2^r) (by gcongr;omega)
    _ = _ := by ring

lemma duck_path {A : ℕ} (o : Odd y) (h : AshHit {y} n A) :
    3^n*A ≤ 2^cedarTime {y} A*y := by
  obtain ⟨_,b,d⟩ := silk_height o h
  have u := d.symm.trans_le (mul_le_of_le_one_left (by positivity) b)
  exact_mod_cast u

end CollatzConjecture.Ceiling.OddPartnerLead

namespace CollatzConjecture.Ceiling.OddPartnerLead
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions HarmonicClockLaw RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance OddFirstHitCover MedianGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

lemma duck_bridge (q : 4^M < 3^M * x) (h : 3^n*x ≤ 2^s*y)
    (u : Odd a) (l : a ≤ H) (g : oddAdvance^[i] a = y) :
    2^(2*M+i) * 3^n ≤ 2^s * 3^(M+i) * 2^(H+1) := by
  have t := duck_rise u i
  rw [g] at t
  have v : 2^i*y ≤ 3^i * 2^(H+1) := calc
    _ ≤ 2^i*(y+1) := by gcongr;omega
    _ ≤ _ := t.trans (Nat.mul_le_mul_left _ (le_trans (Nat.succ_le_succ l)
          (Nat.lt_two_pow_self (n:=H+1)).le))
  calc
    _ = 4^M*(2^i*3^n) := by rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide,mul_assoc]
    _ ≤ 3^M*x*(2^i*3^n) := Nat.mul_le_mul_right _ q.le
    _ = 3^M*2^i*(3^n*x) := by ring
    _ ≤ 3^M*2^i*(2^s*y) := Nat.mul_le_mul_left _ h
    _ = 2^s*3^M*(2^i*y) := by ring
    _ ≤ 2^s*3^M*(3^i*2^(H+1)) := Nat.mul_le_mul_left _ v
    _ = _ := by rw [pow_add (3:ℕ)];ring

lemma duck_even (q : 4^M < 3^M * x) (h : 3^n*x ≤ 2^s*y)
    (u : Odd a) (l : a ≤ H) (g : oddAdvance^[i] a = y) (r : M+i ≤ n+d) :
    n+M ≤ s+d+(H+1) := by
  apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
  refine Nat.le_of_mul_le_mul_right (c:=2^(2*M+i)*3^n) ?_ (by positivity)
  calc
    _ ≤ 2^(n+M)*(2^s*3^(M+i)*2^(H+1)) :=
      Nat.mul_le_mul_left _ (duck_bridge q h u l g)
    _ = (2^n*3^(M+i))*(2^M*2^s*2^(H+1)) := by rw [pow_add (2:ℕ) n];ring
    _ ≤ (2^(M+i+d)*3^n)*(2^M*2^s*2^(H+1)) := Nat.mul_le_mul_right _ (duck_ratio r)
    _ = _ := by simp only [two_mul,pow_add];ring

end CollatzConjecture.Ceiling.OddPartnerLead

namespace CollatzConjecture.Ceiling.OddPartnerLead
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions HarmonicClockLaw RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance OddFirstHitCover MedianGenerationBalance
open RayAccounting (scale_small)
open FourthLevelFlux (scale scale_pos)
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

theorem duck_both (e : 0 < ε) :
    ∃ H K : ℕ, ∀ᶠ A : ℕ in atTop, ∀ M : ℕ, 4^M < 3^M * A →
      ∀ y, Odd y → ∀ n : ℕ, AshHit {y} n A → ∀ S : Finset ℕ,
        (∀ x ∈ S, A ≤ x) → 2*ε < weftHits S n y →
        (∃ a ≤ H, Odd a ∧ ∃ i < n, oddAdvance^[i] a = y ∧
          M ≤ n-i + K*(M.sqrt+1)) ∧
        M ≤ n + K*(M.sqrt+1) ∧ n+M ≤ cedarTime {y} A + K*(M.sqrt+1) := by
  obtain ⟨H,K,g⟩ := duck_lead e
  refine ⟨H,K+(H+1),?_⟩
  filter_upwards [g] with A r M q y u n b S v l
  obtain ⟨a,t,o,i,d,h,z,_⟩ := r M q y u n S v l
  have j := duck_even q (duck_path u b) o t h (by omega : M+i ≤ n+K*(M.sqrt+1))
  have w : H+1 ≤ (H+1)*(M.sqrt+1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [add_mul]
  exact ⟨⟨a,t,o,i,d,h,by omega⟩,by omega,by omega⟩

/-- At nonperiodic endpoints no first-hit check is needed on the partners. -/
theorem duck_partners (e : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ A : ℕ in atTop, Odd A → ∀ M : ℕ, 4^M < 3^M * A →
      ∀ n : ℕ, ¬Cyclic (oddAdvance^[n] A) → ∀ S : Finset ℕ,
        (∀ x ∈ S, A < x ∧ Odd x ∧ oddAdvance^[n] x = oddAdvance^[n] A) →
        ε < (∑ x ∈ S, 1/(x:ℝ)) →
        M ≤ n + K*(M.sqrt+1) ∧ n+M ≤ cedarTime {oddAdvance^[n] A} A + K*(M.sqrt+1) := by
  obtain ⟨H,K,g⟩ := duck_both (half_pos e)
  refine ⟨K,?_⟩
  filter_upwards [g] with A r o M q n v S h b
  have a : weftHits S n (oddAdvance^[n] A) = ∑ x ∈ S, 1/(x:ℝ) := by
    refine sum_congr rfl fun x m => ?_
    obtain ⟨_,u,f⟩ := h x m
    rw [ashWeight,ite_eq_left ⟨u,(dahlia_time u v n).mpr f⟩]
  have z : 2*(ε/2) < weftHits S n (oddAdvance^[n] A) := by rw [a];linarith only [b]
  exact (r M q _ (spool_odd o n) n ((dahlia_time o v n).mpr rfl) S
    (fun x m => (h x m).1.le) z).2

end CollatzConjecture.Ceiling.OddPartnerLead
