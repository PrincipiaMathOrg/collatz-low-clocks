import Collatz.Community.Ledger.HarmonicClockLaw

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
# First arrival in two clocks. A local limit and a single finite test at 4

For any finite set S of positive odd targets, take reciprocal weights
on odd starts whose first visit takes n odd departures. Write tau for
the total shortcut duration, rho for natural density of visiting S.

* harmonic_clock_local. Uniform in k >= 15n/8, the weight at tau=k
  is log(4/3)/2 * rho * Pr(G_1 + ... + G_n = k) + o(1/sqrt(n)).
  G_i are independent geometric waits with Pr(G_i=j)=2^(-j), j>=1.
* harmonic_center. At exactly 2n, divide the weight by
  (2n choose n)/(2*4^n). The ratio tends to log(4/3)/2 * rho.
* harmonic_central_limit, harmonic_central_test. For S={1}, count
  only odd x with shortcut endpoint 4 at time 2n-2 and n odd
  departures in those steps. The row is finite. Every such start
  has 2^n <= x^4 and 3^n*x <= 4^n. Arbitrarily late rows with
  normalized weight above log(4/3)/2-epsilon, for each epsilon>0,
  would settle both project steps. The lower bound remains open.

Total variation alone does not give the needed scale. We use a
two-sided one-step comparison on late tests. The error accumulates
over n/128 levels at cost O(1/n). In the remaining comparison a
single date is smoothed by n/128 ideal waiting times, allowing
the total variation theorem to be used with a scaled test.
-/

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

lemma fir_one (S : Finset ℕ) (n : ℕ) : ¬AshHit S (n+1) 1 := by
  induction n with
  | zero =>
    rw [ash_step (by decide : Odd 1),show T 1 = 2*1 by decide,ash_even,ash_base (by decide)]
    tauto
  | succ n ih =>
    rw [ash_step (by decide : Odd 1),show T 1 = 2*1 by decide,ash_even]
    exact fun h => ih h.2

lemma fir_pos (s : AshSet S) (v : AshHit S n x) : 0 < x := by
  by_contra! h
  obtain ⟨i,w⟩ := ((ash_date s ..).mp v).1
  have g : T^[i] 0 = 0 := Function.iterate_fixed (show T 0=0 by decide) i
  rw [show x=0 by omega,g] at w
  exact (by decide : ¬Odd 0) (s _ w)

lemma fir_odd (o : Odd x) (q : x ≠ 1) :
    2^4 * (T x)^4 ≤ 2^7*x^4 := by
  have h : 3 ≤ x := by have := Nat.odd_iff.mp o;omega
  have v : 3*(2*T x) ≤ 10*x := by have := T_odd o;omega
  have f := Nat.pow_le_pow_left v 4
  rw [mul_pow,mul_pow,mul_pow] at f
  omega

/-- A late shortcut clock forces a high source. Before first contact,
an odd departure from 1 cannot occur. -/
theorem fir_height (s : AshSet S) (v : AshHit S n x) :
    2^(4*cedarTime S x) ≤ 2^(7*n)*x^4 := by
  suffices H : ∀ t : ℕ, ∀ n x, AshHit S n x → cedarTime S x = t →
      2^(4*t) ≤ 2^(7*n)*x^4 from H _ _ _ v rfl
  intro t
  induction t with
  | zero =>
    intro n x w _
    have := fir_pos s w
    rw [Nat.mul_zero,pow_zero]
    exact Nat.succ_le_of_lt (by positivity)
  | succ t ih =>
    intro n x w a
    have e := ((ash_date s ..).mp w).1
    have z : x ∉ S := fun q => (cedar_first e).2 0 (by omega) q
    have i : cedarTime S (T x) = t := by rw [cedar_step z e] at a;omega
    rcases Nat.even_or_odd x with ⟨y,h⟩|o
    · rw [← two_mul] at h
      subst x
      rw [T_even] at i
      rw [ash_even] at w
      rw [Nat.mul_succ,pow_add,mul_pow]
      exact (Nat.mul_le_mul_right _ (ih _ _ w i)).trans_eq (by ring)
    cases n with
    | zero => exact (z ((ash_base o).mp w)).elim
    | succ n =>
      have q : x ≠ 1 := fun r => fir_one S n (r ▸ w)
      have m := ih n _ ((ash_step o n).mp w).2 i
      rw [Nat.mul_succ, Nat.mul_succ,pow_add,pow_add (2:ℕ) (7*n)]
      refine (Nat.mul_le_mul_right _ m).trans ?_
      rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm ((T x)^4)]
      exact Nat.mul_le_mul_left _ (fir_odd o q)

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

noncomputable def firShift (f : ℕ → ℝ) (i : ℕ) := f (1+i)

lemma fir_test (h : PineTest f) : PineTest (firShift f) := fun _ => h _

noncomputable def firMass (S : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  willow S n x * f (cedarTime S x)

noncomputable def firAll (S : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) :=
  ∑' x, firMass S n f x

noncomputable def firWait (S : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) :=
  firAll S n (firShift f) / 2

lemma fir_nn (S : Finset ℕ) (n : ℕ) (h : PineTest f) (x : ℕ) :
    0 ≤ firMass S n f x := mul_nonneg (willow_nn ..) (h _).1

lemma fir_bound (S : Finset ℕ) (n : ℕ) (h : PineTest f) (x : ℕ) :
    firMass S n f x ≤ willow S n x := mul_le_of_le_one_right (willow_nn ..) (h _).2

lemma fir_sum (S : Finset ℕ) (n : ℕ) (h : PineTest f) : Summable (firMass S n f) :=
  Summable.of_nonneg_of_le (fir_nn S n h) (fir_bound S n h) (willow_sum S n)

lemma fir_wait_nn (S : Finset ℕ) (n : ℕ) (h : PineTest f) : 0 ≤ firWait S n f :=
  div_nonneg (tsum_nonneg fun _ => fir_nn S n (fir_test h) _) (by norm_num)

lemma fir_wait_le (S : Finset ℕ) (n : ℕ) (h : PineTest f) :
    firWait S n f ≤ harmonicLevel S n := by
  rw [firWait,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,← willow_twice]
  exact (fir_sum S n (fir_test h)).tsum_le_tsum (fir_bound S n (fir_test h)) (willow_sum S n)

lemma fir_even (s : AshSet S) (n : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    firMass S n f (2*x) = firMass S n (firShift f) x / 2 := by
  rw [firMass,firMass]
  have g : willow S n (2*x) = willow S n x / 2 := ash_half (ash_even S n) x
  rw [g,div_mul_eq_mul_div]
  by_cases z : AshHit S n (2*x)
  · rw [cedar_double s ((ash_date s ..).mp z).1,firShift]
  rw [willow_value,flag_no (mt (ash_even S n x).mpr z),zero_div,zero_mul,zero_mul]

lemma fir_odd_part (S : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    cedarWeight S n 0 f x = elmOdd (firMass S n f) x := by
  rw [cedarWeight,ite_eq_left (Nat.zero_le _),elmOdd]
  by_cases o : Odd x
  · rw [pine_value S n o,ite_eq_left o,firMass]
  simp [ashWeight,o]

theorem fir_split (s : AshSet S) (n : ℕ) (h : PineTest f) :
    cedarMass S n 0 f = firAll S n f - firWait S n f := by
  have t : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => show n ≤ 2*n by omega) tendsto_id
  have v := ((fir_sum S n h).hasSum.tendsto_sum_nat.comp t).sub
    ((fir_sum S n (fir_test h)).hasSum.tendsto_sum_nat.div_const 2)
  apply tendsto_nhds_unique ((cedar_sum S n 0 (pine_test h)).hasSum.tendsto_sum_nat.comp t)
  refine v.congr fun i => ?_
  simp only [Function.comp_apply,fir_odd_part,elm_range,fir_even s,← sum_div]

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

/-- Only use tests supported on late shortcut arrivals. b is the
number of times the test may still be shifted. -/
def FirQuiet (n t b : ℕ) (f : ℕ → ℝ) :=
  ∀ i, 4*i < 7*n+16*t+4*b+4 → f i = 0

lemma fir_quiet (g : FirQuiet n t (b+1) f) : FirQuiet n t b (firShift f) :=
  fun i p => g _ (by omega)

lemma fir_quiet_down (g : FirQuiet (n+1) t b f) : FirQuiet n t b f :=
  fun i p => g _ (by omega)

lemma fir_quiet_next (g : FirQuiet (n+1) t b f) : FirQuiet n t 0 (firShift f) :=
  fun i p => g _ (by omega)

lemma fir_early (s : AshSet S) (v : AshHit S n x) (q : x < 16^t) :
    4*cedarTime S x < 7*n+16*t := by
  suffices p : 2^(4*cedarTime S x) < 2^(7*n+16*t) from
    lt_of_not_ge fun z => p.not_ge (Nat.pow_le_pow_right (by decide) z)
  refine (fir_height s v).trans_lt ?_
  have h : (16^t)^4 = 2^(16*t) := by
    rw [show (16:ℕ)=2^4 by rfl,← pow_mul,← pow_mul]
    congr 1
    ring
  rw [pow_add,← h]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left q (by decide)) (by positivity)

lemma fir_vanish (s : AshSet S) (g : FirQuiet n t b f) (q : x < 16^t) :
    firMass S n f x = 0 := by
  rw [firMass,willow_value]
  by_cases z : AshHit S n x
  · have := fir_early s z q
    rw [g _ (by omega),mul_zero]
  rw [flag_no z,zero_div,zero_mul]

lemma fir_vanish_odd (s : AshSet S) (g : FirQuiet n t b f) (q : x < 16^t) :
    cedarWeight S n 0 f x = 0 := by
  rw [fir_odd_part,elmOdd,fir_vanish s g q,ite_self]

lemma fir_edge (u : 0 < t) (v : x < 2^t) : T x < 16^t := by
  have g : 2 ≤ 2^t := by have := Nat.lt_two_pow_self (n:=t);omega
  have q : 2*2^t ≤ 16^t := by
    refine (Nat.mul_le_mul_right _ g).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) t
  have : T x ≤ 2*x := by rw [T];split <;> omega
  omega

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

noncomputable def firResidue (S : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  if x%3=2 then firMass S n f x else 0

lemma fir_residue_sum (S : Finset ℕ) (n : ℕ) (h : PineTest f) :
    Summable (firResidue S n f) := by
  apply Summable.of_nonneg_of_le _ _ (fir_sum S n h)
  · intro x
    rw [firResidue]
    split
    · exact fir_nn S n h x
    exact le_rfl
  intro x
  rw [firResidue]
  split
  · exact le_rfl
  exact fir_nn S n h x

lemma fir_trit_row (S : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    firResidue S n f x - firMass S n f x / 3 =
      elmMask (3^1) 2 x * cedarTake S n f x / (x:ℝ) := by
  rw [firResidue,firMass,willow_value,elmMask,pow_one,cedarTake]
  push_cast
  split <;> ring

lemma fir_trit_sum (s : AshSet S) (g : FirQuiet n t b f) (M : ℕ) (l : 16^t ≤ M) :
    (∑ x ∈ range M, (firResidue S n f x - firMass S n f x / 3)) =
      cedarWindow 1 2 (cedarTake S n f) (16^t) M := by
  rw [← sum_range_add_sum_Ico _ l]
  have z : ∑ x ∈ range (16^t), (firResidue S n f x - firMass S n f x / 3) = 0 := by
    refine sum_eq_zero fun x m => ?_
    simp [firResidue,fir_vanish s g (mem_range.mp m)]
  rw [z,zero_add]
  exact sum_congr rfl fun x _ => fir_trit_row ..

theorem fir_trit (hc : 0 < C) (h : CedarEstimate 4 D C)
    (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (d : D ≤ t) (hf : PineTest f) (g : FirQuiet n t b f) :
    |3*(∑' x, firResidue S n f x) - firAll S n f| ≤ elmTail 4 C t := by
  have P₁ : 0 < 16^t := by positivity
  have w : Tendsto (fun n : ℕ => 16^n*16^t) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => 16^n) (fun _ => Nat.le_mul_of_pos_right _ P₁)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  have a₁ := fir_residue_sum S n hf
  have a₂ := fir_sum S n hf
  have c := ((a₁.sub (a₂.div_const 3)).hasSum.tendsto_sum_nat.comp w).abs.const_mul (3:ℝ)
  have k : 3*|∑' x, (firResidue S n f - (fun x => firMass S n f x / 3)) x| =
      |3*(∑' x, firResidue S n f x) - firAll S n f| := by
    simp only [Pi.sub_apply]
    rw [a₁.tsum_sub (a₂.div_const _),tsum_div_const,← abs_of_pos (by norm_num : (0:ℝ)<3),
      ← abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),mul_sub,mul_div_cancel₀ _ (by norm_num)]
    rfl
  rw [← k]
  refine le_of_tendsto' c fun j => ?_
  change 3*|∑ x ∈ range (16^j*16^t), (firResidue S n f x - firMass S n f x / 3)| ≤ _
  rw [fir_trit_sum s g _ (Nat.le_mul_of_pos_left _ (by positivity))]
  have y := cedar_pieces hc h u (by simpa using d : D*1 ≤ t)
    (by decide : 2 < 3^1) le_rfl (cedar_access s v n (pine_test hf)) j
  rw [pow_one] at y
  have q : 0 ≤ ∑ i ∈ range j, elmRate 4 C (t+i) := sum_nonneg fun _ _ => elm_nn _ hc.le _
  linarith only [y,q,elm_tail (by decide : 1 < 4) hc t j]

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

noncomputable def firPaid (S : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  factor x * cedarWeight S n 0 f x

lemma fir_paid_sum (S : Finset ℕ) (n : ℕ) (h : PineTest f) : Summable (firPaid S n f) :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (factor_pos x).le (cedar_nn S n 0 h x))
    (fun x => mul_le_of_le_one_left (cedar_nn S n 0 h x) (factor_le x))
    (cedar_sum S n 0 (pine_test h))

lemma fir_pay (o : Odd x) :
    factor x * (1/(x:ℝ)) = 3/2 * (1/(T x:ℝ)) := by
  have g : (T x:ℝ) = (3*(x:ℝ)+1)/2 := by
    have e : 2*(T x:ℝ) = 3*(x:ℝ)+1 := by exact_mod_cast T_odd o
    linarith
  have w : (0:ℝ) < x := by exact_mod_cast o.pos
  rw [factor,ite_eq_left o,g]
  field_simp

lemma fir_push (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (g : FirQuiet (n+1) t 0 f) (o : Odd x) :
    firPaid S (n+1) f x = 3/2 * firMass S n (firShift f) (T x) := by
  rw [firPaid]
  by_cases z : x ∈ S
  · have l := mem_range.mp (v z)
    have w : x < 16^t := l.trans_le (Nat.pow_le_pow_left (by decide) _)
    rw [fir_vanish_odd s g w,fir_vanish s (fir_quiet_next g) (fir_edge u l),mul_zero,mul_zero]
  rw [fir_odd_part,elmOdd,ite_eq_left o,firMass,firMass,willow_value,willow_value]
  by_cases a : AshHit S (n+1) x
  · rw [flag_yes a,flag_yes ((ash_step o n).mp a).2,cedar_step z ((ash_date s ..).mp a).1,
      firShift,← mul_assoc,fir_pay o,mul_assoc]
  have w : ¬AshHit S n (T x) := fun h => a ((ash_step o n).mpr ⟨z,h⟩)
  rw [flag_no a,flag_no w,zero_div,zero_div,zero_mul,zero_mul,mul_zero,mul_zero]

lemma fir_push_sum (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (g : FirQuiet (n+1) t 0 f) (M : ℕ) :
    ∑ x ∈ range (2*M), firPaid S (n+1) f x =
      3/2 * ∑ y ∈ range (3*M), firResidue S n (firShift f) y := by
  rw [sum_two_mul,sum_three_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have b : ¬Odd (2*j) := Nat.not_odd_iff_even.mpr ⟨j,by omega⟩
  have w : T (2*j+1) = 3*j+2 := by have := T_odd (odd_two_mul_add_one j);omega
  rw [fir_push s v u g (odd_two_mul_add_one j),w,firPaid,fir_odd_part,elmOdd,
    ite_eq_right b,firResidue,firResidue,firResidue,ite_eq_right (by omega : ¬3*j%3=2),
    ite_eq_right (by omega : ¬(3*j+1)%3=2),ite_eq_left (by omega : (3*j+2)%3=2),
    mul_zero,zero_add,zero_add,zero_add]

theorem fir_paid (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (h : PineTest f) (g : FirQuiet (n+1) t 0 f) :
    ∑' x, firPaid S (n+1) f x = 3/2 * ∑' y, firResidue S n (firShift f) y := by
  have p : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => show n ≤ 2*n by omega) tendsto_id
  have q : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => show n ≤ 3*n by omega) tendsto_id
  apply tendsto_nhds_unique ((fir_paid_sum S (n+1) h).hasSum.tendsto_sum_nat.comp p)
  exact (((fir_residue_sum S n (fir_test h)).hasSum.tendsto_sum_nat.comp q).const_mul
    (3/2:ℝ)).congr (fun i => (fir_push_sum s v u g i).symm)

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}
lemma fir_weighted (C : ℝ) :
    Summable (fun n : ℕ => (n:ℝ)^2 * elmRate 4 C n) := by
  have g : Summable (fun n : ℕ => (n:ℝ)^2 * (1/2:ℝ)^n) := by
    exact summable_pow_mul_geometric_of_norm_lt_one 2
      (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have f := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C
  refine (f.add (g.mul_left 15)).congr fun i => ?_
  rcases Nat.eq_zero_or_pos i with rfl|u
  · simp [elmRate]
  unfold elmRate
  field_simp

lemma fir_cost_sum (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ, (t:ℝ)^2*elmTail 4 C t ≤ B := by
  let F (i : ℕ) := (i:ℝ)^2*elmRate 4 C i
  have w (i : ℕ) : 0 ≤ F i := mul_nonneg (by positivity) (elm_nn 4 hc i)
  have f : Summable F := fir_weighted C
  refine ⟨26 * ∑' i, F i,mul_nonneg (by norm_num) (tsum_nonneg w),fun t => ?_⟩
  have z : Summable (fun i => elmRate 4 C (i+t)) :=
    (summable_nat_add_iff t).mpr (elm_rate_sum (by decide) C)
  have q : ∑' i, F (i+t) ≤ ∑' i, F i := by
    rw [← f.sum_add_tsum_nat_add t]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => w _)
  rw [elmTail,mul_left_comm,← tsum_mul_left]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ q) (by norm_num)
  simp_rw [Nat.add_comm t]
  refine (z.mul_left ((t:ℝ)^2)).tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff t).mpr f)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show (t:ℝ) ≤ ↑(i+t) by exact_mod_cast Nat.le_add_left _ _) 2) (elm_nn 4 hc _)



lemma fir_sq (t : ℕ) : (t:ℝ)^2 ≤ 16^t := by
  have g : t^2 ≤ 16^t := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=t)).le 2).trans ?_
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (by decide) t
  exact_mod_cast g

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

lemma fir_factor (q : 16^t ≤ x) : 1-factor x ≤ 1/(16:ℝ)^t := by
  by_cases o : Odd x
  · have g : 1-factor x = 1/(3*(x:ℝ)+1) := by
      rw [factor,ite_eq_left o]
      field_simp
      ring
    rw [g]
    have w : (16:ℝ)^t ≤ x := by exact_mod_cast q
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [factor,ite_eq_right o,sub_self]
  positivity

lemma fir_loss_row (s : AshSet S) (h : PineTest f) (g : FirQuiet n t b f) (x : ℕ) :
    cedarWeight S n 0 f x - firPaid S n f x ≤
      (1/16^t) * cedarWeight S n 0 f x := by
  rw [firPaid]
  rcases Nat.lt_or_ge x (16^t) with q|q
  · rw [fir_vanish_odd s g q,mul_zero,mul_zero,sub_zero]
  rw [← one_sub_mul]
  exact mul_le_mul_of_nonneg_right (fir_factor q) (cedar_nn S n 0 h x)

lemma fir_loss (s : AshSet S) (h : PineTest f) (g : FirQuiet n t b f)
    (w : harmonicLevel S n ≤ C) :
    |cedarMass S n 0 f - ∑' x, firPaid S n f x| ≤ C/16^t := by
  have a := cedar_sum S n 0 (pine_test h)
  have c := fir_paid_sum S n h
  have u : ∑' x, firPaid S n f x ≤ cedarMass S n 0 f := c.tsum_le_tsum (fun x =>
    mul_le_of_le_one_left (cedar_nn S n 0 h x) (factor_le x)) a
  rw [abs_of_nonneg (sub_nonneg.mpr u),cedarMass,← a.tsum_sub c]
  refine ((a.sub c).tsum_le_tsum (fir_loss_row s h g) (a.mul_left (1/16^t))).trans ?_
  rw [tsum_mul_left,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((pine_mass_le S n 0 h).trans w) (by positivity)

lemma fir_bridge (hc : 0 < C) (h : CedarEstimate 4 D C)
    (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (d : D ≤ t) (hf : PineTest f) (g : FirQuiet (n+1) t 0 f)
    (w : harmonicLevel S (n+1) ≤ a₁) :
    |cedarMass S (n+1) 0 f - firWait S n f| ≤ a₁/16^t + elmTail 4 C t := by
  have z := fir_trit hc h s v u d (fir_test hf) (fir_quiet_next g)
  have a := fir_loss s hf g w
  rw [fir_paid s v u hf g] at a
  rw [firWait]
  rw [abs_le] at a z ⊢
  constructor <;> linarith

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

lemma fir_wait_step (s : AshSet S) (n : ℕ) (h : PineTest f) :
    2*firWait S n f = cedarMass S n 0 (firShift f) + firWait S n (firShift f) := by
  rw [fir_split s _ (fir_test h),sub_add_cancel,firWait]
  ring

lemma fir_clock_shift (i : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    pineClock i (firShift f) x = pineClock i f (x+1) := by
  unfold pineClock firShift
  congr 1
  funext l
  rw [show 1+(i+l+x) = i+l+(x+1) by omega]

lemma fir_fair_step (S : Finset ℕ) (n i : ℕ) (h : PineTest f) :
    2*cedarMass S n 0 (pineClock (i+1) f) =
      cedarMass S n 0 (pineClock i (firShift f)) +
      cedarMass S n 0 (pineClock (i+1) (firShift f)) := by
  have g (a : ℕ) := cedar_sum S n 0 (pine_test (pine_clock_test a (fir_test h)))
  rw [cedarMass,cedarMass,cedarMass,← tsum_mul_left,← (g i).tsum_add (g (i+1))]
  refine tsum_congr fun x => ?_
  simp only [cedarWeight,Nat.zero_le,ite_true,fir_clock_shift]
  rw [mul_left_comm,pine_clock_step i h,mul_add]

/-- At every remaining generation the wait cost and the ideal clock
both lie between zero and the total mass bound. -/
lemma fir_start (S : Finset ℕ) (m i : ℕ) (h : PineTest f) (p : 0 ≤ C)
    (w : ∀ a, harmonicLevel S a ≤ C) :
    |firWait S (m+i) f - cedarMass S m 0 (pineClock (i+1) f)| ≤ C*2^i := by
  have z := pine_clock_test (i+1) h
  have r : C ≤ C*2^i := le_mul_of_one_le_right p (one_le_pow₀ (by norm_num))
  rw [abs_le]
  constructor <;> linarith only [r,(fir_wait_le S (m+i) h).trans (w _),
    fir_wait_nn S (m+i) h,pine_mass_nn S m 0 z,(pine_mass_le S m 0 z).trans (w _)]

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

def FirRate (S : Finset ℕ) (t : ℕ) (ε : ℝ) :=
  ∀ (n : ℕ) (f : ℕ → ℝ), PineTest f → FirQuiet (n+1) t 0 f →
    |cedarMass S (n+1) 0 f - firWait S n f| ≤ ε

/-- After one odd departure, the choice of a residue modulo 3 can be
removed at cost O(1/t²), uniformly in the remaining generation and
in the test of *both* clocks. -/
theorem fir_erase (s : AshSet S) :
    ∃ (I : ℕ) (B : ℝ), 0 < I ∧ 0 ≤ B ∧ ∀ t : ℕ, I ≤ t → FirRate S t (B/(t:ℝ)^2) := by
  obtain ⟨D,C,d,hc,h⟩ := cedar_estimate 4
  obtain ⟨A,z,g⟩ := fir_cost_sum hc.le
  obtain ⟨V,u,w⟩ := pine_ceiling s
  obtain ⟨R,l⟩ := exists_nat_subset_range S
  refine ⟨D+R,V+A,by omega,by positivity,fun t a n f hf y => ?_⟩
  have p : 0 < t := by omega
  have q : S ⊆ range (2^t) :=
    l.trans (range_mono (by have := Nat.lt_two_pow_self (n:=t);omega))
  refine (fir_bridge hc h s q p (by omega) hf y (w (n+1))).trans ?_
  rw [add_div]
  refine add_le_add (div_le_div_of_nonneg_left u (by positivity) (fir_sq t)) ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact g t

lemma fir_rate (r : FirRate S t ε) (h : PineTest f) (g : FirQuiet (n+1) t b f) :
    |cedarMass S (n+1) 0 f - firWait S n f| ≤ ε :=
  r n f h fun i p => g _ (by omega)

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

/-- Work for b shortcut steps. The first term bounds the uncompleted
wait after b steps, the second is paid once per odd departure. -/
theorem fir_wait (s : AshSet S) (p : 0 ≤ C) (w : ∀ a, harmonicLevel S a ≤ C)
    (r : FirRate S t ε) (m i : ℕ) (h : PineTest f) (g : FirQuiet (m+i) t b f) :
    |firWait S (m+i) f - cedarMass S m 0 (pineClock (i+1) f)| ≤
      C*2^i*(3/4:ℝ)^b + i*ε := by
  induction b generalizing i f with
  | zero =>
    have e : 0 ≤ ε := by
      have j : PineTest (fun _ => 0) := fun _ => ⟨le_rfl,zero_le_one⟩
      exact (abs_nonneg _).trans (r 0 _ j fun _ _ => rfl)
    rw [pow_zero,mul_one]
    exact (fir_start S m i h p w).trans (le_add_of_nonneg_right (by positivity))
  | succ b ih =>
    have a := fir_wait_step s (m+i) h
    have d := fir_fair_step S m i h
    have c := ih i (fir_test h) (fir_quiet g)
    rw [abs_le] at c ⊢
    rw [pow_succ (3/4:ℝ)]
    cases i with
    | zero =>
      rw [pine_clock_zero] at d
      have q : 0 ≤ C*(3/4:ℝ)^b := by positivity
      simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one] at *
      constructor <;> linarith only [a,d,c,q]
    | succ i =>
      have l : FirQuiet (m+i+1) t b (firShift f) := fir_quiet g
      have y := fir_rate r (fir_test h) l
      have z := ih i (fir_test h) (fir_quiet_down l)
      rw [abs_le] at y z
      rw [pow_succ (2:ℝ),Nat.cast_succ] at c ⊢
      rw [← Nat.add_assoc m i 1] at a c ⊢
      constructor <;> linarith only [a,d,c,y,z]

theorem fir_transfer (s : AshSet S) (p : 0 ≤ C) (w : ∀ a, harmonicLevel S a ≤ C)
    (r : FirRate S t ε) (m : ℕ) (jpos : 0 < j) (h : PineTest f)
    (g : FirQuiet (m+j) t b f) :
    |cedarMass S (m+j) 0 f - cedarMass S m 0 (pineClock j f)| ≤
      C*2^j*(3/4:ℝ)^b + j*ε := by
  cases j with
  | zero => omega
  | succ j =>
    rw [← Nat.add_assoc] at g ⊢
    have a := fir_rate r h g
    have c := fir_wait s p w r m j h (fir_quiet_down g)
    rw [abs_le] at a c ⊢
    rw [pow_succ,Nat.cast_succ]
    have q : 0 ≤ C*2^j*(3/4:ℝ)^b := by positivity
    constructor <;> linarith only [a,c,q]

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

noncomputable def firAt (k i : ℕ) : ℝ := if i=k then 1 else 0
noncomputable def firUpTo (k i : ℕ) : ℝ := if i ≤ k then 1 else 0

lemma fir_test_at (k : ℕ) : PineTest (firAt k) := by
  intro i
  simp only [firAt,Set.mem_Icc]
  split <;> norm_num

lemma fir_test_to (k : ℕ) : PineTest (firUpTo k) := by
  intro i
  simp only [firUpTo,Set.mem_Icc]
  split <;> norm_num

lemma fir_atom_value (j k x : ℕ) :
    pineClock j (firAt k) x = pineClock j (firUpTo k) x - pineClock j (firUpTo k) (x+1) := by
  refine HasSum.unique (pine_clock_sum j x (fir_test_at k)) ?_
  refine ((pine_clock_sum j x (fir_test_to k)).sub
    (pine_clock_sum j (x+1) (fir_test_to k))).congr_fun fun l => ?_
  simp only [firAt,firUpTo]
  split_ifs <;> first | omega | ring

lemma fir_atom_test (u : 2 ≤ j) (q : a^2 < j) (k : ℕ) :
    PineTest (fun x => a * pineClock j (firAt k) x) := by
  intro x
  have v := (pine_clock_test j (fir_test_at k) x).1
  refine ⟨mul_nonneg (by positivity) v,?_⟩
  cases j with
  | zero => omega
  | succ j =>
    change (a:ℝ) * pineClock (j+1) (firAt k) x ≤ 1
    rw [← abs_of_nonneg v,fir_atom_value]
    exact pine_smooth (by omega) (by omega) (fir_test_to k) x

lemma fir_clock_mul (a : ℝ) (i : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    pineClock i (fun x => a * f x) x = a * pineClock i f x := by
  rw [pineClock,pineClock,pineAverage,pineAverage,← tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm ..

lemma fir_mass_mul (S : Finset ℕ) (m : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    cedarMass S m 0 (fun x => a * f x) = a * cedarMass S m 0 f := by
  rw [cedarMass,cedarMass,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [cedarWeight,Nat.zero_le,ite_true]
  exact mul_left_comm ..

theorem fir_atom_tail (s : AshSet S)
    (v : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ j a k : ℕ, 2 ≤ j → a^2 < j →
      (a:ℝ)*|cedarMass S m 0 (pineClock j (firAt k)) -
        scale*ρ*pineClock (m+j) (firAt k) 0| < ε := by
  filter_upwards [harmonic_clock_tv s v e] with m g
  intro j a k u q
  have w := g _ (fir_atom_test u q k)
  rw [fir_mass_mul,fir_clock_mul,pine_compose (fir_test_at k),mul_left_comm (scale*ρ),
    ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg a)] at w
  exact w

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

/-- Fair probability of total duration 2n at n positive waits.
The definition at zero will never be used for small n. -/
noncomputable def firCenter (n : ℕ) : ℝ := (n.centralBinom:ℝ)/(2*4^n)

lemma fir_center_pos (n : ℕ) : 0 < firCenter n := by
  have := Nat.centralBinom_pos n
  unfold firCenter
  positivity

lemma fir_binom (u : 0 < n) :
    16^n ≤ 4*n*n.centralBinom^2 := by
  induction n, u using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    apply le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [pow_succ]
    calc
      _ ≤ (n+1)*(4*n*n.centralBinom^2*16) := by gcongr
      _ ≤ 4*(2*(2*n+1)*n.centralBinom)^2 := by
        nlinarith only [Nat.zero_le (n.centralBinom^2)]
      _ = _ := by rw [← Nat.succ_mul_centralBinom_succ,Nat.succ_eq_add_one];ring

lemma fir_center_bound (u : 0 < n) (w : n ≤ 1024*a^2) :
    1 ≤ 128*(a:ℝ)*firCenter n := by
  have v : 4^n ≤ 64*a*n.centralBinom := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul,Nat.mul_comm n,pow_mul]
    refine (fir_binom u).trans ?_
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 w)).trans_eq (by ring)
  have f : (4:ℝ)^n ≤ 64*a*n.centralBinom := by exact_mod_cast v
  rw [firCenter,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

def firRoot (j : ℕ) := (j-1).sqrt

lemma fir_root (u : 2 ≤ j) :
    (firRoot j)^2 < j ∧ j+1 ≤ 8*(firRoot j)^2 := by
  have a : (firRoot j)^2 ≤ j-1 := Nat.sqrt_le' _
  have x : j-1 < (firRoot j+1)^2 := Nat.lt_succ_sqrt' _
  have b : 1 ≤ firRoot j := by
    by_contra! h
    rw [show firRoot j = 0 by omega] at x
    norm_num at x
    omega
  have z : (firRoot j+1)^2 ≤ (2*firRoot j)^2 := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at z
  constructor <;> omega

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

lemma fir_wait_tail :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, (j:ℝ)*(2^j*(3/4:ℝ)^(4*j)) ≤ B := by
  let G (j : ℕ) := (j:ℝ)*(2*(3/4:ℝ)^4)^j
  have v : Summable G := by
    simpa only [G,pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖2*(3/4:ℝ)^4‖ < 1 by norm_num)
  have w (j : ℕ) : 0 ≤ G j := by unfold G;positivity
  exact ⟨_,tsum_nonneg w,fun j => by
    rw [pow_mul,← mul_pow]
    exact v.le_tsum j fun k _ => w k⟩

/-- Uniform in late tests. Take j consecutive odd levels with at
most 4j shortcut steps of look-ahead. -/
theorem fir_advance (s : AshSet S) :
    ∃ (I : ℕ) (B : ℝ), 0 < I ∧ 0 ≤ B ∧ ∀ j m : ℕ, I ≤ j →
      ∀ f : ℕ → ℝ, PineTest f → FirQuiet (m+j) j (4*j) f →
      |cedarMass S (m+j) 0 f - cedarMass S m 0 (pineClock j f)| ≤ B/j := by
  obtain ⟨I,V,z,hv,g⟩ := fir_erase s
  obtain ⟨A,u,w⟩ := pine_ceiling s
  obtain ⟨Y,y,q⟩ := fir_wait_tail
  refine ⟨I,A*Y+V,z,by positivity,fun j m a f hf h => ?_⟩
  have v : 0 < j := z.trans_le a
  refine (fir_transfer s u w (g j a) m v hf h).trans ?_
  rw [le_div_iff₀ (by positivity),add_mul]
  refine add_le_add ?_ (le_of_eq ?_)
  · convert mul_le_mul_of_nonneg_left (q j) u using 1
    ring
  field_simp

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

lemma fir_root_limit (C : ℝ) (e : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, (firRoot j:ℝ)*(C/j) < ε := by
  obtain ⟨K,h⟩ := exists_nat_gt (C/ε)
  have v := (div_lt_iff₀ e).mp h
  filter_upwards [eventually_ge_atTop (K^2+2)] with j g
  have u : 0 < j := by omega
  have l : K ≤ firRoot j := Nat.le_sqrt'.mpr (by omega)
  have r : 0 < firRoot j :=
    Nat.sqrt_pos.mpr (by omega : 0 < j-1)
  have y : C < firRoot j * ε :=
    v.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast l) e.le)
  have q : (firRoot j:ℝ)^2 < j := by exact_mod_cast (fir_root (by omega : 2 ≤ j)).1
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  calc
    _ < (firRoot j:ℝ)*(firRoot j*ε) := mul_lt_mul_of_pos_left y (by positivity)
    _ = ε*(firRoot j:ℝ)^2 := by ring
    _ < ε*j := mul_lt_mul_of_pos_left q e

lemma fir_quiet_at (v : 16 ≤ n) (w : 15*n ≤ 8*k) :
    FirQuiet n (n/128) (4*(n/128)) (firAt k) := by
  intro i h
  exact ite_eq_right (by omega)

/-- Absolute local limit on a whole late half-line. The error is
uniform over the date, on the 1/√n scale. -/
theorem harmonic_clock_local (s : AshSet S)
    (v : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 15*n ≤ 8*k →
      (firRoot (n/128):ℝ)*|cedarMass S n 0 (firAt k) -
        scale*ρ*pineClock n (firAt k) 0| < ε := by
  obtain ⟨I,B,_,_,f⟩ := fir_advance s
  obtain ⟨L,h⟩ := eventually_atTop.mp (fir_root_limit B (half_pos e))
  obtain ⟨M,q⟩ := eventually_atTop.mp (fir_atom_tail s v (half_pos e))
  filter_upwards [eventually_ge_atTop (128*(I+L+M+2))] with n a
  intro k y
  let j := n/128
  let m := n-j
  have u : 2 ≤ j := by unfold j;omega
  have z : m+j=n := by unfold m j;omega
  have l := q m (by unfold m j;omega) j (firRoot j) k u (fir_root u).1
  have b := h j (by unfold j;omega)
  have c := f j m (by unfold j;omega) (firAt k) (fir_test_at k)
    (by rw [z];exact fir_quiet_at (by omega) y)
  rw [z] at l c
  have d := (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (firRoot j))).trans_lt b
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (cedarMass S m 0 (pineClock j (firAt k))) _)
    (Nat.cast_nonneg (firRoot j))).trans_lt ?_
  rw [mul_add]
  exact (add_lt_add d l).trans_eq (add_halves ε)

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

lemma fir_at_ideal (n l : ℕ) :
    pineClock n (firAt (n+l)) 0 = pineLaw n l := by
  rw [pineClock,pineAverage,tsum_eq_single l]
  · simp [firAt]
  intro i e
  simp [firAt,e]

lemma fir_center_eq (u : 0 < n) :
    pineClock n (firAt (2*n)) 0 = firCenter n := by
  rw [two_mul,fir_at_ideal]
  cases n with
  | zero => omega
  | succ n =>
    have w : (n+1).centralBinom = 2*(n+1+n).choose n := by
      rw [Nat.centralBinom_eq_two_mul_choose,two_mul,← add_assoc,
        Nat.choose_succ_succ' (n+1+n) n,Nat.choose_symm_add,← two_mul]
    rw [pineLaw,firCenter,w,show n+1+(n+1)=2*(n+1) by omega,pow_mul]
    push_cast
    rw [show (1/2:ℝ)^2=1/4 by norm_num,one_div,inv_pow]
    ring

noncomputable def firRatio (S : Finset ℕ) (n k : ℕ) : ℝ :=
  cedarMass S n 0 (firAt k) / firCenter n

lemma fir_normalize (u : 0 < n) (w : n ≤ 1024*a^2) (x y : ℝ) :
    |x/firCenter n - y| ≤ 128*((a:ℝ)*|x-y*firCenter n|) := by
  have p := fir_center_pos n
  rw [div_sub' p.ne',abs_div,abs_of_pos p,mul_comm (firCenter n),div_le_iff₀ p]
  convert le_mul_of_one_le_right (abs_nonneg (x-y*firCenter n)) (fir_center_bound u w) using 1
  ring

/-- Uniform local limit measured in units of *central* mass.
In the far tail this is an absolute, not a relative, assertion. -/
theorem harmonic_clock_point (s : AshSet S)
    (v : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 15*n ≤ 8*k →
      |firRatio S n k - scale*ρ*pineClock n (firAt k) 0/firCenter n| < ε := by
  filter_upwards [harmonic_clock_local s v (show 0 < ε/128 by positivity),
    eventually_ge_atTop 256] with n q b
  intro k y
  have p := fir_center_pos n
  have g : n ≤ 1024*(firRoot (n/128))^2 := by
    have := (fir_root (by omega : 2 ≤ n/128)).2
    omega
  refine (fir_normalize (by omega : 0 < n) g _ _).trans_lt ?_
  rw [div_mul_cancel₀ _ p.ne']
  linarith only [q k y]

/-- At the single date 2n this is a relative normalization. -/
theorem harmonic_center (s : AshSet S)
    (v : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) :
    Tendsto (fun n => firRatio S n (2*n)) atTop (𝓝 (scale*ρ)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [harmonic_clock_point s v e,eventually_gt_atTop 0] with n h u
  have a := h (2*n) (by omega)
  rw [fir_center_eq u,mul_div_cancel_right₀ _ (fir_center_pos n).ne'] at a
  rw [Real.dist_eq]
  exact a

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

lemma fir_dates (s : AshSet S) (v : AshReach S x) :
    shortcutOddCount (cedarTime S x) x = ashDepth S x := by
  suffices q : ∀ t x, AshReach S x → cedarTime S x = t →
      shortcutOddCount t x = ashDepth S x from q _ _ v rfl
  intro t
  induction t with
  | zero =>
    intro x h g
    have e := (cedar_first h).1
    rw [g,Function.iterate_zero_apply] at e
    exact (((ash_date s 0 x).mp ((ash_base (s _ e)).mpr e)).2).symm
  | succ t ih =>
    intro x h g
    have e : x ∉ S := fun p => (cedar_first h).2 0 (by omega) p
    have y := (ash_reach_step e).mpr h
    rw [cedar_step e h] at g
    have a : shortcutOddCount (t+1) x = shortcutOddCount t (T x) + x%2 :=
      shortcutOddCount_succ_mod ..
    rw [a,ih (T x) y (by omega),elm_date s e y,add_comm]

lemma fir_cycle (t : ℕ) : T^[t] 1 ≤ 2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp only [T,Nat.even_iff]
    split <;> omega

lemma fir_last (v : T x = 1) : x = 2 := by
  simp only [T,Nat.even_iff] at v
  split at v <;> omega

lemma fir_door (v : T x = 2) (w : x ≠ 1) : x = 4 := by
  simp only [T,Nat.even_iff] at v
  split at v <;> omega

lemma fir_entry (k x : ℕ) :
    (AshReach {1} x ∧ cedarTime {1} x = k+2) ↔ T^[k] x = 4 := by
  constructor
  · rintro ⟨v,u⟩
    have h := (cedar_first v).1
    rw [u,mem_singleton,Function.iterate_succ_apply',Function.iterate_succ_apply' T k] at h
    exact fir_door (fir_last h) (fun w => (cedar_first v).2 k (by omega)
      (mem_singleton.mpr w))
  intro e
  have v : AshReach {1} x :=
    ⟨k+2,by rw [Function.iterate_succ_apply',Function.iterate_succ_apply' T k,e];decide⟩
  have c := cedar_first v
  have a : k < cedarTime {1} x := by
    by_contra! h
    have b : T^[k] x ≤ 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel h,Function.iterate_add_apply,mem_singleton.mp c.1]
      exact fir_cycle _
    omega
  have b : cedarTime {1} x ≠ k+1 := by
    intro w
    have d := c.1
    rw [w,Function.iterate_succ_apply',e] at d
    exact (by decide : T 4 ∉ ({1}:Finset ℕ)) d
  have f : cedarTime {1} x ≤ k+2 := by
    by_contra! h
    apply c.2 (k+2) h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' T k,e]
    decide
  exact ⟨v,by omega⟩

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

/-- Only iterates and the odd count through length 2n−2 are needed.
The two remaining shortcut departures are 4,2. -/
def FirFour (n x : ℕ) :=
  Odd x ∧ T^[2*n-2] x = 4 ∧ shortcutOddCount (2*n-2) x = n

lemma fir_dates_four (u : 0 < n) :
    FirFour n x ↔ Odd x ∧ AshHit {1} n x ∧ cedarTime {1} x = 2*n := by
  have a : 2*n-2+2 = 2*n := by omega
  have y : T^[2*n-2] x = 4 ↔ AshReach {1} x ∧ cedarTime {1} x = 2*n := by
    rw [← fir_entry,a]
  have z (h : T^[2*n-2] x = 4) :
      shortcutOddCount (2*n-2) x = ashDepth {1} x := by
    obtain ⟨v,q⟩ := y.mp h
    have d := fir_dates ash_one v
    have p : shortcutStep^[2*n-2] x = 4 := h
    rw [q,← a,shortcutOddCount_add,p,show shortcutOddCount 2 4 = 0 by decide,add_zero] at d
    exact d
  rw [FirFour,ash_date ash_one]
  constructor
  · rintro ⟨o,w,b⟩
    exact ⟨o,⟨(y.mp w).1,(z w).symm.trans b⟩,(y.mp w).2⟩
  rintro ⟨o,⟨v,d⟩,q⟩
  have w := y.mpr ⟨v,q⟩
  exact ⟨o,w,(z w).trans d⟩

lemma fir_four_row (u : 0 < n) (x : ℕ) :
    cedarWeight {1} n 0 (firAt (2*n)) x = if FirFour n x then 1/(x:ℝ) else 0 := by
  rw [cedarWeight,ite_eq_left (Nat.zero_le _),ashWeight,firAt,fir_dates_four u]
  split_ifs <;> first | tauto | simp_all

lemma fir_four_ceiling (u : 0 < n) (v : FirFour n x) : 3^n*x ≤ 4^n := by
  have g : shortcutStep^[2*n-2] x = 4 := v.2.1
  have e := intercept_sum (2*n-2) x
  rw [v.2.2,g,show (4:ℕ)=2^2 by rfl,← pow_add,show 2*n-2+2=2*n by omega,pow_mul] at e
  exact (Nat.le_add_left _ _).trans_eq e

lemma fir_four_floor (u : 0 < n) (v : FirFour n x) : 2^n ≤ x^4 := by
  obtain ⟨_,w,z⟩ := (fir_dates_four u).mp v
  have g := fir_height ash_one w
  rw [z,show 4*(2*n)=7*n+n by omega,pow_add] at g
  exact Nat.le_of_mul_le_mul_left g (by positivity)

/-- A finite reciprocal sum over one odd count and one date. -/
noncomputable def firFourSum (n : ℕ) :=
  ∑ x ∈ range (4^n/3^n+1), if FirFour n x then 1/(x:ℝ) else 0

theorem fir_four_sum (u : 0 < n) :
    cedarMass {1} n 0 (firAt (2*n)) = firFourSum n := by
  rw [cedarMass,firFourSum]
  simp_rw [fir_four_row u]
  refine tsum_eq_sum fun x h => ite_eq_right fun q => h (mem_range.mpr ?_)
  rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity),Nat.mul_comm]
  exact fir_four_ceiling u q

end CollatzConjecture.Ceiling.HarmonicCentral

namespace CollatzConjecture.Ceiling.HarmonicCentral
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock HarmonicProgressions HarmonicClockLaw TritCollision
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {h₀ : ℕ} {c : ℝ} {Q : ℕ → Prop}

variable {ρ ε : ℝ}

variable {F₁ F₂ : ℕ → ℝ} {M₁ M₂ : ℕ → ℕ → ℝ}

variable {F₃ : ℕ → ℝ} {a₃ : ℝ}

variable {F₄ : ℕ → ℝ} {a₄ : ℝ}

noncomputable def harmonicCentral (n : ℕ) := firFourSum n / firCenter n

/-- On one finite row of the inverse tree, the only endpoint needed
is 4. The central probability is binom(2n,n)/(2·4^n). -/
theorem harmonic_central_limit (v : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto harmonicCentral atTop (𝓝 (scale*ρ)) := by
  have g : Tendsto (positiveStartsFraction (AshReach {1})) atTop (𝓝 ρ) := by
    rw [ash_home]
    exact v
  refine (harmonic_center ash_one g).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n q
  rw [firRatio,harmonicCentral,fir_four_sum q]

/-- The limit test involves one endpoint, one length and one odd
count. The lower bound in this equivalence remains open. -/
theorem harmonic_central_test :
    Tendsto (fun n => harmonicCentral n - harmonicLevel {1} n) atTop (𝓝 0) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ n ≥ A, scale - ε < harmonicCentral n) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  obtain ⟨ρ,l,t⟩ := harmonic_law ash_one
  rw [ash_home] at l
  have w := harmonic_central_limit l
  have i := w.sub t
  rw [sub_self] at i
  refine ⟨i,?_⟩
  constructor
  · intro j
    rw [← harmonic_test]
    intro ε e A
    obtain ⟨N,m⟩ := eventually_atTop.1 (i.eventually (gt_mem_nhds (half_pos e)))
    obtain ⟨n,d,a⟩ := j (ε/2) (half_pos e) (max A N)
    have z := m n ((le_max_right ..).trans d)
    exact ⟨n,(le_max_left ..).trans d,by linarith only [a,z]⟩
  intro j ε e A
  have z := i.add (harmonic_exact.mpr j)
  rw [zero_add] at z
  obtain ⟨n,d,a⟩ := ((eventually_ge_atTop A).and
    (z.eventually (lt_mem_nhds (sub_lt_self _ e)))).exists
  exact ⟨n,d,by simpa only [sub_add_cancel] using a⟩

end CollatzConjecture.Ceiling.HarmonicCentral
