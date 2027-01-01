import Collatz.Community.Ledger.HarmonicClock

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
# Exact odd generations in an arbitrarily selected thin arithmetic progression

Let S be a fixed finite set of positive odd targets. Count odd
departures, with the initial time at the odd part of x, so even
starts are included too. Write d_S(x) for the first contact with S.

* harmonic_table, harmonic_progression_window. There is an absolute E > 0.
  Set q=2^b 3^p. In the finite interval
      2^(5 floor(n/4096)) <= x < 2^(12n)
  sum q/(2x) over d_S(x)=n and x=r mod q. As n grows this tends
  to log(4/3)/2 times the natural density of visiting S.
  At each n one may pick ANY b,p,r with E(b+p)<=n and 0<=r<q.
  All statements are about the actual first encounter.
* harmonic_window_test. At S={1}, for any such sequence of
  choices, arbitrarily late values arbitrarily close to
  log(4/3)/2 from below or higher would give both project steps.
  The necessary lower bound is open.
* harmonic_window_error. The upper cutoff costs at most
  2 card(S)/2^n even after multiplying by q/2 when b+p<=n.
* harmonic_floor. With no cutoff at either end the corresponding
  lower bound holds with n-E(b+p) tending to infinity. The
  upper bound above uses a lower cutoff shared across classes.

First pull back an endpoint progression of step 3^(j+p) through
a particular b-bit word with j odd departures. Coordinate-level
erasure gives a relative comparison above a height threshold.
The harmonic late bound removes small endpoint contributions
from the unsieved reference sum. The exact intercept controls
both inequalities. For the upper tail bound the sum of 1/sqrt(x)
on the entire generation by 4 card(S) 8^n.

Compare the erasure strategy of Eric Hou n-a8a4989b01, the
individual inverse generations discussed by Anton Shakov
n-1ec045a3e0 and Alexander Kolpakov n-a942161e81, and the
project's invariant-density and trit results.
-/

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

/-- Include even starts. First passage is read at the odd part. -/
noncomputable def willow (S : Finset ℕ) (n x : ℕ) : ℝ := ashRow 0 (AshHit S n) x

lemma willow_value (S : Finset ℕ) (n x : ℕ) :
    willow S n x = flag (AshHit S n x) / x := by
  rw [willow,ashRow,hRow,trit_zeroth,← mul_div_assoc,mul_one]

lemma willow_nn (S : Finset ℕ) (n x : ℕ) : 0 ≤ willow S n x :=
  ash_row_nn ..

lemma willow_sum (S : Finset ℕ) (n : ℕ) : Summable (willow S n) :=
  ash_all (ash_even S n) (ash_light S n)

lemma willow_twice (S : Finset ℕ) (n : ℕ) :
    ∑' x, willow S n x = 2*harmonicLevel S n := by
  have g := ash_even_limit (ash_even S n) (ash_light S n) 0
  simp_rw [ash_half (ash_even S n),tsum_div_const] at g
  rw [harmonicLevel,ash_equal]
  unfold willow
  linarith only [g]

lemma willow_low (S : Finset ℕ) (n L : ℕ) :
    ∑ x ∈ range (2^(L+1)), willow S n x ≤ 2*birchSmall S (L+1) n := by
  have g := ash_split 0 (AshHit S n) (2^L)
  simp_rw [ash_half (ash_even S n),← sum_div] at g
  have u : ∑ x ∈ range (2^L), willow S n x ≤ ∑ x ∈ range (2*2^L), willow S n x :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => willow_nn ..
  rw [birchSmall,ash_equal,pow_succ']
  unfold willow at u ⊢
  linarith only [g,u]

noncomputable def willowClass (S : Finset ℕ) (q r n x : ℕ) :=
  if x%q = r then willow S n x else 0

lemma willow_class_nn (S : Finset ℕ) (q r n x : ℕ) : 0 ≤ willowClass S q r n x := by
  rw [willowClass]
  split
  · exact willow_nn ..
  exact le_rfl

lemma willow_class_sum (S : Finset ℕ) (q r n : ℕ) : Summable (willowClass S q r n) := by
  refine Summable.of_nonneg_of_le (willow_class_nn S q r n) (fun x => ?_) (willow_sum S n)
  rw [willowClass]
  split
  · exact le_rfl
  exact willow_nn ..

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

noncomputable def willowRead (n i : ℕ) : ℝ := flag (i=n)

lemma willow_read (s : AshSet S) (n x : ℕ) :
    elmTake S (willowRead n) 0 x = flag (AshHit S n x) := by
  rw [ash_date s,elmTake,zero_add]
  by_cases v : AshReach S x
  · rw [ite_eq_left v,and_iff_right v,willowRead]
  rw [ite_eq_right v,flag_no (fun p => v p.1)]

lemma willow_window (s : AshSet S) (p r L M n : ℕ) :
    elmWindow S p r (willowRead n) L M =
      (∑ x ∈ Ico L M, willowClass S (3^p) r n x) -
      (∑ x ∈ Ico L M, willow S n x)/(3:ℝ)^p := by
  rw [sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [willow_read s,elmMask,willowClass,willow_value]
  push_cast
  split <;> ring

lemma willow_price (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (d₀ : 16^t ≤ L) (n m : ℕ) :
    (∑ x ∈ Ico L (16^m*L), willow S n x) ≤
      (3:ℝ)^p*(∑ x ∈ Ico L (16^m*L), willowClass S (3^p) r n x) + elmTail a C t := by
  have f (i : ℕ) : |willowRead n i| ≤ 1 := by
    rw [willowRead,abs_of_nonneg (flag_bounds _).1]
    exact (flag_bounds _).2
  have y := elm_pieces hc h s v u b z d₀ f m
  rw [willow_window s,← abs_of_pos (by positivity : 0 < (3:ℝ)^p),← abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^p),mul_sub,mul_div_cancel₀ _ (by positivity)] at y
  have w : 0 ≤ ∑ j ∈ range m, elmRate a C (t+j) := sum_nonneg fun _ _ => elm_nn _ hc.le _
  have j := elm_tail e hc t m
  linarith only [w,j,(abs_le.mp y).1]

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

/-- Any upper bound on the reciprocal sum of one high starting
progression becomes a bound on the full odd level. -/
theorem willow_charge (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (m : ∀ M, (3:ℝ)^p*(∑ x ∈ Ico (2*16^t) M, willowClass S (3^p) r n x) ≤ c) :
    2*harmonicLevel S n ≤ 2*birchSmall S (4*t+1) n + c + elmTail a C t := by
  let L : ℕ := 2*16^t
  have g : Tendsto (fun j : ℕ => 16^j*L) atTop atTop :=
    tendsto_atTop_mono (f:=fun j : ℕ => 16^j)
      (fun _ => Nat.le_mul_of_pos_right _ (by unfold L;positivity))
      (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  rw [← willow_twice]
  refine le_of_tendsto' ((willow_sum S n).hasSum.tendsto_sum_nat.comp g) fun j => ?_
  have l := willow_low S n (4*t)
  rw [birch_height] at l
  have w := willow_price e hc h s v u b z (show 16^t ≤ L by unfold L;omega) n j
  change ∑ x ∈ range (16^j*L), willow S n x ≤ _
  rw [← sum_range_add_sum_Ico _ (Nat.le_mul_of_pos_left L (show 0 < 16^j by positivity)),
    add_assoc]
  exact add_le_add l (w.trans (add_le_add (m _) le_rfl))

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

lemma willow_power (h : 2*p ≤ t) : 3^p ≤ 2^t := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) p

lemma willow_edge (z : r < 2^b*3^p) :
    shortcutStep^[b] r ≤ 2*3^(shortcutOddCount b r+p) := by
  let j := shortcutOddCount b r
  have v : 2^b ≤ 2^b*3^p := Nat.le_mul_of_pos_right _ (by positivity)
  have f : 2^b + r ≤ 2*(2^b*3^p) := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^b)
  rw [← intercept_sum]
  calc
    _ ≤ 2^b*3^j + 3^j*r := Nat.add_le_add_right (track_intercept b r) _
    _ = 3^j*(2^b+r) := by ring
    _ ≤ 3^j*(2*(2^b*3^p)) := Nat.mul_le_mul_left _ f
    _ = _ := by unfold j;rw [pow_add];ring

/-- Write a high endpoint in its inverse progression. -/
lemma willow_lift (u : 0 < t) (v : q ≤ 2^t) (d : 0 < q) (e : z ≤ 2*q)
    (l : 2*16^t ≤ y) (m : y%q = z%q) :
    ∃ i ≥ 2^t, y = z+q*i := by
  have h : 2^t + 2 ≤ 2*2^t := by
    have := Nat.lt_two_pow_self (n:=t)
    omega
  have g : z+q*2^t ≤ y := by
    calc
      _ ≤ q*(2^t+2) := by rw [mul_add,mul_two];omega
      _ ≤ 2^t*(2*2^t) := Nat.mul_le_mul v h
      _ = 2*4^t := by rw [mul_left_comm,← mul_pow];rfl
      _ ≤ 2*16^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ ≤ y := l
  have a : q ∣ y-z := by
    have w : z ≡ y [MOD q] := Eq.symm m
    exact (Nat.modEq_iff_dvd' (by omega : z ≤ y)).mp w
  obtain ⟨i,f⟩ := a
  exact ⟨i,Nat.le_of_mul_le_mul_left (by omega : q*2^t ≤ q*i) d,by omega⟩

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

lemma willow_date (s : AshSet S) (v : S ⊆ range R) (u : 2^b*R ≤ x)
    (j : ℕ) (g : shortcutOddCount b x = j) (n : ℕ) :
    flag (AshHit S (j+n) x) = flag (AshHit S n (shortcutStep^[b] x)) := by
  rw [← willow_read s,elm_clock s v u,g,← willow_read s]
  simp only [elmTake,willowRead,Nat.add_right_inj,zero_add]

lemma willow_pay (s : AshSet S) (v : S ⊆ range R) (u : 2^b*R ≤ x)
    (j : ℕ) (g : shortcutOddCount b x = j) (o : 0 < x)
    (m : x%(2^b*3^p)=r) (n : ℕ) :
    (3:ℝ)^(j+p) * willow S n (shortcutStep^[b] x) ≤
      ((2:ℝ)^b*3^p) * willowClass S (2^b*3^p) r (j+n) x := by
  have a : 3^j*x ≤ 2^b*shortcutStep^[b] x := by
    rw [← g,← intercept_sum]
    exact Nat.le_add_left _ _
  have f : (3:ℝ)^j*x ≤ 2^b*(shortcutStep^[b] x:ℝ) := by exact_mod_cast a
  have h : 0 < shortcutStep^[b] x := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) a)
  rw [willowClass,ite_eq_left m,willow_value,willow_value,willow_date s v u j g,pow_add]
  have z := (flag_bounds (AshHit S n (shortcutStep^[b] x))).1
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right f z]

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

lemma willow_source (u : 0 < t)
    (w : 2*(b+p) ≤ t) (z : r < 2^b*3^p)
    (l : 2*16^t ≤ y)
    (m : y%3^(shortcutOddCount b r+p) =
      shortcutStep^[b] r % 3^(shortcutOddCount b r+p)) :
    ∃ x, 0 < x ∧ 2^b*2^t ≤ x ∧ x%(2^b*3^p) = r ∧
      shortcutOddCount b x = shortcutOddCount b r ∧ shortcutStep^[b] x = y := by
  have g : 3^(shortcutOddCount b r+p) ≤ 2^t :=
    willow_power (by have := shortcutOddCount_le b r;omega)
  obtain ⟨i,f,h⟩ := willow_lift u g (by positivity) (willow_edge z) l m
  have a : 2^b*2^t ≤ r+2^b*(3^p*i) :=
    (Nat.mul_le_mul_left _ (f.trans (Nat.le_mul_of_pos_left i (by positivity)))).trans
      (Nat.le_add_left _ _)
  refine ⟨_,lt_of_lt_of_le (by positivity) a,a,?_,shortcutOddCount_add_pow ..,?_⟩
  · rw [← mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z]
  rw [shortcutIterate_add_two_pow_mul,h,pow_add,mul_assoc]

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

/-- Reciprocal mass of a starting arithmetic progression, allowing
even starts. The initial even steps spend no odd time. -/
noncomputable def harmonicProgression (S : Finset ℕ) (q r n : ℕ) :=
  ∑' x, willowClass S q r n x

noncomputable def willowAbove (S : Finset ℕ) (q r L n x : ℕ) :=
  if L ≤ x then willowClass S q r n x else 0

noncomputable def harmonicSlice (S : Finset ℕ) (q r L n : ℕ) :=
  ∑' x, willowAbove S q r L n x

lemma willow_above_nn (S : Finset ℕ) (q r L n x : ℕ) : 0 ≤ willowAbove S q r L n x := by
  rw [willowAbove]
  split
  · exact willow_class_nn ..
  exact le_rfl

lemma willow_above_le (S : Finset ℕ) (q r L n x : ℕ) :
    willowAbove S q r L n x ≤ willowClass S q r n x := by
  rw [willowAbove]
  split
  · exact le_rfl
  exact willow_class_nn ..

lemma willow_above_sum (S : Finset ℕ) (q r L n : ℕ) : Summable (willowAbove S q r L n) :=
  Summable.of_nonneg_of_le (willow_above_nn S q r L n) (willow_above_le S q r L n)
    (willow_class_sum ..)

lemma willow_slice_le (S : Finset ℕ) (q r L n : ℕ) :
    harmonicSlice S q r L n ≤ harmonicProgression S q r n :=
  Summable.tsum_le_tsum (willow_above_le S q r L n) (willow_above_sum ..) (willow_class_sum ..)

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

lemma willow_move (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (w : 2*(b+p) ≤ t) (z : r < 2^b*3^p) (g : j = shortcutOddCount b r)
    (hL : L ≤ 2^b*2^t) (n M : ℕ) :
    (3:ℝ)^(j+p) * (∑ y ∈ Ico (2*16^t) M,
      willowClass S (3^(j+p)) (shortcutStep^[b] r % 3^(j+p)) n y) ≤
      ((2:ℝ)^b*3^p) * harmonicSlice S (2^b*3^p) r L (j+n) := by
  let A := (Ico (2*16^t) M).filter (fun y => y%3^(j+p) = shortcutStep^[b] r % 3^(j+p))
  have a : ∀ y ∈ A, ∃ x, 0 < x ∧ 2^b*2^t ≤ x ∧ x%(2^b*3^p) = r ∧
      shortcutOddCount b x = j ∧ shortcutStep^[b] x = y := by
    intro y h
    obtain ⟨l,m⟩ := mem_filter.mp h
    rw [g] at m ⊢
    exact willow_source u w z (mem_Ico.mp l).1 m
  choose! F o d q k e using a
  have i : Set.InjOn F A := by
    intro x h y l m
    rw [← e x h,← e y l,m]
  have f := (willow_above_sum S (2^b*3^p) r L (j+n)).sum_le_tsum (A.image F)
    (fun _ _ => willow_above_nn ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (2:ℝ)^b*3^p))
  rw [sum_image i]
  unfold willowClass
  rw [← sum_filter,mul_sum,mul_sum]
  refine sum_le_sum fun y h => ?_
  have l := willow_pay s v (d y h) j (k y h) (o y h) (q y h) n
  rw [e y h] at l
  rw [willowAbove,ite_eq_left (hL.trans (d y h))]
  exact l

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

theorem willow_bound (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C) (d : 2 ≤ D)
    (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (w : D*(b+p) ≤ t) (z : r < 2^b*3^p) (g : j = shortcutOddCount b r)
    (hL : L ≤ 2^b*2^t) (n : ℕ) :
    2*harmonicLevel S n ≤ 2*birchSmall S (4*t+1) n +
      ((2:ℝ)^b*3^p) * harmonicSlice S (2^b*3^p) r L (j+n) + elmTail a C t := by
  have q : j ≤ b := g.trans_le (shortcutOddCount_le ..)
  have f : D*(j+p) ≤ t := (Nat.mul_le_mul_left D (Nat.add_le_add_right q _)).trans w
  exact willow_charge e hc h s v u f (Nat.mod_lt _ (by positivity))
    (willow_move s v u ((Nat.mul_le_mul_right _ d).trans w) z g hL n)

/-- An absolute linear budget of both binary and ternary digits.
Uniform lower bound on EACH progression, relative to its share.
Count all starts and measure time from their odd part. -/
theorem harmonic_floor :
    ∃ E : ℕ, 0 < E ∧ ∀ S : Finset ℕ, AshSet S → ∀ ρ : ℝ,
      Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ) →
      ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b p r n : ℕ, r < 2^b*3^p → E*(b+p)+B < n →
        2*(scale*ρ) - ε <
          ((2:ℝ)^b*3^p) * harmonicProgression S (2^b*3^p) r n := by
  obtain ⟨D,C,d,hc,h⟩ := elm_estimate 2
  refine ⟨600*D+1,by omega,fun S s ρ f ε e => ?_⟩
  obtain ⟨B,m⟩ := birch_late s (show 0 < ε/6 by positivity)
  obtain ⟨R,l⟩ := exists_nat_subset_range S
  obtain ⟨N,a⟩ := Metric.tendsto_atTop.mp (harmonic_limit s f) (ε/6) (by positivity)
  obtain ⟨T,g⟩ := eventually_atTop.1 ((elm_tail_zero 2 C).eventually
    (gt_mem_nhds (show 0 < ε/3 by positivity)))
  refine ⟨600*(R+T+1)+150+B+N,fun b p r n z q => ?_⟩
  let t := D*(b+p)+(R+T+1)
  let j := shortcutOddCount b r
  have u : j ≤ b := shortcutOddCount_le ..
  have v : S ⊆ range (2^t) := l.trans (range_mono (by
    have := Nat.lt_two_pow_self (n:=t)
    unfold t at *
    omega))
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at q
  have w := willow_bound (by decide) hc h d s v (by unfold t;omega) (by unfold t;omega) z
    (show j = _ from rfl) (Nat.zero_le _) (n-j)
  rw [Nat.add_sub_of_le (by omega : j ≤ n)] at w
  have y := m (4*t+1) (n-j) (by unfold t;omega)
  have x := a (n-j) (by omega)
  rw [Real.dist_eq,abs_lt] at x
  have i := g t (by unfold t;omega)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (willow_slice_le S _ _ 0 n) (by positivity))
  linarith only [x.1,w,y,i]

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

lemma willow_upper (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (d₀ : 16^t ≤ L) (n m : ℕ) :
    (3:ℝ)^p*(∑ x ∈ Ico L (16^m*L), willowClass S (3^p) r n x) ≤
      2*harmonicLevel S n + elmTail a C t := by
  have f (i : ℕ) : |willowRead n i| ≤ 1 := by
    rw [willowRead,abs_of_nonneg (flag_bounds _).1]
    exact (flag_bounds _).2
  have y := elm_pieces hc h s v u b z d₀ f m
  rw [willow_window s,← abs_of_pos (by positivity : 0 < (3:ℝ)^p),← abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^p),mul_sub,mul_div_cancel₀ _ (by positivity)] at y
  have w : 0 ≤ ∑ j ∈ range m, elmRate a C (t+j) := sum_nonneg fun _ _ => elm_nn _ hc.le _
  have j := elm_tail e hc t m
  have l := (willow_sum S n).sum_le_tsum (Ico L (16^m*L)) (fun _ _ => willow_nn ..)
  rw [willow_twice] at l
  linarith only [w,j,l,(abs_le.mp y).2]


lemma willow_finite (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (g : ∀ x ∈ A, 16^t ≤ x) (n : ℕ) :
    (3:ℝ)^p*(∑ x ∈ A, willowClass S (3^p) r n x) ≤
      2*harmonicLevel S n + elmTail a C t := by
  obtain ⟨R,l⟩ := exists_nat_subset_range A
  refine le_trans ?_ (willow_upper e hc h s v u b z le_rfl n R)
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => willow_class_nn ..)) (by positivity)
  intro x m
  have j := (Nat.lt_two_pow_self (n:=R)).le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 16) R)
  exact mem_Ico.mpr ⟨g x m,(mem_range.mp (l m)).trans_le
    (j.trans (Nat.le_mul_of_pos_right _ (by positivity)))⟩

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

lemma willow_shift (m : x%(2^b*3^p) = r) :
    shortcutOddCount b x = shortcutOddCount b r ∧
    ∃ i, shortcutStep^[b] x = shortcutStep^[b] r + 3^(shortcutOddCount b r+p)*i ∧
      x = r + 2^b*(3^p*i) := by
  let i := x/(2^b*3^p)
  have f : x = r + 2^b*(3^p*i) := by
    rw [← m,← mul_assoc,Nat.mod_add_div]
  refine ⟨?_,i,?_,f⟩
  · rw [f,shortcutOddCount_add_pow]
  rw [f,shortcutIterate_add_two_pow_mul,pow_add,mul_assoc]

lemma willow_cap (l : 2^b*16^t ≤ x) (g : shortcutOddCount b x = j) :
    2^b*shortcutStep^[b] x*16^t ≤ 3^j*x*(16^t+1) := by
  rw [← intercept_sum,add_mul,mul_add (3^j*x),mul_one]
  rw [← g]
  rw [add_comm]
  exact add_le_add le_rfl ((Nat.mul_le_mul_right _ (track_intercept b x)).trans
    (by rw [Nat.mul_comm (2^b),Nat.mul_assoc];exact Nat.mul_le_mul_left _ l))

lemma willow_ceiling (s : AshSet S) (v : S ⊆ range (2^t)) (l : 2^b*16^t ≤ x)
    (m : x%(2^b*3^p)=r) (g : j = shortcutOddCount b r) (n : ℕ) :
    ((2:ℝ)^b*3^p) * willowClass S (2^b*3^p) r (j+n) x ≤
      (1+1/(16:ℝ)^t) * (3:ℝ)^(j+p) *
      willowClass S (3^(j+p)) (shortcutStep^[b] r % 3^(j+p)) n (shortcutStep^[b] x) := by
  obtain ⟨k,i,a,_⟩ := willow_shift m
  rw [← g] at k a
  have d : shortcutStep^[b] x % 3^(j+p) = shortcutStep^[b] r % 3^(j+p) := by
    rw [a,Nat.add_mul_mod_self_left]
  have u := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 16) t)).trans l
  have o : 0 < x := lt_of_lt_of_le (by positivity) l
  have h : 0 < shortcutStep^[b] x := Nat.pos_of_mul_pos_left (o.trans_le (lower_clock x b))
  have f : (2:ℝ)^b*(shortcutStep^[b] x:ℝ)*16^t ≤ 3^j*x*(16^t+1) := by
    exact_mod_cast willow_cap l k
  rw [willowClass,willowClass,ite_eq_left m,ite_eq_left d,willow_value,willow_value,
    willow_date s v u j k,pow_add]
  have z := (flag_bounds (AshHit S n (shortcutStep^[b] x))).1
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right f z]

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

lemma willow_inj (v : x%(2^b*3^p)=r) (w : y%(2^b*3^p)=r)
    (h : shortcutStep^[b] x = shortcutStep^[b] y) : x=y := by
  obtain ⟨_,i,a,m⟩ := willow_shift v
  obtain ⟨_,j,c,l⟩ := willow_shift w
  rw [a,c] at h
  have g : i=j := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel h)
  rw [m,g,l]

lemma willow_range (l : 2^b*16^t ≤ x) : 16^t ≤ shortcutStep^[b] x :=
  Nat.le_of_mul_le_mul_left (l.trans (lower_clock x b)) (by positivity)

lemma willow_image (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C)
    (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (w : D*(b+p) ≤ t) (g : j = shortcutOddCount b r)
    (hA : ∀ x ∈ A, 2^b*16^t ≤ x ∧ x%(2^b*3^p)=r) (n : ℕ) :
    ((2:ℝ)^b*3^p) * (∑ x ∈ A, willowClass S (2^b*3^p) r (j+n) x) ≤
      (1+1/(16:ℝ)^t) * (2*harmonicLevel S n + elmTail a C t) := by
  let V := shortcutStep^[b]
  have i : Set.InjOn V A := fun _ a _ c f => willow_inj (hA _ a).2 (hA _ c).2 f
  have m : ∀ x ∈ A.image V, 16^t ≤ x := by
    intro x h
    obtain ⟨y,f,rfl⟩ := mem_image.mp h
    exact willow_range (hA _ f).1
  have z : D*(j+p) ≤ t := (Nat.mul_le_mul_left D
    (Nat.add_le_add_right (g.trans_le (shortcutOddCount_le ..)) _)).trans w
  have f := willow_finite e hc h s v u z (Nat.mod_lt (V r) (by positivity)) m n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 1+1/(16:ℝ)^t))
  rw [sum_image i,← mul_assoc,mul_sum,mul_sum]
  exact sum_le_sum fun x l => willow_ceiling s v (hA x l).1 (hA x l).2 g n

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

lemma willow_sum_above (S : Finset ℕ) (q r L n N : ℕ) :
    (∑ x ∈ range N, willowAbove S q r L n x) =
      ∑ x ∈ (range N).filter (fun x => L ≤ x ∧ x%q=r), willowClass S q r n x := by
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : x%q = r <;> simp [willowAbove,willowClass,a]

lemma willow_slice_cap (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C)
    (s : AshSet S) (v : S ⊆ range (2^t)) (u : 0 < t)
    (w : D*(b+p) ≤ t) (g : j = shortcutOddCount b r)
    (l : 2^b*16^t ≤ L) (n : ℕ) :
    ((2:ℝ)^b*3^p) * harmonicSlice S (2^b*3^p) r L (j+n) ≤
      (1+1/(16:ℝ)^t) * (2*harmonicLevel S n + elmTail a C t) := by
  have f := (willow_above_sum S (2^b*3^p) r L (j+n)).hasSum.tendsto_sum_nat
  refine le_of_tendsto' (f.const_mul ((2:ℝ)^b*3^p)) fun N => ?_
  rw [willow_sum_above]
  apply willow_image e hc h s v u w g
  intro x m
  obtain ⟨_,z,a⟩ := mem_filter.mp m
  exact ⟨l.trans z,a⟩

lemma willow_scale (f : b ≤ t) : 2^b*16^t ≤ 2^(5*t) := by
  rw [pow_mul]
  have g : 2^b ≤ 2^t := Nat.pow_le_pow_right (by decide) f
  refine (Nat.mul_le_mul_right _ g).trans ?_
  rw [← mul_pow]
  exact le_rfl

lemma willow_limit_bound {w : ℕ → ℝ} (f : Tendsto w atTop (𝓝 c)) (C : ℝ)
    (e : 0 < ε) : ∃ T : ℕ, ∀ t ≥ T, ∀ n ≥ T,
      (1+1/(16:ℝ)^t) * (2*w n + elmTail 2 C t) < 2*c+ε := by
  have h : Tendsto (fun t : ℕ => 1/(16:ℝ)^t) atTop (𝓝 0) := by
    simp_rw [one_div,← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have g := ((h.const_add 1).comp (tendsto_fst : Tendsto (@Prod.fst ℕ ℕ) (atTop ×ˢ atTop)
    atTop)).mul (((f.const_mul 2).comp tendsto_snd).add ((elm_tail_zero 2 C).comp tendsto_fst))
  rw [add_zero,add_zero,one_mul,Filter.prod_atTop_atTop_eq] at g
  obtain ⟨⟨a,b⟩,z⟩ := eventually_atTop.1 (g.eventually (gt_mem_nhds (lt_add_of_pos_right _ e)))
  exact ⟨max a b,fun t m n l => z (t,n) ⟨(le_max_left ..).trans m,(le_max_right ..).trans l⟩⟩

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

/-- Remove only the part of the progression below a shared cutoff.
Its exponent can be fixed in advance from the generation alone. -/
noncomputable def harmonicSample (S : Finset ℕ) (b p r n : ℕ) :=
  ((2:ℝ)^b*3^p) * harmonicSlice S (2^b*3^p) r (2^(5*(n/4096))) n

theorem harmonic_sample :
    ∃ E : ℕ, 0 < E ∧ ∀ S : Finset ℕ, AshSet S → ∀ ρ : ℝ,
      Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ b p r n : ℕ, N ≤ n → r < 2^b*3^p → E*(b+p) ≤ n →
        |harmonicSample S b p r n - 2*(scale*ρ)| < ε := by
  obtain ⟨D,C,d,hc,h⟩ := elm_estimate 2
  refine ⟨4096*D,by omega,fun S s ρ f ε e => ?_⟩
  obtain ⟨B,m⟩ := birch_late s (show 0 < ε/6 by positivity)
  obtain ⟨R,l⟩ := exists_nat_subset_range S
  obtain ⟨N,a⟩ := Metric.tendsto_atTop.mp (harmonic_limit s f) (ε/6) (by positivity)
  obtain ⟨T,g⟩ := eventually_atTop.1 ((elm_tail_zero 2 C).eventually
    (gt_mem_nhds (show 0 < ε/3 by positivity)))
  obtain ⟨U,q⟩ := willow_limit_bound (harmonic_limit s f) C e
  refine ⟨4096*(B+R+N+T+U+1),fun b p r n i z W => ?_⟩
  let t := n/4096
  let j := shortcutOddCount b r
  have P : B+R+N+T+U+1 ≤ t := by unfold t;omega
  have w : D*(b+p) ≤ t := by rw [Nat.mul_assoc] at W;unfold t;omega
  have h₀ : b ≤ t := by have := (Nat.mul_le_mul_right _ d).trans w;omega
  have u : j ≤ b := shortcutOddCount_le ..
  have H : 4096*t ≤ n := by unfold t;omega
  have v : S ⊆ range (2^t) := l.trans (range_mono (by have := Nat.lt_two_pow_self (n:=t);omega))
  have V : S ⊆ range (2^(5*t)) :=
    v.trans (range_mono (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [abs_lt,harmonicSample]
  constructor
  · have c := willow_bound (by decide) hc h d s V (by omega) (by omega) z
      (show j = _ from rfl) (Nat.le_mul_of_pos_left (2^(5*t)) (by positivity)) (n-j)
    rw [Nat.add_sub_of_le (by omega : j ≤ n)] at c
    have y := m (4*(5*t)+1) (n-j) (by omega)
    have x := a (n-j) (by omega)
    rw [Real.dist_eq,abs_lt] at x
    have k := g (5*t) (by omega)
    change -ε < ((2:ℝ)^b*3^p)*harmonicSlice S (2^b*3^p) r (2^(5*t)) n - 2*(scale*ρ)
    linarith only [x.1,c,y,k]
  have c := willow_slice_cap (by decide) hc h s v (by omega) w (show j = shortcutOddCount b r from rfl)
    (willow_scale h₀) (n-j)
  rw [Nat.add_sub_of_le (by omega : j ≤ n)] at c
  rw [sub_lt_iff_lt_add']
  exact c.trans_lt (q t (by omega) (n-j) (by omega))

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

/-- Any admissible sequence is an independent test of the two steps.
The choice of r need not be made before looking at the table. -/
theorem harmonic_one_progression :
    ∃ E : ℕ, 0 < E ∧ ∀ b p r : ℕ → ℕ,
      (∀ᶠ n in atTop, r n < 2^(b n)*3^(p n) ∧ E*(b n + p n) ≤ n) →
      let f := fun n => harmonicSample {1} (b n) (p n) (r n) n / 2
      Tendsto (fun n => f n - harmonicLevel {1} n) atTop (𝓝 0) ∧
      ((∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ n ≥ A, scale - ε < f n) ↔
        ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  obtain ⟨E,v,h⟩ := harmonic_sample
  refine ⟨E,v,fun b p r u => ?_⟩
  obtain ⟨ρ,l,t⟩ := harmonic_law ash_one
  have g : Tendsto (fun n => harmonicSample {1} (b n) (p n) (r n) n)
      atTop (𝓝 (2*(scale*ρ))) := by
    rw [Metric.tendsto_nhds]
    intro ε e
    obtain ⟨N,m⟩ := h {1} ash_one ρ l ε e
    filter_upwards [u,eventually_ge_atTop N] with n q a
    rw [Real.dist_eq]
    exact m _ _ _ n a q.1 q.2
  have w := g.div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at w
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

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

/-- A coarse upper tail bound will keep the final test finite. -/
noncomputable def willowRoot (S : Finset ℕ) (n x : ℕ) :=
  if AshHit S n x then 1/Real.sqrt x else 0

lemma willow_root_nn (S : Finset ℕ) (n x : ℕ) : 0 ≤ willowRoot S n x := by
  rw [willowRoot]
  split <;> positivity

lemma willow_even (S : Finset ℕ) (n x : ℕ) :
    willowRoot S n (2*x) ≤ 3/4 * willowRoot S n x := by
  rw [willowRoot,willowRoot,ash_even]
  split
  · push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),one_div,one_div,mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have g : (4:ℝ)/3 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by convert g using 1;norm_num)
  rw [mul_zero]

lemma willow_odd (S : Finset ℕ) (n x : ℕ) :
    willowRoot S (n+1) (2*x+1) ≤ 2*willowRoot S n (3*x+2) := by
  have t : T (2*x+1) = 3*x+2 := by have := T_odd (odd_two_mul_add_one x);omega
  rw [willowRoot,ash_step (odd_two_mul_add_one x),t]
  split
  · rename_i h
    rw [willowRoot,ite_eq_left h.2]
    have g : Real.sqrt (↑(3*x+2) : ℝ) ≤ 2*Real.sqrt (↑(2*x+1) : ℝ) := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      push_cast
      linarith
    field_simp
    linarith
  exact mul_nonneg (by norm_num) (willow_root_nn ..)

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

lemma willow_zero (S : Finset ℕ) (N : ℕ) :
    ∑ i ∈ range N, willowRoot S 0 (2*i+1) ≤ S.card := by
  let A := (range N).filter (fun i => 2*i+1 ∈ S)
  have f : ∑ i ∈ range N, willowRoot S 0 (2*i+1) =
      ∑ i ∈ A, 1/Real.sqrt (↑(2*i+1) : ℝ) := by
    unfold A
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [willowRoot,ash_base (odd_two_mul_add_one i)]
    by_cases v : 2*i+1 ∈ S <;> simp [v]
  rw [f,← show (∑ _ ∈ S, (1:ℝ)) = S.card by simp]
  refine sum_le_sum_of_injOn (fun i => 2*i+1) (fun _ _ _ _ e => by dsimp at e;omega)
    ?_ ?_ (fun _ _ _ => by norm_num)
  · intro j m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp u).2
  intro i _
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by push_cast;linarith)) |>.trans_eq
      (by norm_num)

lemma willow_advance (S : Finset ℕ) (n k : ℕ) :
    ∑ i ∈ range (2^k), willowRoot S (n+1) (2*i+1) ≤
      2*∑ x ∈ range (2^(k+2)), willowRoot S n x := by
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun i => 3*i+2) (fun _ _ _ _ e => by dsimp at e;omega)
    ?_ (fun _ _ => willow_odd ..) (fun _ _ _ => mul_nonneg (by norm_num) (willow_root_nn ..))
  intro j u
  obtain ⟨i,m,rfl⟩ := mem_image.mp u
  rw [mem_range,pow_add]
  have := mem_range.mp m
  omega

lemma willow_accumulate (S : Finset ℕ) (n : ℕ) (z : 0 ≤ c)
    (u : ∀ k : ℕ, ∑ i ∈ range (2^k), willowRoot S n (2*i+1) ≤ c) (k : ℕ) :
    ∑ x ∈ range (2^k), willowRoot S n x ≤ 4*c := by
  induction k with
  | zero =>
    simp only [pow_zero,sum_range_one,willowRoot,Nat.cast_zero,Real.sqrt_zero,div_zero,ite_self]
    positivity
  | succ k ih =>
    rw [pow_succ',sum_two_mul,sum_add_distrib]
    have w := (sum_le_sum (s:=range (2^k)) fun x _ => willow_even S n x)
    rw [← mul_sum] at w
    linarith only [ih,w,u k]

theorem willow_half_power (S : Finset ℕ) (n k : ℕ) :
    ∑ x ∈ range (2^k), willowRoot S n x ≤ 4*S.card*(8:ℝ)^n := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero,mul_one]
    exact willow_accumulate _ _ (by positivity) (fun _ => willow_zero ..) k
  | succ n ih =>
    rw [pow_succ]
    have q := willow_accumulate S (n+1)
      (show 0 ≤ 2*(4*(S.card:ℝ)*8^n) by positivity)
      (fun j => (willow_advance S n j).trans (mul_le_mul_of_nonneg_left (ih _) (by norm_num))) k
    linarith

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

lemma willow_root_sum (S : Finset ℕ) (n : ℕ) :
    Summable (willowRoot S n) ∧ ∑' x, willowRoot S n x ≤ 4*S.card*(8:ℝ)^n := by
  have v (N : ℕ) : ∑ x ∈ range N, willowRoot S n x ≤ 4*S.card*(8:ℝ)^n :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_two_pow_self (n:=N)).le)
      (fun _ _ _ => willow_root_nn ..)).trans (willow_half_power ..)
  have f := summable_of_sum_range_le (willow_root_nn S n) v
  exact ⟨f,le_of_tendsto' f.hasSum.tendsto_sum_nat v⟩

lemma willow_tail_one (u : 2^(12*n) ≤ x) (S : Finset ℕ) (q r L : ℕ) :
    willowAbove S q r L n x ≤ willowRoot S n x/(64:ℝ)^n := by
  have o : 0 < x := lt_of_lt_of_le (by positivity) u
  have h : (64:ℝ)^n ≤ Real.sqrt x := by
    refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
    rw [← pow_mul,Nat.mul_comm, pow_mul]
    rw [pow_mul] at u
    exact_mod_cast u
  refine (willow_above_le ..).trans ?_
  rw [willowClass]
  split
  · rw [willow_value,willowRoot]
    by_cases v : AshHit S n x
    · rw [flag_yes v,ite_eq_left v]
      have g := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (x:ℝ))
      rw [Real.mul_self_sqrt (by positivity)] at g
      field_simp
      linarith
    rw [flag_no v,ite_eq_right v,zero_div,zero_div]
  exact div_nonneg (willow_root_nn ..) (by positivity)

lemma willow_tail (S : Finset ℕ) (q r L n : ℕ) :
    harmonicSlice S q r L n - ∑ x ∈ range (2^(12*n)), willowAbove S q r L n x ≤
      4*S.card*(8:ℝ)^n/(64:ℝ)^n := by
  obtain ⟨s,v⟩ := willow_root_sum S n
  refine le_trans ?_ (div_le_div_of_nonneg_right v (by positivity : 0 ≤ (64:ℝ)^n))
  rw [← tsum_div_const]
  refine le_of_tendsto_of_tendsto
    ((willow_above_sum S q r L n).hasSum.tendsto_sum_nat.sub_const _)
    (s.div_const _).hasSum.tendsto_sum_nat ?_
  filter_upwards [eventually_ge_atTop (2^(12*n))] with N h
  rw [← sum_Ico_eq_sub _ h]
  refine (sum_le_sum (fun x m => willow_tail_one (mem_Ico.mp m).1 S q r L)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (fun _ m => mem_range.mpr (mem_Ico.mp m).2)
    (fun _ _ _ => div_nonneg (willow_root_nn ..) (by positivity))

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

/-- Reciprocal mass from one finite arithmetic window. Division by
two converts starts of both parities to the odd normalization. -/
noncomputable def harmonicWindow (S : Finset ℕ) (b p r n : ℕ) :=
  ((2:ℝ)^b*3^p) * (∑ x ∈ range (2^(12*n)),
    willowAbove S (2^b*3^p) r (2^(5*(n/4096))) n x) / 2

lemma willow_modulus (l : b+p ≤ n) : (2:ℝ)^b*3^p ≤ 4^n := by
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) l)
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)

theorem harmonic_window_error (S : Finset ℕ) (l : b+p ≤ n) (r : ℕ) :
    |harmonicSample S b p r n / 2 - harmonicWindow S b p r n| ≤
      2*S.card*(1/2:ℝ)^n := by
  let L : ℕ := 2^(5*(n/4096))
  let q := 2^b*3^p
  have v := willow_tail S q r L n
  have u := (willow_above_sum S q r L n).sum_le_tsum (range (2^(12*n)))
    (fun _ _ => willow_above_nn ..)
  change _ ≤ harmonicSlice S q r L n at u
  rw [harmonicSample,harmonicWindow,← sub_div,← mul_sub]
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr u)) (by norm_num))]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (willow_modulus l) v (sub_nonneg.mpr u) (by positivity)) (by norm_num)).trans ?_
  have h : (4:ℝ)^n*8^n / 64^n = (1/2:ℝ)^n := by
    rw [← mul_pow,← div_pow];norm_num
  rw [← h]
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

theorem harmonic_table (S : Finset ℕ) (b p r n : ℕ) :
    harmonicWindow S b p r n = ((2:ℝ)^b*3^p) *
      (∑ x ∈ Ico (2^(5*(n/4096))) (2^(12*n)),
        if x%(2^b*3^p) = r ∧ AshHit S n x then 1/(x:ℝ) else 0) / 2 := by
  have g : (range (2^(12*n))).filter (fun x => 2^(5*(n/4096)) ≤ x) =
      Ico (2^(5*(n/4096))) (2^(12*n)) := by ext x;simp [and_comm]
  rw [harmonicWindow,← g,sum_filter]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rw [willowAbove,willowClass,willow_value]
  by_cases a : AshHit S n x
  · rw [flag_yes a]
    simp [a]
  rw [flag_no a]
  simp [a]

theorem harmonic_progression_window :
    ∃ E : ℕ, 0 < E ∧ ∀ S : Finset ℕ, AshSet S → ∀ ρ : ℝ,
      Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ) →
      ∀ b p r : ℕ → ℕ,
      (∀ᶠ n in atTop, r n < 2^(b n)*3^(p n) ∧ E*(b n + p n) ≤ n) →
      Tendsto (fun n => harmonicWindow S (b n) (p n) (r n) n) atTop (𝓝 (scale*ρ)) := by
  obtain ⟨E,v,h⟩ := harmonic_sample
  refine ⟨E,v,fun S s ρ f b p r u => ?_⟩
  have g : Tendsto (fun n => harmonicSample S (b n) (p n) (r n) n)
      atTop (𝓝 (2*(scale*ρ))) := by
    rw [Metric.tendsto_nhds]
    intro ε e
    obtain ⟨N,m⟩ := h S s ρ f ε e
    filter_upwards [u,eventually_ge_atTop N] with n q a
    rw [Real.dist_eq]
    exact m _ _ _ n a q.1 q.2
  have w := g.div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at w
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*(S.card:ℝ))
  rw [mul_zero] at t
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [u,Metric.tendsto_nhds.mp w (ε/2) (half_pos e),
    t.eventually (gt_mem_nhds (half_pos e))] with n q a z
  have y := harmonic_window_error S ((Nat.le_mul_of_pos_left _ v).trans q.2) (r n)
  rw [Real.dist_eq] at a ⊢
  exact lt_of_le_of_lt (abs_sub_le _ (harmonicSample S (b n) (p n) (r n) n / 2) _)
    (by rw [abs_sub_comm];linarith only [y,a,z])

end CollatzConjecture.Ceiling.HarmonicProgressions

namespace CollatzConjecture.Ceiling.HarmonicProgressions
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure HarmonicResidues PassageCount ComponentContrast HighComponentPower UniformPassagePower JointGridLaw HarmonicClock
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

/-- Any admissible sequence is an independent test of the two steps.
The choice of r need not be made before looking at the table. -/
theorem harmonic_window_test :
    ∃ E : ℕ, 0 < E ∧ ∀ b p r : ℕ → ℕ,
      (∀ᶠ n in atTop, r n < 2^(b n)*3^(p n) ∧ E*(b n + p n) ≤ n) →
      let f := fun n => harmonicWindow {1} (b n) (p n) (r n) n
      Tendsto (fun n => f n - harmonicLevel {1} n) atTop (𝓝 0) ∧
      ((∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ n ≥ A, scale - ε < f n) ↔
        ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  obtain ⟨E,v,h⟩ := harmonic_progression_window
  refine ⟨E,v,fun b p r u => ?_⟩
  obtain ⟨ρ,l,t⟩ := harmonic_law ash_one
  have w := h {1} ash_one ρ l b p r u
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

end CollatzConjecture.Ceiling.HarmonicProgressions
