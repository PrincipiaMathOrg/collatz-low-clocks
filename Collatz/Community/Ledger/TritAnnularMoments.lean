import Collatz.Community.Ledger.TritPhaseMoments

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
# Shrinking dyadic intervals and positive trit frequencies

Compare Anton Shakov n-69b0256e63. Use h_j=3^j times the community
Syracuse PMF, r_j=h_{j+1}-h_j, chi(z)=exp(2 pi i log_2 z) and
I_l=(R/2^(l+1),R/2^l]. Both parities are included in each layer.

* cove_unit_pair. For 0<R<1/9 and each natural m, sum
     (2/3) r_j(y)/y conj(chi(y/3^j)^m)
  on the units with y/3^j in I_l, j>=2. The limit as l tends to
  infinity is (2/3) conj(prismCoeff m), both for the infinite
  sum and if we discard ALL depths above l. Here 2/3 converts
  to the unit normalization in the note. cove_unit_cut permits
  any cutoff at least l minus a fixed constant eventually.
* cove_limit, cove_infinite. In the full-table normalization and
  with positive frequencies the common limit is prismCoeff m,
  on the entire range 0<R<1/2.
* cove_variation_bound, cove_test. Even the sum of absolute
  contributions is bounded by 2 sum_x pathWeight(x,l)|D(x)|,
  D(x)=newTrit(0,x). This absolute sum goes to zero iff every
  positive orbit is bounded.
* cove_eval. Exact finite transport from D. The normalized real
  location falls by a factor in [1/2,2/3] per shortcut. Each
  source visits each interval on one or two consecutive dates.
  At each double visit its reserve halves. On an escaping path
  the lag behind l stays bounded. Infinitely many even steps
  eventually save any fixed number of trits.

This formalizes a frequency identity with the project's trit law.
No decay sufficient to establish boundedness is claimed.
-/

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- A column at a fixed trit depth, tested on all rows, with
each row centered at its own first available table. -/
noncomputable def coveColumn (k : ℕ) (g : ℕ → ℝ) :=
  ∑ y ∈ range (3^k), g y * pulse k y

noncomputable def coveSeed (k : ℕ) (g : ℕ → ℝ) :=
  ∑ y ∈ range (3^k), g y * newTrit 0 y

noncomputable def coveDiff (k : ℕ) (g : ℕ → ℝ) :=
  coveColumn (k+1) g - coveColumn k g

noncomputable def coveEven (g : ℕ → ℝ) (x : ℕ) :=
  if Odd x then 0 else g (T x)*factor x
noncomputable def coveOdd (g : ℕ → ℝ) (x : ℕ) :=
  if Odd x then g (T x)*factor x else 0

lemma cove_dual (k : ℕ) (g : ℕ → ℝ) :
    coveColumn (k+1) g = coveSeed k g + coveColumn (k+1) (coveEven g) +
      coveColumn k (coveOdd g) := by
  have h : coveColumn k (coveOdd g) =
      ∑ y ∈ range (3^(k+1)), coveOdd g y * pulse k y :=
    (finite_defect (g:=fun y => coveOdd g y * pulse k y)
      (fun y e => by rw [pulse_boundary e,mul_zero])
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ k))).symm
  rw [h,add_assoc,coveColumn,pulse_dual,coveColumn,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases q : Odd x <;> simp [emitPulse,coveOdd,coveEven,q,mul_assoc]

lemma cove_renewal (k : ℕ) (g : ℕ → ℝ) :
    coveDiff (k+1) g = coveSeed (k+1) g - coveSeed k g +
      coveDiff (k+1) (coveEven g) + coveDiff k (coveOdd g) := by
  rw [coveDiff,cove_dual,cove_dual k g,coveDiff,coveDiff]
  ring

lemma cove_zero (g : ℕ → ℝ) : coveDiff 0 g = 0 := by
  have v (x : ℕ) : pulse 1 x = 0 := pulse_out (by unfold kk;omega)
  simp [coveDiff,coveColumn,v,pulse_at_zero]

lemma cove_seed_zero (g : ℕ → ℝ) : coveSeed 0 g = 0 := by
  have e : ¬High 0 := fun t => (high_pos t).false
  simp [coveSeed,newTrit_off e]

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma cove_diff (k : ℕ) (g : ℕ → ℝ) :
    coveDiff k g = ∑ y ∈ range (3^k), g y * (hRow (k+1) y - hRow k y) := by
  rcases Nat.eq_zero_or_pos k with rfl|u
  · simp [cove_zero,hRow]
  have z : ∀ y ≥ 3^k, g y * pulse (k+1) y = 0 := by
    intro y h
    have r := (fits_trits (y:=y) u).not.mpr h.not_gt
    rw [pulse_out (show k+1 ≤ kk y by omega),mul_zero]
  rw [coveDiff,coveColumn,finite_defect z (Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.le_succ k)),coveColumn,← sum_sub_distrib]
  refine sum_congr rfl fun y e => ?_
  have h := (fits_trits u).mpr (mem_range.mp e)
  rw [pulse_inside (h.trans (Nat.le_succ _)),pulse_inside h,← mul_sub,sub_sub_sub_cancel_right]

lemma cove_add (k : ℕ) (f g : ℕ → ℝ) :
    coveDiff k (fun y => f y + g y) = coveDiff k f + coveDiff k g := by
  simp only [cove_diff,add_mul,sum_add_distrib]

noncomputable def coveStart (k : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ x ∈ range (3^k), f (kk x) x * newTrit 0 x

lemma cove_start (k : ℕ) (f : ℕ → ℕ → ℝ) :
    coveStart (k+1) f - coveStart k f = coveSeed (k+1) (f (k+1)) - coveSeed k (f (k+1)) := by
  have t := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (Nat.le_succ k)
  rw [coveStart,coveStart,coveSeed,coveSeed,← sum_Ico_eq_sub _ t,← sum_Ico_eq_sub _ t]
  refine sum_congr rfl fun y e => ?_
  obtain ⟨l,r⟩ := mem_Ico.mp e
  have h : kk y ≤ k+1 := (fits_trits (Nat.succ_pos k)).mpr r
  have b : ¬kk y ≤ k := fun z =>
    l.not_gt ((level_top y).trans_le (Nat.pow_le_pow_right (by decide) z))
  rw [show kk y = k+1 by omega]

noncomputable def coveNext (f : ℕ → ℕ → ℝ) (k x : ℕ) :=
  f (k+x%2) (T x)*factor x

lemma cove_next (k : ℕ) (f : ℕ → ℕ → ℝ) :
    coveDiff k (coveNext f k) =
      coveDiff k (coveEven (f k)) + coveDiff k (coveOdd (f (k+1))) := by
  rw [← cove_add]
  congr 1
  funext x
  rcases Nat.even_or_odd x with e|o
  · simp [coveNext,coveEven,coveOdd,Nat.not_odd_iff_even.mpr e,Nat.even_iff.mp e]
  simp [coveNext,coveEven,coveOdd,o,Nat.odd_iff.mp o]

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def coveTotal (k : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ j ∈ range (k+1), coveDiff j (f j)

lemma cove_one (k : ℕ) (f : ℕ → ℕ → ℝ) :
    coveTotal k f = coveStart k f + coveTotal k (coveNext f) -
      coveDiff k (coveOdd (f (k+1))) := by
  induction k with
  | zero =>
    have e : ¬High 0 := fun t => (high_pos t).false
    simp [coveTotal,cove_zero,coveStart,newTrit_off e]
  | succ k ih =>
    unfold coveTotal at *
    rw [sum_range_succ,sum_range_succ _ (k+1),ih,cove_next (k+1),cove_renewal k (f (k+1))]
    linarith only [cove_start k f]

def coveSupported (k : ℕ) (f : ℕ → ℕ → ℝ) := ∀ j > k, ∀ x, f j x = 0

lemma cove_preserve {f : ℕ → ℕ → ℝ} (p : coveSupported k f) :
    coveSupported k (coveNext f) := by
  intro j u x
  rw [coveNext,p _ (u.trans_le (Nat.le_add_right ..)),zero_mul]

lemma cove_transport {f : ℕ → ℕ → ℝ} (p : coveSupported k f) :
    coveTotal k f = coveStart k f + coveTotal k (coveNext f) := by
  rw [cove_one]
  have e : ∀ x, f (k+1) x = 0 := p _ (Nat.lt_succ_self _)
  simp [cove_diff,coveOdd,e]

lemma cove_iterations {f : ℕ → ℕ → ℝ} (p : coveSupported k f) (n : ℕ) :
    coveTotal k f =
      (∑ i ∈ range n, coveStart k (coveNext^[i] f)) + coveTotal k (coveNext^[n] f) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [cove_transport p,ih (cove_preserve p),sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    ring

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def covePosition (j x i : ℕ) :=
  (T^[i] x:ℝ) / 3^(j+shortcutOddCount i x)

/-- Every ordinary shortcut spends one bit. Only odd inputs spend
one trit. The normalized position shrinks by a factor in [1/2,2/3]. -/
lemma cove_step (j x i : ℕ) :
    covePosition j x (i+1) * factor (T^[i] x) = covePosition j x i / 2 := by
  have g (y : ℕ) : (T y:ℝ) * factor y = y * (3:ℝ)^(y%2)/2 := by
    rcases Nat.even_or_odd y with ⟨z,e⟩|o
    · have h : Even y := ⟨z,e⟩
      rw [factor,ite_eq_right (Nat.not_odd_iff_even.mpr h),Nat.even_iff.mp h,e,
        ← two_mul,T_even,pow_zero]
      push_cast
      ring
    have e : 2*(T y:ℝ) = 3*y+1 := by exact_mod_cast T_odd o
    rw [factor,ite_eq_left o,Nat.odd_iff.mp o,pow_one]
    field_simp
    linarith only [congrArg (fun z : ℝ => z*y) e]
  have r : shortcutOddCount (i+1) x = shortcutOddCount i x + T^[i] x % 2 :=
    shortcutOddCount_succ_last ..
  rw [covePosition,covePosition,r,← Nat.add_assoc,pow_add _ (j+_),Function.iterate_succ_apply',
    div_mul_eq_mul_div,g]
  field_simp

lemma cove_floor (x : ℕ) : 3/4 ≤ factor x := by
  rw [factor]
  split
  · rename_i h
    have g : (1:ℝ) ≤ x := by exact_mod_cast h.pos
    field_simp
    linarith
  norm_num

lemma cove_nn (j x i : ℕ) : 0 ≤ covePosition j x i := by
  unfold covePosition
  positivity

lemma cove_rate (j x i : ℕ) : 3 * covePosition j x (i+1) ≤ 2*covePosition j x i := by
  linarith only [cove_step j x i,mul_le_mul_of_nonneg_left (cove_floor (T^[i] x))
    (cove_nn j x (i+1))]

lemma cove_down (j x : ℕ) : Antitone (covePosition j x) :=
  antitone_nat_of_succ_le fun i => by linarith [cove_rate j x i,cove_nn j x i]

lemma cove_scale (j x i : ℕ) :
    2^i * covePosition j x i * pathWeight x i = x / (3:ℝ)^j := by
  induction i with
  | zero => simp [covePosition,pathWeight,shortcutOddCount]
  | succ i ih =>
    rw [pow_succ,path_end,← ih]
    linear_combination 2 * 2^i * pathWeight x i * cove_step j x i

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

def coveBand (R : ℝ) (l : ℕ) (u : ℝ) :=
  R/2 < 2^l * u ∧ 2^l * u ≤ R

lemma cove_two (j x i : ℕ) :
    2 * covePosition j x (i+2) ≤ covePosition j x i := by
  linarith only [cove_rate j x (i+1),cove_rate j x i,cove_nn j x i]

lemma cove_pairs (j x n : ℕ) :
    2^n * covePosition j x (2*n) ≤ covePosition j x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (cove_two ..) (by positivity)).trans ih

lemma cove_cutoff (l : ℕ) (u : 0 < C) :
    ∃ n : ℕ, ∀ j x, x < 3^j → ∀ i ≥ n, ¬coveBand C l (covePosition j x i) := by
  obtain ⟨a,h⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (2^l/(C/2)))).exists
  have g : (2:ℝ)^l ≤ 2^a*(C/2) := (div_le_iff₀ (by positivity)).mp h
  refine ⟨2*a,fun j x q i v p => ?_⟩
  have z : covePosition j x 0 ≤ 1 := by
    simp only [covePosition,shortcutOddCount,Nat.add_zero,Function.iterate_zero_apply]
    exact div_le_one_of_le₀ (by exact_mod_cast q.le) (by positivity)
  have w := (mul_le_mul_of_nonneg_left (cove_down j x v)
    (show (0:ℝ) ≤ 2^a by positivity)).trans ((cove_pairs ..).trans z)
  have f := mul_le_mul_of_nonneg_right g (cove_nn j x i)
  linarith only [p.1,f,mul_le_mul_of_nonneg_right w (half_pos u).le]

lemma cove_adjacent {l : ℕ} (u : coveBand C l (covePosition j x i))
    (v : coveBand C l (covePosition j x t)) : t ≤ i+1 := by
  by_contra! h
  have f := (mul_le_mul_of_nonneg_left (cove_down j x (show i+2 ≤ t by omega))
    (by norm_num : (0:ℝ) ≤ 2)).trans (cove_two ..)
  linarith only [u.2,v.1,mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ 2^l by positivity)]

lemma cove_card (R : ℝ) (l j x n : ℕ) :
    ((range n).filter (fun i => coveBand R l (covePosition j x i))).card ≤ 2 := by
  let S := (range n).filter (fun i => coveBand R l (covePosition j x i))
  by_cases q : S.Nonempty
  · have u := S.min'_mem q
    have d : S ⊆ {S.min' q, S.min' q+1} := by
      intro i v
      have := S.min'_le i v
      have := cove_adjacent (mem_filter.mp u).2 (mem_filter.mp v).2
      simp only [mem_insert,mem_singleton]
      omega
    exact (card_le_card d).trans (by simp)
  have e : S = ∅ := not_nonempty_iff_eq_empty.mp q
  exact (show S.card ≤ 2 by simp [e])

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma cove_iterate (f : ℕ → ℕ → ℝ) (i j x : ℕ) :
    coveNext^[i] f j x = f (j+shortcutOddCount i x) (T^[i] x) * pathWeight x i := by
  induction i generalizing j x with
  | zero => simp [pathWeight,shortcutOddCount]
  | succ i ih =>
    have e : shortcutOddCount (i+1) x = shortcutOddCount i (T x) + x%2 :=
      shortcutOddCount_succ_mod ..
    rw [Function.iterate_succ_apply',coveNext,ih,e,pathWeight,Function.iterate_succ_apply,
      show j+x%2+shortcutOddCount i (T x) = j+(shortcutOddCount i (T x) + x%2) by omega]
    ring

variable {l : ℕ}

def coveStop (R : ℝ) (l n : ℕ) :=
  ∀ j x, x < 3^j → ∀ i ≥ n, ¬coveBand R l (covePosition j x i)

noncomputable def coveWatch (K : ℕ) (R : ℝ) (l : ℕ) (f : ℝ → ℝ) (j x : ℕ) :=
  if j ≤ K ∧ coveBand R l (x/3^j) then f (x/3^j) else 0

lemma cove_watch_supported (K : ℕ) (R : ℝ) (l : ℕ) (f : ℝ → ℝ) :
    coveSupported K (coveWatch K R l f) :=
  fun _ e _ => ite_eq_right (fun v => e.not_ge v.1)

lemma cove_vanish (K : ℕ) (f : ℝ → ℝ) (v : coveStop C l n) :
    coveTotal K (coveNext^[n] (coveWatch K C l f)) = 0 := by
  refine sum_eq_zero fun j _ => ?_
  rw [cove_diff]
  refine sum_eq_zero fun x e => ?_
  rw [cove_iterate,coveWatch,ite_eq_right (fun p =>
    v j x (mem_range.mp e) n le_rfl p.2),zero_mul,zero_mul]

lemma cove_walk (K : ℕ) (f : ℝ → ℝ) (v : coveStop C l n) :
    coveTotal K (coveWatch K C l f) = ∑ x ∈ range (3^K), newTrit 0 x *
      ∑ i ∈ range n, (if kk x + shortcutOddCount i x ≤ K ∧
        coveBand C l (covePosition (kk x) x i) then
          pathWeight x i * f (covePosition (kk x) x i) else 0) := by
  rw [cove_iterations (cove_watch_supported K C l f) n,cove_vanish K f v,add_zero]
  unfold coveStart
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [cove_iterate,coveWatch,covePosition]
  split <;> ring

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {l : ℕ}

noncomputable def coveLayer (R : ℝ) (l : ℕ) (g : ℝ → ℂ) (j : ℕ) :=
  ∑ y ∈ range (3^j), if coveBand R l (y/3^j) then
    (hRow (j+1) y - hRow j y:ℝ) * g (y/3^j) else 0

noncomputable def coveWindow (K : ℕ) (R : ℝ) (l : ℕ) (g : ℝ → ℂ) :=
  ∑ j ∈ range (K+1), coveLayer R l g j

noncomputable def coveGuest (K : ℕ) (R : ℝ) (l : ℕ) (g : ℝ → ℂ) (n x : ℕ) :=
  ∑ i ∈ range n, if kk x + shortcutOddCount i x ≤ K ∧
    coveBand R l (covePosition (kk x) x i) then
      (pathWeight x i:ℂ) * g (covePosition (kk x) x i) else 0

lemma cove_real (K : ℕ) (R : ℝ) (l : ℕ) (f : ℝ → ℝ) :
    coveTotal K (coveWatch K R l f) = ∑ j ∈ range (K+1),
      ∑ y ∈ range (3^j), if coveBand R l (y/3^j) then
        (hRow (j+1) y - hRow j y) * f (y/3^j) else 0 := by
  refine sum_congr rfl fun j e => ?_
  rw [cove_diff]
  refine sum_congr rfl fun y _ => ?_
  simp only [coveWatch,Nat.le_of_lt_succ (mem_range.mp e),true_and]
  split <;> ring

theorem cove_complex (K : ℕ) (g : ℝ → ℂ) (v : coveStop C l n) :
    coveWindow K C l g = ∑ x ∈ range (3^K), (newTrit 0 x:ℂ) * coveGuest K C l g n x := by
  apply Complex.ext
  · have t := cove_walk K (fun z => (g z).re) v
    rw [cove_real] at t
    simpa only [coveWindow,coveLayer,coveGuest,Complex.re_sum,apply_ite Complex.re,
      Complex.zero_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using t
  have t := cove_walk K (fun z => (g z).im) v
  rw [cove_real] at t
  simpa only [coveWindow,coveLayer,coveGuest,Complex.im_sum,apply_ite Complex.im,
    Complex.zero_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using t

lemma cove_off (g : ℝ → ℂ) (n l : ℕ) (u : 3^K ≤ x) :
    coveGuest K C l g n x = 0 := by
  refine sum_eq_zero fun i _ => ite_eq_right fun e => ?_
  exact u.not_gt ((level_top x).trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_right ..).trans e.1)))

theorem cove_series (K : ℕ) (g : ℝ → ℂ) (v : coveStop C l n) :
    coveWindow K C l g = ∑' x, (newTrit 0 x:ℂ) * coveGuest K C l g n x := by
  rw [cove_complex K g v,tsum_eq_sum (s:=range (3^K)) (fun x e => by
    rw [cove_off g n l (le_of_not_gt (mt mem_range.mpr e)),mul_zero])]

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

lemma cove_date_exists (l x : ℕ) (u : 0 < C) :
    ∃ i : ℕ, 2^l * covePosition (kk x) x i ≤ C := by
  obtain ⟨a,h⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (2^l/C))).exists
  have g : (2:ℝ)^l ≤ 2^a*C := (div_le_iff₀ u).mp h
  have z : covePosition (kk x) x 0 ≤ 1 := by
    simp only [covePosition,shortcutOddCount,Nat.add_zero,Function.iterate_zero_apply]
    exact div_le_one_of_le₀ (by exact_mod_cast (level_top x).le) (by positivity)
  have f := mul_le_mul_of_nonneg_right g (cove_nn (kk x) x (2*a))
  exact ⟨2*a,by linarith only [f,mul_le_mul_of_nonneg_right ((cove_pairs (kk x) x a).trans z) u.le]⟩

noncomputable def coveDate (R : ℝ) (x l : ℕ) :=
  if u : 0 < R then Nat.find (cove_date_exists l x u) else 0

lemma cove_below (l x : ℕ) (u : 0 < C) :
    2^l * covePosition (kk x) x (coveDate C x l) ≤ C := by
  rw [coveDate,dite_eq_left u]
  exact Nat.find_spec (cove_date_exists l x u)

lemma cove_date_iff (u : 0 < C) :
    coveDate C x l ≤ i ↔ 2^l * covePosition (kk x) x i ≤ C := by
  refine ⟨fun e => (mul_le_mul_of_nonneg_left (cove_down _ _ e)
    (by positivity : 0 ≤ (2:ℝ)^l)).trans (cove_below l x u),fun e => ?_⟩
  rw [coveDate,dite_eq_left u]
  exact Nat.find_min' (cove_date_exists l x u) e

lemma cove_above (l : ℕ) (g : High x) (v : C < 1/2) :
    C < 2^l * covePosition (kk x) x 0 := by
  have t : (1:ℝ)/2 ≤ covePosition (kk x) x 0 := by
    simp only [covePosition,shortcutOddCount,Nat.add_zero,Function.iterate_zero_apply]
    rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm (x:ℝ)]
    exact_mod_cast (show 3^kk x ≤ 2*x from g)
  exact (v.trans_le t).trans_le (le_mul_of_one_le_left (cove_nn ..)
    (one_le_pow₀ (by norm_num)))

lemma cove_enter (l : ℕ) (u : 0 < C) (v : C < 1/2) (g : High x) :
    coveBand C l (covePosition (kk x) x (coveDate C x l)) := by
  refine ⟨?_,cove_below l x u⟩
  cases h : coveDate C x l with
  | zero => linarith only [cove_above l g v,u]
  | succ i =>
    have e : C < 2^l * covePosition (kk x) x i :=
      lt_of_not_ge (mt (cove_date_iff u).mpr (by omega))
    have f := (mul_le_of_le_one_right (cove_nn (kk x) x (i+1)) (factor_le (T^[i] x)))
    rw [cove_step] at f
    linarith only [e,mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ 2^l by positivity)]

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

lemma cove_visit_iff (u : 0 < C) :
    coveBand C l (covePosition (kk x) x i) ↔
      coveDate C x l ≤ i ∧ i < coveDate C x (l+1) := by
  rw [← not_le,cove_date_iff u,cove_date_iff u,not_le,pow_succ,coveBand,and_comm]
  exact and_congr_right fun _ => by constructor <;> intro t <;> linarith

lemma cove_gap (l : ℕ) (u : 0 < C) (v : C < 1/2) (g : High x) :
    coveDate C x l < coveDate C x (l+1) ∧ coveDate C x (l+1) ≤ coveDate C x l + 2 := by
  refine ⟨((cove_visit_iff u).mp (cove_enter l u v g)).2, (cove_date_iff u).mpr ?_⟩
  rw [pow_succ,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (cove_two ..) (by positivity)).trans (cove_below l x u)

lemma cove_min_date (l : ℕ) (u : 0 < C) (v : C < 1/2) (g : High x) :
    l ≤ coveDate C x l := by
  induction l with
  | zero => exact Nat.zero_le _
  | succ l ih => exact Nat.succ_le_of_lt (ih.trans_lt (cove_gap l u v g).1)

lemma cove_late (u : 0 < C) (v : C < 1/2) (g : High x) :
    Tendsto (coveDate C x) atTop atTop :=
  tendsto_atTop_mono (fun l => cove_min_date l u v g) tendsto_id

noncomputable def coveTone (m : ℕ) (z : ℝ) : ℂ := (prism z:ℂ)^m

noncomputable def coveNote (m x i : ℕ) :=
  (pathWeight x i:ℂ) * coveTone m (covePosition (kk x) x i)

noncomputable def coveSelect (K m x i : ℕ) :=
  if kk x + shortcutOddCount i x ≤ K then coveNote m x i else 0

lemma cove_note_norm (m x i : ℕ) : ‖coveNote m x i‖ = pathWeight x i := by
  rw [coveNote,coveTone,norm_mul,Complex.norm_real,Real.norm_of_nonneg (path_range ..).1.le,
    norm_pow,Circle.norm_coe,one_pow,mul_one]

lemma cove_select_norm (K m x i : ℕ) : ‖coveSelect K m x i‖ ≤ pathWeight x i := by
  rw [coveSelect]
  split
  · exact (cove_note_norm ..).le
  rw [norm_zero]
  exact (path_range ..).1.le

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

noncomputable def coveTake (K : ℕ) (R : ℝ) (m x l : ℕ) :=
  coveSelect K m x (coveDate R x l) +
    if coveDate R x l + 1 < coveDate R x (l+1)
      then coveSelect K m x (coveDate R x l + 1) else 0

lemma cove_take_bound (K m x l : ℕ) (R : ℝ) :
    ‖coveTake K R m x l‖ ≤ 2 * pathWeight x (coveDate R x l) := by
  rw [coveTake,two_mul]
  refine (norm_add_le ..).trans (add_le_add (cove_select_norm ..) ?_)
  split
  · exact (cove_select_norm ..).trans (path_anti _ (Nat.le_succ _))
  rw [norm_zero]
  exact (path_range ..).1.le

lemma cove_sum_split (f : ℕ → ℂ) (e : i < j) (h : j ≤ i+2)
    (u : ∀ t, i ≤ t → t < j → t < n) :
    (∑ t ∈ range n, if i ≤ t ∧ t < j then f t else 0) =
      f i + if i+1 < j then f (i+1) else 0 := by
  have v := u i le_rfl e
  rw [← sum_filter]
  by_cases q : i+1 < j
  · have := u (i+1) (Nat.le_succ i) q
    have d : ((range n).filter fun t => i ≤ t ∧ t < j) = {i,i+1} := by
      ext t
      simp only [mem_filter,mem_range,mem_insert,mem_singleton]
      omega
    rw [d,ite_eq_left q,sum_insert (by simp),sum_singleton]
  have d : ((range n).filter fun t => i ≤ t ∧ t < j) = {i} := by
    ext t
    simp only [mem_filter,mem_range,mem_singleton]
    omega
  rw [d,ite_eq_right q,sum_singleton,add_zero]

lemma cove_take (K m : ℕ) (u : 0 < C) (v : C < 1/2) (g : High x)
    (s : coveStop C l n) :
    coveGuest K C l (coveTone m) n x = coveTake K C m x l := by
  have d := cove_gap l u v g
  rw [coveTake,← cove_sum_split (n:=n) _ d.1 d.2 (fun t a b =>
    lt_of_not_ge fun y => s _ _ (level_top x) t y ((cove_visit_iff u).mpr ⟨a,b⟩))]
  refine sum_congr rfl fun i _ => ?_
  simp only [cove_visit_iff u,coveSelect,coveNote]
  split_ifs <;> first | rfl | tauto

theorem cove_eval (K m l : ℕ) (u : 0 < C) (v : C < 1/2) :
    coveWindow K C l (coveTone m) = ∑' x, (newTrit 0 x:ℂ) * coveTake K C m x l := by
  obtain ⟨n,h⟩ := cove_cutoff l u
  rw [cove_series _ _ (show coveStop C l n from h)]
  refine tsum_congr fun x => ?_
  by_cases g : High x
  · rw [cove_take K m u v g h]
  rw [newTrit_off g,Complex.ofReal_zero,zero_mul,zero_mul]

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

noncomputable def coveReserve (R : ℝ) (x l : ℕ) :=
  2^l * covePosition (kk x) x (coveDate R x l) * pathWeight x (coveDate R x l)

lemma cove_reserve_nn (R : ℝ) (x l : ℕ) : 0 ≤ coveReserve R x l :=
  mul_nonneg (mul_nonneg (by positivity) (cove_nn ..)) (path_range ..).1.le

lemma cove_reserve_le (x l : ℕ) (u : 0 < C) : coveReserve C x l ≤ C :=
  (mul_le_of_le_one_right (mul_nonneg (by positivity) (cove_nn ..))
    (path_range ..).2).trans (cove_below l x u)

lemma cove_reserve_id (R : ℝ) (x l : ℕ) :
    2^coveDate R x l * coveReserve R x l = 2^l * (x / (3:ℝ)^kk x) := by
  rw [coveReserve,← cove_scale (kk x) x (coveDate R x l)]
  ring

lemma cove_double (l : ℕ) (u : 0 < C) (v : C < 1/2) (g : High x) :
    coveReserve C x l = if coveDate C x l + 1 < coveDate C x (l+1)
      then 2*coveReserve C x (l+1) else coveReserve C x (l+1) := by
  have f := cove_gap l u v g
  have d := cove_reserve_id C x (l+1)
  rw [pow_succ, mul_right_comm, ← cove_reserve_id C x l] at d
  split
  · rw [show coveDate C x (l+1) = coveDate C x l + 2 by omega, pow_add] at d
    apply mul_left_cancel₀ (show (2:ℝ)^coveDate C x l ≠ 0 by positivity)
    linarith only [d]
  rw [show coveDate C x (l+1) = coveDate C x l + 1 by omega, pow_succ] at d
  apply mul_left_cancel₀ (show (2:ℝ)^coveDate C x l ≠ 0 by positivity)
  linarith only [d]

lemma cove_reserve_anti (u : 0 < C) (v : C < 1/2) (g : High x) :
    Antitone (coveReserve C x) := by
  refine antitone_nat_of_succ_le fun l => ?_
  rw [cove_double l u v g]
  split <;> linarith only [cove_reserve_nn C x (l+1)]

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

noncomputable def coveVault (R : ℝ) (x l : ℕ) := 4*coveReserve R x l / R

lemma cove_vault_nn (x l : ℕ) (u : 0 < C) : 0 ≤ coveVault C x l :=
  div_nonneg (mul_nonneg (by norm_num) (cove_reserve_nn ..)) u.le

lemma cove_vault_le (x l : ℕ) (u : 0 < C) : coveVault C x l ≤ 4 :=
  (div_le_iff₀ u).mpr (mul_le_mul_of_nonneg_left (cove_reserve_le x l u) (by norm_num))

lemma cove_vault_anti (u : 0 < C) (v : C < 1/2) (g : High x) :
    Antitone (coveVault C x) :=
  fun _ _ e => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cove_reserve_anti u v g e) (by norm_num)) u.le

lemma cove_spend (u : 0 < C) (v : C < 1/2) (g : High x)
    (q : coveDate C x l + 1 < coveDate C x (l+1)) :
    pathWeight x (coveDate C x l) ≤ coveVault C x l - coveVault C x (l+1) := by
  have t := cove_double l u v g
  rw [ite_eq_left q] at t
  have e : C/2 * pathWeight x (coveDate C x l) ≤ coveReserve C x l :=
    mul_le_mul_of_nonneg_right (cove_enter l u v g).1.le (path_range ..).1.le
  rw [coveVault,coveVault,← sub_div,le_div_iff₀ u]
  linarith only [t,e]

lemma cove_extra (K m l : ℕ) (u : 0 < C) (v : C < 1/2) (g : High x) :
    ‖coveTake K C m x l - coveSelect K m x (coveDate C x l)‖ ≤
      coveVault C x l - coveVault C x (l+1) := by
  rw [coveTake,add_sub_cancel_left]
  split
  · rename_i h
    exact (cove_select_norm ..).trans ((path_anti _ (Nat.le_succ _)).trans (cove_spend u v g h))
  rw [norm_zero]
  exact sub_nonneg.mpr (cove_vault_anti u v g (Nat.le_succ _))

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

lemma cove_pow (n : ℕ) (u : 0 < a₁) : prism (a₁^n) = prism a₁ ^ n := by
  induction n with
  | zero => simp [prism]
  | succ n ih => rw [pow_succ,prism_mul (by positivity) u,ih,pow_succ]

lemma cove_phase (i : ℕ) (p : 0 < x) :
    prism (covePosition (kk x) x i) =
      prism x / prism 3 ^ kk x / prism (pathWeight x i) := by
  have t := cove_scale (kk x) x i
  have f := (path_range x i).1
  have e : 0 < covePosition (kk x) x i := by
    refine lt_of_not_ge fun h => ?_
    have q := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2^i by positivity) h) f.le
    rw [t] at q
    exact (by positivity : 0 < (x:ℝ) / 3^kk x).not_ge q
  symm
  rw [div_eq_iff_eq_mul,div_eq_iff_eq_mul]
  symm
  have z : prism ((2:ℝ)^i) = 1 := by rw [cove_pow i (by norm_num),prism_two,one_pow]
  rw [← one_mul (prism (covePosition (kk x) x i)),← z,← prism_mul (by positivity) e,
    ← prism_mul (by positivity) f,t,← cove_pow _ (by norm_num),
    ← prism_mul (by positivity) (by positivity),div_mul_cancel₀ _ (by positivity)]

lemma cove_note_limit (m : ℕ) (p : ¬Bounded x) :
    Tendsto (coveNote m x) atTop (𝓝 ((kept x:ℂ) * (prismOrigin x:ℂ)^m)) := by
  have s := (prism_cont (kept_pos p)).tendsto.comp (path_limit x)
  have f : Tendsto (fun i => prism (covePosition (kk x) x i)) atTop (𝓝 (prismOrigin x)) := by
    simp_rw [cove_phase _ (escaping_pos p),prismOrigin,div_div]
    exact tendsto_const_nhds.div' (tendsto_const_nhds.mul s)
  exact ((Complex.continuous_ofReal.tendsto _).comp (path_limit x)).mul
    (((prism_coe_cont.tendsto _).comp f).pow m)

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

lemma cove_run (x k : ℕ) (g : ∀ i < k, Odd (T^[i] x)) :
    2^k * (T^[k] x + 1) = 3^k * (x+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 2 * (T (T^[k] x)+1) = 3*(T^[k] x+1) := by
      have := T_odd (g k (by omega))
      omega
    rw [pow_succ,Function.iterate_succ_apply',mul_assoc,h,mul_left_comm,
      ih (fun i a => g i (by omega)),pow_succ' 3,mul_assoc]

lemma cove_even (x : ℕ) : ∃ i : ℕ, Even (T^[i] x) := by
  by_contra! h
  have v := cove_run x (x+1) (fun i _ => h i)
  have g : Nat.Coprime (2^(x+1)) (3^(x+1)) := Nat.Coprime.pow _ _ (by decide)
  have f : 2^(x+1) ∣ x+1 := g.dvd_of_dvd_mul_left (by rw [← v];exact dvd_mul_right ..)
  exact (Nat.not_le.mpr (Nat.lt_two_pow_self)).elim (Nat.le_of_dvd (by omega) f)

lemma cove_count_grows (x i j : ℕ) (e : i ≤ j) :
    shortcutOddCount j x + i ≤ shortcutOddCount i x + j := by
  induction j, e using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [shortcutOddCount_succ_last]
    omega

lemma cove_even_many (x h : ℕ) :
    ∀ᶠ i in atTop, shortcutOddCount i x + h ≤ i := by
  induction h with
  | zero =>
    exact Eventually.of_forall fun i => by
      simpa only [shortcutOddCount,zero_add] using cove_count_grows x 0 i (Nat.zero_le _)
  | succ h ih =>
    obtain ⟨K,f⟩ := eventually_atTop.mp ih
    obtain ⟨i,u⟩ := cove_even (T^[K] x)
    have g : T^[i+K] x % 2 = 0 := by
      rw [Function.iterate_add_apply]
      exact Nat.even_iff.mp u
    have r : shortcutOddCount (i+K+1) x = shortcutOddCount (i+K) x := by
      have e : shortcutOddCount (i+K+1) x = shortcutOddCount (i+K) x + T^[i+K] x % 2 :=
        shortcutOddCount_succ_last ..
      omega
    filter_upwards [eventually_ge_atTop (i+K+1)] with j d
    have := cove_count_grows x _ j d
    have := f (i+K) (by omega)
    omega

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

lemma cove_lag (u : 0 < C) (v : C < 1/2) (g : High x) (q : ¬Bounded x) :
    ∃ b : ℕ, ∀ l, coveDate C x l ≤ l+b := by
  have z := kept_pos q
  obtain ⟨b,h⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop ((x/(3:ℝ)^kk x)/(C/2*kept x)))).exists
  have w : x / (3:ℝ)^kk x ≤ 2^b * (C/2*kept x) := (div_le_iff₀ (by positivity)).mp h
  refine ⟨b,fun l => ?_⟩
  have t : C/2*kept x ≤ coveReserve C x l :=
    mul_le_mul (cove_enter l u v g).1.le (retained_product ..) z.le
      (mul_nonneg (by positivity) (cove_nn ..))
  have s := mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ 2^coveDate C x l by positivity)
  rw [cove_reserve_id] at s
  have r := s.trans (mul_le_mul_of_nonneg_left w (by positivity))
  rw [← mul_assoc ((2:ℝ)^l),← pow_add] at r
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    (le_of_mul_le_mul_right r (by positivity))

lemma cove_single (u : 0 < C) (v : C < 1/2) (g : High x) (q : ¬Bounded x) :
    ∀ᶠ l in atTop, coveDate C x (l+1) = coveDate C x l + 1 := by
  have t : Tendsto (coveVault C x) atTop (𝓝 (⨅ i, coveVault C x i)) :=
    tendsto_atTop_ciInf (cove_vault_anti u v g) ⟨0,by
      rintro _ ⟨l,rfl⟩
      exact cove_vault_nn x l u⟩
  have f := t.sub (t.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at f
  filter_upwards [f.eventually (gt_mem_nhds (kept_pos q))] with l h
  have d := (cove_gap l u v g).1
  by_contra r
  exact h.not_ge ((retained_product ..).trans (cove_spend u v g
    (show coveDate C x l + 1 < coveDate C x (l+1) by omega)))

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

variable {H₁ : ℕ → ℕ}

lemma cove_late_match (m : ℕ) (u : 0 < C) (v : C < 1/2) (g : High x)
    (q : ¬Bounded x) (h : ∀ᶠ l in atTop, l ≤ H₁ l + b) :
    ∀ᶠ l in atTop, coveTake (H₁ l) C m x l = coveNote m x (coveDate C x l) := by
  obtain ⟨a,y⟩ := cove_lag u v g q
  filter_upwards [h,cove_single u v g q,
    (cove_late u v g).eventually (cove_even_many x (a+b+kk x))] with l r s t
  have f := y l
  have e : kk x + shortcutOddCount (coveDate C x l) x ≤ H₁ l := by omega
  rw [coveTake,s,ite_eq_right (lt_irrefl _),add_zero,coveSelect,ite_eq_left e]

lemma cove_source (m x : ℕ) (u : 0 < C) (v : C < 1/2)
    (h : ∀ᶠ l in atTop, l ≤ H₁ l + b) :
    Tendsto (fun l => (newTrit 0 x:ℂ) * coveTake (H₁ l) C m x l) atTop
      (𝓝 (prismAtom m x)) := by
  by_cases g : High x
  · by_cases q : Bounded x
    · have f := (path_limit x).comp (cove_late u v g)
      rw [bounded_discount q (high_pos g)] at f
      have t := (f.const_mul 2).const_mul ‖newTrit 0 x‖
      rw [mul_zero,mul_zero] at t
      rw [prismAtom,foil_zero q,Complex.ofReal_zero,zero_mul]
      refine squeeze_zero_norm (fun l => ?_) t
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (cove_take_bound ..) (norm_nonneg _)
    have f := ((cove_note_limit m q).comp (cove_late u v g)).const_mul (newTrit 0 x:ℂ)
    rw [prismAtom,keptTrit,Complex.ofReal_mul,mul_comm (kept x:ℂ),mul_assoc]
    exact f.congr' ((cove_late_match m u v g q h).mono fun _ e =>
      congrArg (fun z : ℂ => (newTrit 0 x:ℂ)*z) e.symm)
  simp [prismAtom,keptTrit,newTrit_off g]

lemma cove_dominate (K m x l : ℕ) (R : ℝ) :
    ‖(newTrit 0 x:ℂ) * coveTake K R m x l‖ ≤ 2 * ‖newTrit 0 x‖ := by
  rw [norm_mul,Complex.norm_real,mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((cove_take_bound ..).trans
    (mul_le_of_le_one_right (by norm_num) (path_range ..).2)) (norm_nonneg _)

/-- The cutoff may be any fixed number of tables short of the
dyadic index. There is no upper restriction on the cutoff. -/
theorem cove_limit (m : ℕ) (u : 0 < C) (v : C < 1/2)
    (h : ∀ᶠ l in atTop, l ≤ H₁ l + b) :
    Tendsto (fun l => coveWindow (H₁ l) C l (coveTone m)) atTop (𝓝 (prismCoeff m)) := by
  simp_rw [fun l => cove_eval (H₁ l) m l u v]
  exact tendsto_tsum_of_dominated_convergence (newTrit_first.norm.mul_left 2)
    (fun x => cove_source m x u v h) (Eventually.of_forall fun _ _ => cove_dominate ..)

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

noncomputable def coveAbs (R : ℝ) (l j : ℕ) :=
  ∑ y ∈ range (3^j), if coveBand R l (y/3^j) then
    ‖hRow (j+1) y - hRow j y‖ else 0

noncomputable def coveSign (K : ℕ) (R : ℝ) (l j y : ℕ) : ℝ :=
  if j ≤ K ∧ coveBand R l (y/3^j) then
    (if hRow j y ≤ hRow (j+1) y then 1 else -1) else 0

lemma cove_abs_nn (R : ℝ) (l j : ℕ) : 0 ≤ coveAbs R l j :=
  sum_nonneg fun _ _ => by split <;> simp

lemma cove_signed (K : ℕ) (R : ℝ) (l : ℕ) :
    coveTotal K (coveSign K R l) = ∑ j ∈ range (K+1), coveAbs R l j := by
  refine sum_congr rfl fun j e => ?_
  rw [cove_diff,coveAbs]
  refine sum_congr rfl fun y _ => ?_
  simp only [coveSign,Nat.le_of_lt_succ (mem_range.mp e),true_and]
  split
  · rw [Real.norm_eq_abs]
    split
    · rename_i h
      rw [abs_of_nonneg (sub_nonneg.mpr h),one_mul]
    rename_i h
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h)),neg_one_mul]
  rw [zero_mul]

lemma cove_abs_walk (K : ℕ) (v : coveStop C l n) :
    (∑ j ∈ range (K+1), coveAbs C l j) =
      ∑ x ∈ range (3^K), (∑ i ∈ range n, coveNext^[i] (coveSign K C l) (kk x) x) *
        newTrit 0 x := by
  have u : coveSupported K (coveSign K C l) :=
    fun _ e _ => ite_eq_right (fun v => e.not_ge v.1)
  have f : coveTotal K (coveNext^[n] (coveSign K C l)) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [cove_diff]
    refine sum_eq_zero fun x e => ?_
    rw [cove_iterate,coveSign,ite_eq_right (fun p =>
      v j x (mem_range.mp e) n le_rfl p.2),zero_mul,zero_mul]
  rw [← cove_signed,cove_iterations u n,f,add_zero]
  unfold coveStart
  rw [sum_comm]
  exact sum_congr rfl fun x _ => (sum_mul ..).symm

lemma cove_abs_layer (m l j : ℕ) (R : ℝ) :
    ‖coveLayer R l (coveTone m) j‖ ≤ coveAbs R l j := by
  refine (norm_sum_le ..).trans (sum_le_sum fun y _ => ?_)
  split
  · rw [norm_mul,Complex.norm_real,coveTone,norm_pow,Circle.norm_coe,one_pow,mul_one]
  rw [norm_zero]

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

noncomputable def coveCost (l x : ℕ) := 2 * pathWeight x l * ‖newTrit 0 x‖

lemma cove_cost_nn (l x : ℕ) : 0 ≤ coveCost l x :=
  mul_nonneg (mul_nonneg (by norm_num) (path_range ..).1.le) (norm_nonneg _)

lemma cove_cost_le (l x : ℕ) : coveCost l x ≤ 2 * ‖newTrit 0 x‖ :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (path_range ..).2)
    (norm_nonneg _)

lemma cove_cost_sum (l : ℕ) : Summable (coveCost l) :=
  Summable.of_nonneg_of_le (cove_cost_nn l) (cove_cost_le l) (newTrit_first.norm.mul_left 2)

lemma cove_abs_one (K n l : ℕ) (u : 0 < C) (v : C < 1/2) (g : High x) :
    ‖∑ i ∈ range n, coveNext^[i] (coveSign K C l) (kk x) x‖ ≤ 2*pathWeight x l := by
  let S := (range n).filter (fun i => coveBand C l (covePosition (kk x) x i))
  refine (norm_sum_le ..).trans (le_trans (b:=∑ i ∈ range n,
    if coveBand C l (covePosition (kk x) x i) then pathWeight x l else 0)
      (sum_le_sum fun i _ => ?_) ?_)
  · rw [cove_iterate,coveSign,norm_mul,Real.norm_of_nonneg (path_range ..).1.le]
    by_cases q : coveBand C l (covePosition (kk x) x i)
    · rw [ite_eq_left q]
      have r : l ≤ i := (cove_min_date l u v g).trans ((cove_visit_iff u).mp q).1
      refine (mul_le_of_le_one_left (path_range ..).1.le ?_).trans (path_anti _ r)
      split_ifs <;> simp
    rw [ite_eq_right q,ite_eq_right (fun e => q e.2),norm_zero,zero_mul]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have r : (S.card:ℝ) ≤ 2 := by exact_mod_cast cove_card C l (kk x) x n
  exact mul_le_mul_of_nonneg_right r (path_range ..).1.le

lemma cove_abs_bound (l K : ℕ) (u : 0 < C) (v : C < 1/2) :
    (∑ j ∈ range (K+1), coveAbs C l j) ≤ ∑' x, coveCost l x := by
  obtain ⟨n,h⟩ := cove_cutoff l u
  rw [cove_abs_walk _ (show coveStop C l n from h)]
  refine le_trans (sum_le_sum ?_) ((cove_cost_sum l).sum_le_tsum (range (3^K))
    (fun x _ => cove_cost_nn l x))
  intro x _
  by_cases g : High x
  · refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,norm_mul]
    exact mul_le_mul_of_nonneg_right (cove_abs_one K n l u v g) (norm_nonneg _)
  rw [newTrit_off g,mul_zero]
  exact cove_cost_nn l x

theorem cove_abs_sum (l : ℕ) (u : 0 < C) (v : C < 1/2) :
    Summable (coveAbs C l) := by
  refine summable_of_sum_range_le (c:=∑' x, coveCost l x) (cove_abs_nn C l) fun K => ?_
  cases K with
  | zero => simpa only [range_zero,sum_empty] using (tsum_nonneg (cove_cost_nn l))
  | succ k => exact cove_abs_bound l k u v

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

noncomputable def coveVariation (R : ℝ) (l : ℕ) := ∑' j, coveAbs R l j

noncomputable def coveFull (R : ℝ) (m l : ℕ) := ∑' j, coveLayer R l (coveTone m) j

lemma cove_full_sum (m l : ℕ) (u : 0 < C) (v : C < 1/2) :
    Summable (coveLayer C l (coveTone m)) :=
  Summable.of_norm_bounded (cove_abs_sum l u v) (fun _ => cove_abs_layer ..)

lemma cove_to_full (m l : ℕ) (u : 0 < C) (v : C < 1/2) :
    Tendsto (fun K => coveWindow K C l (coveTone m)) atTop (𝓝 (coveFull C m l)) :=
  (cove_full_sum m l u v).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- The same coefficient without any trit cutoff. -/
theorem cove_infinite (m : ℕ) (u : 0 < C) (v : C < 1/2) :
    Tendsto (coveFull C m) atTop (𝓝 (prismCoeff m)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have t (l : ℕ) : ∃ K : ℕ, l ≤ K ∧
      dist (coveWindow K C l (coveTone m)) (coveFull C m l) < ε/2 :=
    ((eventually_ge_atTop l).and
      ((Metric.tendsto_nhds.mp (cove_to_full m l u v)) _ (half_pos e))).exists
  choose L d f using t
  have g : ∀ᶠ l in atTop, l ≤ L l + 0 := Eventually.of_forall d
  filter_upwards [Metric.tendsto_nhds.mp (cove_limit m u v g) _ (half_pos e)] with l h
  exact (dist_triangle_left ..).trans_lt ((add_lt_add (f l) h).trans_eq (add_halves ε))

lemma cove_full_le (m l : ℕ) (u : 0 < C) (v : C < 1/2) :
    ‖coveFull C m l‖ ≤ coveVariation C l :=
  (norm_tsum_le_tsum_norm (cove_full_sum m l u v).norm).trans
    (Summable.tsum_le_tsum (fun _ => cove_abs_layer ..) (cove_full_sum m l u v).norm
      (cove_abs_sum l u v))

theorem cove_variation_bound (l : ℕ) (u : 0 < C) (v : C < 1/2) :
    coveVariation C l ≤ ∑' x, coveCost l x :=
  le_of_tendsto' (((cove_abs_sum l u v).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
    (fun K => cove_abs_bound l K u v)

lemma cove_calm (p : NoDivergentOrbit) :
    Tendsto (fun l => ∑' x, coveCost l x) atTop (𝓝 0) := by
  rw [← show (∑' _x : ℕ, (0:ℝ)) = 0 by simp]
  refine tendsto_tsum_of_dominated_convergence (newTrit_first.norm.mul_left 2)
    (fun x => ?_) (Eventually.of_forall fun l x => ?_)
  · rcases Nat.eq_zero_or_pos x with rfl|e
    · have h : ¬High 0 := fun t => (high_pos t).false
      simp [coveCost,newTrit_off h]
    have f := ((path_limit x).const_mul 2).mul_const ‖newTrit 0 x‖
    rw [bounded_discount (p x e) e,mul_zero,zero_mul] at f
    exact f
  rw [Real.norm_of_nonneg (cove_cost_nn ..)]
  exact cove_cost_le ..

theorem cove_test (u : 0 < C) (v : C < 1/2) :
    NoDivergentOrbit ↔ Tendsto (coveVariation C) atTop (𝓝 0) := by
  refine ⟨fun p => squeeze_zero (fun l => tsum_nonneg (cove_abs_nn C l))
    (fun l => cove_variation_bound l u v) (cove_calm p),?_⟩
  intro h x _
  by_contra q
  have r := tendsto_nhds_unique (cove_infinite 0 u v)
    (squeeze_zero_norm (fun l => cove_full_le 0 l u v) h)
  rw [prism_zero,Complex.ofReal_eq_zero] at r
  exact (net_pos q).ne' r

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

open scoped ComplexConjugate

/-- The normalization on ternary units and negative Fourier sign
in Anton Shakov n-69b0256e63. Use j >= 2, both parities. -/
noncomputable def coveUnitLayer (R : ℝ) (m l j : ℕ) :=
  ∑ y ∈ range (3^j), if 2 ≤ j ∧ ¬3 ∣ y ∧ coveBand R l (y/3^j) then
    (((2*h (j+1) y/3 - 2*h j y/3) / y : ℝ) : ℂ) * conj (coveTone m (y/3^j)) else 0

lemma cove_two_levels (u : 0 < C) (v : C < 1/9) (f : coveBand C l (y/3^j)) :
    2 ≤ j := by
  by_contra! h
  have t : (0:ℝ) < y := by
    have := f.1
    by_contra! g
    have q : y = 0 := by exact_mod_cast (show (y:ℝ) = 0 from le_antisymm g (Nat.cast_nonneg _))
    rw [q,Nat.cast_zero,zero_div,mul_zero] at this
    linarith
  have b : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y from Nat.succ_le_of_lt (by exact_mod_cast t))
  have a : (1:ℝ) / 3^1 ≤ y/3^j :=
    div_le_div₀ (by norm_num) b (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have r := (le_mul_of_one_le_left (show 0 ≤ (y:ℝ)/3^j by positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=l))).trans f.2
  norm_num at a
  linarith

lemma cove_unit_layer (m l j : ℕ) (u : 0 < C) (v : C < 1/9) :
    coveUnitLayer C m l j = (2/3:ℂ)*conj (coveLayer C l (coveTone m) j) := by
  rw [coveUnitLayer,coveLayer,map_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases f : coveBand C l (y/3^j)
  · have t := cove_two_levels u v f
    rw [ite_eq_left f,map_mul,Complex.conj_ofReal,hRow,hRow]
    by_cases q : 3 ∣ y
    · have h₀ : h j y = 0 := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        exact h_three k y q
      simp [q,h_three j y q,h₀]
    rw [ite_eq_left (And.intro t (And.intro q f))]
    push_cast
    ring
  simp [f]

end CollatzConjecture.Ceiling.TritAnnularMoments

namespace CollatzConjecture.Ceiling.TritAnnularMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (kept_pos)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

open scoped ComplexConjugate

lemma cove_unit_bound (v : C < 1/9) : C < 1/2 := by linarith

lemma cove_unit_sum (m l : ℕ) (u : 0 < C) (v : C < 1/9) :
    HasSum (coveUnitLayer C m l) ((2/3:ℂ)*conj (coveFull C m l)) := by
  have e : coveUnitLayer C m l = fun j => (2/3:ℂ)*conj (coveLayer C l (coveTone m) j) :=
    funext fun j => cove_unit_layer m l j u v
  rw [e]
  exact ((cove_full_sum m l u (cove_unit_bound v)).hasSum.star).mul_left _

theorem cove_unit_limit (m : ℕ) (u : 0 < C) (v : C < 1/9) :
    Tendsto (fun l => ∑' j, coveUnitLayer C m l j) atTop
      (𝓝 ((2/3:ℂ)*conj (prismCoeff m))) := by
  simp_rw [fun l => (cove_unit_sum m l u v).tsum_eq]
  exact (cove_infinite m u (cove_unit_bound v)).star.const_mul _

theorem cove_unit_cut (m : ℕ) (u : 0 < C) (v : C < 1/9)
    {H₁ : ℕ → ℕ} (h : ∀ᶠ l in atTop, l ≤ H₁ l + b) :
    Tendsto (fun l => ∑ j ∈ range (H₁ l+1), coveUnitLayer C m l j) atTop
      (𝓝 ((2/3:ℂ)*conj (prismCoeff m))) := by
  have t := (cove_limit m u (cove_unit_bound v) h).star.const_mul (2/3:ℂ)
  refine t.congr fun l => ?_
  change (2/3:ℂ)*conj (coveWindow (H₁ l) C l (coveTone m)) = _
  rw [coveWindow,map_sum,mul_sum]
  exact sum_congr rfl fun j _ => (cove_unit_layer m l j u v).symm

/-- At each positive frequency the finite and infinite-depth unit
octaves converge to the same scaled conjugate of the odd-table
limit. All three are also valid at frequency zero. -/
theorem cove_unit_pair (m : ℕ) (u : 0 < C) (v : C < 1/9) :
    Tendsto (fun l => ∑ j ∈ range (l+1), coveUnitLayer C m l j) atTop
      (𝓝 ((2/3:ℂ)*conj (prismCoeff m))) ∧
    Tendsto (fun l => ∑' j, coveUnitLayer C m l j) atTop
      (𝓝 ((2/3:ℂ)*conj (prismCoeff m))) :=
  ⟨cove_unit_cut (b:=0) m u v (Eventually.of_forall fun _ => le_rfl),
    cove_unit_limit m u v⟩

end CollatzConjecture.Ceiling.TritAnnularMoments
