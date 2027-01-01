import Collatz.Community.Ledger.AffineOctaveSums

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
# A reciprocal-sum dichotomy for a single orientation

Combines AffineOctaveSums with Hsum_affine_approx from the community
formalization of Matthew Hart's n-e3606f461d Part I, the project's
fixed-modulus equidistribution and AffineCriterionBasin.

* marj_balance. At every integer cutoff the reciprocal sums of the
  two opposite orientations differ by a bounded amount. The bound can
  depend on the pair and the label, and even works for equal norms.
* marj_transfer. For distinct normalized forms the cumulative dyadic
  adjacent change rate is at most B plus W times the true-to-false
  reciprocal mass, up to exactly the same endpoint.
* marj_finite_iff, marj_tail. For finitely defective labels with both
  colours of positive upper density, finite mass is equivalent to equal
  normalizations. In the other case every tail diverges to infinity.
* marj_odd_pair and marj_exception. For n versus 9n-1 every odd-modulus
  progression keeps distinct norms. On n=64t+25 the two norms coincide.

Crossing a cut by a comparison is different from merging its ends.
-/

namespace CollatzConjecture.Ceiling.OrientedHarmonicMass
open Finset Filter Topology AffineOctaveSums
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

noncomputable def marjPull (g : ℕ → Bool) (P : AffineForm) (n : ℕ) :=
  ind (g (P.evalNat n))

noncomputable def marjError (g : ℕ → Bool) (P : AffineForm) (k : ℕ) :=
  Hsum (marjPull g P) (2^k) (2^(k+1)) -
    Hsum (fun x => ind (g x)) ((P.norm.a:ℝ)*2^k) ((P.norm.a:ℝ)*2^(k+1))

lemma marj_order (k : ℕ) : (2:ℝ)^k ≤ 2^(k+1) := by
  rw [pow_succ]
  linarith [show 0 ≤ (2:ℝ)^k by positivity]

/-- The project equidistribution estimate with A=2 makes the
change of sampling summable over dyadic octaves. -/
theorem marj_error {g : ℕ → Bool} (hd : HasFinDefects g) (P : AffineForm) :
    Summable (marjError g P) := by
  obtain ⟨N,hN⟩ := AffineForm.same_norm_eventually_eq hd P.norm_norm.symm
  obtain ⟨C,_,R,_,u⟩ := Hsum_affine_approx
    (oddModEquidist_of_transfer transfer_decay hd) P.norm P.norm_odd 2
  have t := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have f : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_norm_bounded_eventually (f.mul_left (C/(Real.log 2)^2)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [t.eventually (eventually_ge_atTop (N:ℝ)),
    t.eventually (eventually_ge_atTop R)] with k h kR
  have e : Hsum (marjPull g P) (2^k) (2^(k+1)) =
      Hsum (fun n => ind (g (P.norm.evalNat n))) (2^k) (2^(k+1)) := by
    refine sum_congr rfl fun n hn => ?_
    have hn' := (Nat.floor_lt (by positivity : 0 ≤ (2:ℝ)^k)).mp (mem_Ioc.mp hn).1
    have d : N ≤ n := by exact_mod_cast (h.trans hn'.le)
    unfold marjPull
    rw [hN n d]
  unfold marjError
  rw [Real.norm_eq_abs,e]
  refine (u _ _ kR (marj_order k) (pow_succ' (2:ℝ) k).le).trans_eq ?_
  rw [Real.log_pow,mul_pow]
  ring

end CollatzConjecture.Ceiling.OrientedHarmonicMass

namespace CollatzConjecture.Ceiling.OrientedHarmonicMass
open Finset Filter Topology AffineOctaveSums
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- A fixed dilation has bounded harmonic cost, uniformly in the
cutoff and in the label. -/
lemma marj_dilate (g : ℕ → Bool) {X c : ℝ} (h : 0 < X) (hc : 1 ≤ c) :
    0 ≤ Hprefix (fun n => ind (g n)) (c*X) - Hprefix (fun n => ind (g n)) X ∧
    Hprefix (fun n => ind (g n)) (c*X) - Hprefix (fun n => ind (g n)) X ≤ c := by
  rw [← Hsum_eq_Hprefix_sub _ (le_mul_of_one_le_left h.le hc)]
  refine ⟨Hsum_nonneg (fun _ => ind_nonneg _) _ _,?_⟩
  have t := sum_le_card_nsmul (Ioc ⌊X⌋₊ ⌊c*X⌋₊) (fun n => ind (g n)/(n:ℝ)) (1/X)
    (fun n v => div_le_div₀ zero_le_one (ind_le_one _) h
      ((Nat.floor_lt h.le).mp (mem_Ioc.mp v).1).le)
  rw [nsmul_eq_mul,Nat.card_Ioc] at t
  refine t.trans ?_
  have b : ((⌊c*X⌋₊ - ⌊X⌋₊ : ℕ):ℝ) ≤ c*X := by
    refine le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.floor_le ?_)
    exact mul_nonneg (by linarith) h.le
  rw [← mul_div_assoc,mul_one,div_le_iff₀ h]
  exact b

noncomputable def marjDelta (g : ℕ → Bool) (P : AffineForm) (k : ℕ) :=
  Hprefix (marjPull g P) (2^k) -
    Hprefix (fun n => ind (g n)) ((P.norm.a:ℝ)*2^k)

lemma marj_diff (g : ℕ → Bool) (P : AffineForm) (k : ℕ) :
    marjError g P k = marjDelta g P (k+1) - marjDelta g P k := by
  unfold marjError marjDelta
  rw [Hsum_eq_Hprefix_sub _ (marj_order k),
    Hsum_eq_Hprefix_sub _ (mul_le_mul_of_nonneg_left (marj_order k) (Nat.cast_nonneg P.norm.a))]
  ring

end CollatzConjecture.Ceiling.OrientedHarmonicMass

namespace CollatzConjecture.Ceiling.OrientedHarmonicMass
open Finset Filter Topology AffineOctaveSums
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma marj_dyadic {g : ℕ → Bool} (hd : HasFinDefects g) (P : AffineForm) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, |Hprefix (marjPull g P) (2^k) -
      Hprefix (fun n => ind (g n)) (2^k)| ≤ B := by
  let L := ∑' i, |marjError g P i|
  have t : 0 ≤ L := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨L + |marjDelta g P 0| + P.norm.a,by positivity,?_⟩
  intro k
  have v : |marjDelta g P k - marjDelta g P 0| ≤ L := by
    have e : ∑ i ∈ range k, marjError g P i = marjDelta g P k - marjDelta g P 0 := by
      simp_rw [marj_diff]
      exact sum_range_sub _ _
    rw [← e]
    exact (abs_sum_le_sum_abs _ _).trans ((marj_error hd P).abs.sum_le_tsum (range k)
      (fun _ _ => abs_nonneg _))
  have a : (1:ℝ) ≤ P.norm.a := by exact_mod_cast P.norm.ha
  obtain ⟨l,h⟩ := marj_dilate g (show 0 < (2:ℝ)^k by positivity) a
  have o := abs_le.mp (le_refl |marjDelta g P 0|)
  unfold marjDelta at *
  rw [abs_le] at v ⊢
  constructor <;> linarith only [v,l,h,o,show 0 ≤ (P.norm.a:ℝ) by positivity]

end CollatzConjecture.Ceiling.OrientedHarmonicMass

namespace CollatzConjecture.Ceiling.OrientedHarmonicMass
open Finset Filter Topology AffineOctaveSums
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma marj_gap (g : ℕ → Bool) {X Y : ℝ} (p : 0 < X) (h : X ≤ Y) (u : Y ≤ 2*X) :
    0 ≤ Hprefix (fun n => ind (g n)) Y - Hprefix (fun n => ind (g n)) X ∧
    Hprefix (fun n => ind (g n)) Y - Hprefix (fun n => ind (g n)) X ≤ 2 := by
  rw [← Hsum_eq_Hprefix_sub _ h]
  have v := (marj_dilate g p (show (1:ℝ) ≤ 2 by norm_num)).2
  rw [← Hsum_eq_Hprefix_sub _ (h.trans u)] at v
  exact ⟨Hsum_nonneg (fun _ => ind_nonneg _) _ _,
    (Hsum_mono_interval (fun _ => ind_nonneg _) le_rfl u).trans v⟩

/-- Bounded prefix discrepancy for each affine sampling. -/
theorem marj_cutoff {g : ℕ → Bool} (hd : HasFinDefects g) (P : AffineForm) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, |Hprefix (marjPull g P) N -
      Hprefix (fun n => ind (g n)) N| ≤ B := by
  obtain ⟨B,h,b⟩ := marj_dyadic hd P
  refine ⟨B+2,by positivity,?_⟩
  intro N
  by_cases z : N = 0
  · subst N
    simp [Hprefix]
    linarith
  let k := Nat.log 2 N
  have p : 0 < (2:ℝ)^k := by positivity
  have u : (2:ℝ)^k ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 z
  have v : (N:ℝ) ≤ 2 * 2^k := by
    rw [← pow_succ']
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have d := marj_gap (fun n => g (P.evalNat n)) p u v
  have e := marj_gap g p u v
  have f := abs_le.mp (b k)
  unfold marjPull at *
  rw [abs_le]
  constructor <;> linarith only [d,e,f]

end CollatzConjecture.Ceiling.OrientedHarmonicMass

namespace CollatzConjecture.Ceiling.OrientedHarmonicMass
open Finset Filter Topology AffineOctaveSums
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- Reciprocal mass at parameter n for a true-to-false call.
The n=0 term is zero. -/
noncomputable def marjPay (g : ℕ → Bool) (P Q : AffineForm) (n : ℕ) : ℝ :=
  if g (P.evalNat n) = true ∧ g (Q.evalNat n) = false then 1/(n:ℝ) else 0

lemma marj_nonneg (g : ℕ → Bool) (P Q : AffineForm) (n : ℕ) :
    0 ≤ marjPay g P Q n := by unfold marjPay;split <;> positivity

lemma marj_zero (g : ℕ → Bool) (P Q : AffineForm) : marjPay g P Q 0 = 0 := by
  simp [marjPay]

noncomputable def marjMass (g : ℕ → Bool) (P Q : AffineForm) (N : ℕ) :=
  ∑ n ∈ range N, marjPay g P Q n

lemma marj_sign (g : ℕ → Bool) (P Q : AffineForm) (N : ℕ) :
    marjMass g P Q (N+1) - marjMass g Q P (N+1) =
      Hprefix (marjPull g P) N - Hprefix (marjPull g Q) N := by
  have e : Ioc 0 N = Ico 1 (N+1) := by ext i;simp only [mem_Ioc,mem_Ico];omega
  unfold Hprefix marjMass
  rw [Nat.floor_natCast,e,← sum_sub_distrib,← sum_sub_distrib,
    sum_Ico_eq_sub _ (show 1 ≤ N+1 by omega)]
  simp only [sum_range_one,Nat.cast_zero,div_zero,sub_zero]
  refine sum_congr rfl fun n hn => ?_
  unfold marjPull marjPay
  cases g (P.evalNat n) <;> cases g (Q.evalNat n) <;> simp [ind]

/-- The imbalance of the two reciprocal masses is bounded at every
cutoff, without a distinct-normalization hypothesis. -/
theorem marj_balance {g : ℕ → Bool} (hd : HasFinDefects g) (P Q : AffineForm) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N, |marjMass g P Q N - marjMass g Q P N| ≤ B := by
  obtain ⟨B,h,b⟩ := marj_cutoff hd P
  obtain ⟨C,j,c⟩ := marj_cutoff hd Q
  refine ⟨B+C,by positivity,?_⟩
  rintro (_|N)
  · simpa [marjMass] using add_nonneg h j
  rw [marj_sign,abs_le]
  constructor <;> linarith only [abs_le.mp (b N),abs_le.mp (c N)]

end CollatzConjecture.Ceiling.OrientedHarmonicMass

namespace CollatzConjecture.Ceiling.OrientedHarmonicMass
open Finset Filter Topology AffineOctaveSums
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

noncomputable def marjBoth (g : ℕ → Bool) (P Q : AffineForm) (k : ℕ) :=
  marjMass g P Q (2^k) + marjMass g Q P (2^k)

lemma marj_cost (g : ℕ → Bool) (P Q : AffineForm) (k : ℕ) :
    maceDisc g P Q k ≤ 2*(marjBoth g P Q (k+1) - marjBoth g P Q k) := by
  let f := fun n => marjPay g P Q n + marjPay g Q P n
  have t : marjBoth g P Q (k+1) - marjBoth g P Q k =
      ∑ n ∈ Ico (2^k) (2 * 2^k), f n := by
    have e : 2^k ≤ 2*2^k := by omega
    unfold marjBoth marjMass f
    rw [sum_Ico_eq_sub _ e,sum_add_distrib,sum_add_distrib,pow_succ']
  rw [t,mul_sum]
  unfold maceDisc discrepCount
  rw [← sum_boole,Finset.sum_div]
  refine sum_le_sum fun n hn => ?_
  have h : (0:ℕ) < n := lt_of_lt_of_le (by positivity) (mem_Ico.mp hn).1
  have v : (n:ℝ) ≤ 2*2^k := by exact_mod_cast (mem_Ico.mp hn).2.le
  have r : 1/(2:ℝ)^k ≤ 2*(1/(n:ℝ)) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact v
  simp only [one_div] at r
  unfold f marjPay
  cases g (P.evalNat n) <;> cases g (Q.evalNat n) <;> simp [r]

lemma marj_both (g : ℕ → Bool) (P Q : AffineForm) (R : ℕ) :
    ∑ k ∈ range R, maceDisc g P Q k ≤ 2 * marjBoth g P Q R := by
  have t := sum_le_sum (s:=range R) (fun k _ => marj_cost g P Q k)
  rw [← mul_sum,sum_range_sub,show marjBoth g P Q 0 = 0 by
    simp [marjBoth,marjMass,marj_zero],sub_zero] at t
  exact t

end CollatzConjecture.Ceiling.OrientedHarmonicMass

namespace CollatzConjecture.Ceiling.OrientedHarmonicMass
open Finset Filter Topology AffineOctaveSums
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- Cumulative unsigned octave discrepancy controlled by reciprocal
weight in just one orientation, at exactly the same upper endpoint. -/
theorem marj_price {g : ℕ → Bool} (hd : HasFinDefects g) (P Q : AffineForm) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R, ∑ k ∈ range R, maceDisc g P Q k ≤
      B + 4*marjMass g P Q (2^R) := by
  obtain ⟨B,h,b⟩ := marj_balance hd P Q
  refine ⟨2*B,by positivity,?_⟩
  intro R
  have t := marj_both g P Q R
  unfold marjBoth at t
  linarith only [t,(abs_le.mp (b (2^R))).1]

/-- Cumulative transfer in one orientation, with no decay premise. -/
theorem marj_transfer {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {P Q : AffineForm}
    (hne : P.norm ≠ Q.norm) :
    ∃ B W : ℝ, 0 ≤ B ∧ 0 ≤ W ∧ ∀ R,
      ∑ k ∈ range R, adjRate g k ≤ B + W * marjMass g P Q (2^R) := by
  obtain ⟨B,W,b,w,p⟩ := mace_prefix hdef hne
  obtain ⟨C,c,q⟩ := marj_price hdef.toHasFinDefects P Q
  refine ⟨B+W*C,4*W,by positivity,by positivity,?_⟩
  intro R
  linarith only [p R,mul_le_mul_of_nonneg_left (q R) w]

/-- Positive upper density of each colour forces divergent reciprocal
mass of true-to-false calls. Swapping the pair gives false-to-true. -/
theorem marj_diverges {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    {P Q : AffineForm} (hne : P.norm ≠ Q.norm)
    (p : HasPosUpperDensity g true) (q : HasPosUpperDensity g false) :
    ¬Summable (marjPay g P Q) := by
  intro h
  obtain ⟨B,_,u⟩ := marj_price hdef.toHasFinDefects P Q
  apply mace_unsigned hdef hne p q
  refine summable_of_sum_range_le (c:=B + 4*∑' n, marjPay g P Q n)
    (fun i => (mace_disc_rate g P Q i).1) ?_
  intro R
  exact (u R).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left
      (h.sum_le_tsum (range (2^R)) (fun _ _ => marj_nonneg ..)) (by norm_num)) _)

end CollatzConjecture.Ceiling.OrientedHarmonicMass

namespace CollatzConjecture.Ceiling.OrientedHarmonicMass
open Finset Filter Topology AffineOctaveSums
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- Exactly the pairs with equal shortcut normalizations give finite
directed reciprocal weight, if both colours have positive upper density. -/
theorem marj_finite_iff {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    (p : HasPosUpperDensity g true) (q : HasPosUpperDensity g false) (P Q : AffineForm) :
    Summable (marjPay g P Q) ↔ P.norm = Q.norm := by
  refine ⟨fun h => by_contra fun e => marj_diverges hdef e p q h,?_⟩
  intro t
  obtain ⟨N,u⟩ := AffineForm.same_norm_eventually_eq hdef.toHasFinDefects t
  apply summable_of_ne_finset_zero (s:=range N)
  intro n v
  have b := u n (le_of_not_gt (fun z => v (mem_range.mpr z)))
  simp [marjPay,b]

/-- Every tail has arbitrarily large weight. -/
theorem marj_tail {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    {P Q : AffineForm} (hne : P.norm ≠ Q.norm)
    (p : HasPosUpperDensity g true) (q : HasPosUpperDensity g false) (J : ℕ) :
    Tendsto (fun N => ∑ n ∈ Ico J N, marjPay g P Q n) atTop atTop := by
  have t := (not_summable_iff_tendsto_nat_atTop_of_nonneg (marj_nonneg g P Q)).mp
    (marj_diverges hdef hne p q)
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop J,t.eventually
    (eventually_ge_atTop (b + marjMass g P Q J))] with N h v
  rw [sum_Ico_eq_sub _ h]
  exact le_sub_iff_add_le.mpr v

end CollatzConjecture.Ceiling.OrientedHarmonicMass

namespace CollatzConjecture.Ceiling.OrientedHarmonicMass
open Finset Filter Topology AffineOctaveSums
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

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

def marjLeft (d : ℕ) (r : ℤ) (h : 0 < d) : AffineForm := ⟨d,r,h⟩
def marjRight (d : ℕ) (r : ℤ) (h : 0 < d) : AffineForm := ⟨9*d,9*r-1,by omega⟩

lemma marj_odd (P : AffineForm) (t : P.a % 2 = 1) : P.norm = P := by
  rw [AffineForm.norm,dite_eq_right (show ¬ P.a % 2 = 0 by omega)]

lemma marj_odd_pair (d : ℕ) (r : ℤ) (h : 0 < d) (t : d % 2 = 1) :
    (marjLeft d r h).norm ≠ (marjRight d r h).norm := by
  rw [marj_odd _ t,marj_odd _ (show (marjRight d r h).a % 2 = 1 by
    change 9*d % 2 = 1
    omega)]
  intro v
  have b : d = 9*d := congrArg AffineForm.a v
  omega

lemma marj_even_step (P : AffineForm) (t : P.a % 2 = 0) : P.norm = (P.stepEven t).norm := by
  conv_lhs => rw [AffineForm.norm,dite_eq_left t]

/-- A concrete warning against concluding divergence for all subprogressions.
Both affine forms for 64n+25 and 9(64n+25)-1 normalize to 27n+11. -/
theorem marj_exception :
    (marjLeft 64 25 (by decide)).norm = (marjRight 64 25 (by decide)).norm := by
  have f : (marjLeft 64 25 (by decide)).norm = (⟨27,11,by decide⟩ : AffineForm) := by
    iterate 6 rw [marj_even_step _ (by decide)]
    rw [marj_odd _ (by decide)]
    rfl
  rw [f]
  symm
  iterate 6 rw [marj_even_step _ (by decide)]
  rw [marj_odd _ (by decide)]
  rfl

end CollatzConjecture.Ceiling.OrientedHarmonicMass
