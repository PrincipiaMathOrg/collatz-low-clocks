import Collatz.Community.Ledger.TritMixingLift
import Collatz.Community.Ledger.TaoFourierDecay
import Collatz.Community.Ledger.TritCollision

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
# Fine-scale Syracuse mixing at every polynomial power

Link jtsonis's TaoFourierDecay.tao_prop117 through TaoFourierLink
to the finite PMF in the project's port of Lech Mazur's formalization.
The gap list recursion permits an arbitrary bounded test of its sum.
For the full-length PMF set the test equal to one. The character sign,
normalization and the order of the gaps are verified in pmf_character.

* arbitrary_primitive gives syracPMFPrimitivePolynomialDecayAt A
  for every natural A with an unspecified constant.
* arbitrary_mixing, h_all and transfer_all then give the full range
  1 <= m <= n, via one_power_loss from TritMixingLift.
* trit_all_sets bounds the mass v of any fraction delta of a trit
  period by v^(2*d+1) <= C_d * delta^d for every d >= 1. Uses the
  quotient count of TritCollision. No uniformity in d is claimed.

This does not estimate a shortened walk, the endpoint d = infinity,
or a law conditional on a prescribed initial residue.
-/

namespace CollatzConjecture.Ceiling.TritMixingPowers
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritCollision
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ u₀ v₀ : ZMod (3 ^ n)} {w : List ℕ+}

/-- TaoFourier's unit hypothesis from the project's PMF formulation. -/
theorem primitive_unit (hξ : zmodThreePrimitive n ξ) : IsUnit ξ := by
  have hn : ¬3 ∣ ξ.val := by
    rintro ⟨k, hk⟩
    apply hξ
    exact ⟨(k : ZMod (3^n)), by simpa [hk] using (ZMod.natCast_zmod_val ξ).symm⟩
  have h : Nat.Coprime ξ.val (3^n) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd
      Nat.prime_three).mpr hn))
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr h

theorem kernel_eM (z ξ : ZMod (3 ^ n)) :
    taoForwardDFTKernel z ξ = eM (ξ * z) := by
  have hh := stdAddChar_neg_intCast_realRatio (N := 3^n) ((ξ*z).val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at hh
  rw [taoForwardDFTKernel, mul_comm, hh]
  unfold eM
  push_cast
  rfl

/-- Decompose the list expectation directly as an outer geometric sum. -/
theorem list_geometric (k : ℕ) (f : List ℕ+ → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1) :
    (∑' w : List ℕ+, ((geom2PNatListPMF (k+1) w).toReal : ℂ) * f w) =
    ∑' a : ℕ, (((1 / 2 : ℝ) ^ (a+1) : ℝ) : ℂ) *
      ∑' w : List ℕ+, ((geom2PNatListPMF k w).toReal : ℂ) * f (Nat.succPNat a :: w) := by
  let g := fun p : ℕ × List ℕ+ => Nat.succPNat p.1 :: p.2
  have hg : Function.Injective g := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    obtain ⟨hh,rfl⟩ := List.cons.inj he
    have := congrArg Subtype.val hh
    simp [Nat.succPNat] at this
    exact congrArg (fun x => (x,u)) this
  let P := geom2PNatListPMF (k+1)
  let F := fun w => ((P w).toReal : ℂ) * f w
  have hs : Function.support F ⊆ Set.range g := by
    intro w hw
    cases w with
    | nil => exact False.elim (hw (by simp [F, P, geom2PNatListPMF_succ_apply_nil]))
    | cons a w =>
      exact ⟨((a : ℕ)-1,w), by
        change Nat.succPNat ((a : ℕ)-1) :: w = a :: w
        rw [show Nat.succPNat ((a : ℕ)-1) = a from Subtype.ext (Nat.sub_add_cancel a.2)]⟩
  have hv : Summable F := by
    refine Summable.of_norm_bounded (pmf_summable_toReal P) fun w => ?_
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hf _)
  rw [← hg.tsum_eq (f := F) hs]
  refine (hv.comp_injective hg).tsum_prod.trans ?_
  apply tsum_congr
  intro a
  rw [← tsum_mul_left]
  refine tsum_congr fun w => ?_
  simp only [Function.comp_apply, F, g, P, geom2PNatListPMF_succ_apply_cons,
    ENNReal.toReal_mul, geom2PNat_apply_toReal, Complex.ofReal_mul, mul_assoc]
  rfl

end CollatzConjecture.Ceiling.TritMixingPowers

namespace CollatzConjecture.Ceiling.TritMixingPowers
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritCollision
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ u₀ v₀ : ZMod (3 ^ n)} {w : List ℕ+}

/-- Expected character with an extra bounded test on the total of k gaps.
The conductor n can differ from k. -/
noncomputable def saltFourier (n : ℕ) (ξ : ZMod (3^n)) (k : ℕ) (x : ZMod (3^n))
    (f : ℕ → ℂ) : ℂ :=
  ∑' w : List ℕ+, ((geom2PNatListPMF k w).toReal : ℂ) *
    (eM (ξ * (x * taoSection7OffsetPrefix n k w)) * f (taoTupleWeight w))

theorem salt_zero (ξ x : ZMod (3^n)) (f : ℕ → ℂ) : saltFourier n ξ 0 x f = f 0 := by
  unfold saltFourier
  rw [tsum_eq_single ([] : List ℕ+)]
  · simp [geom2PNatListPMF,taoSection7OffsetPrefix,eM]
  · intro w hw
    simp [geom2PNatListPMF,PMF.pure_apply,hw]

theorem salt_next (ξ x : ZMod (3^n)) (k : ℕ) (f : ℕ → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) :
    saltFourier n ξ (k+1) x f =
    ∑' a : ℕ, (((1 / 2 : ℝ) ^ (a+1) : ℝ) : ℂ) *
      (eM (ξ * (x * ((2 : ZMod (3^n))^(a+1))⁻¹)) *
       saltFourier n ξ k (3 * x * ((2 : ZMod (3^n))^(a+1))⁻¹) (fun t => f (a+1+t))) := by
  unfold saltFourier
  rw [list_geometric k _ (fun w => by rw [norm_mul, norm_eM, one_mul]; exact hf _)]
  refine tsum_congr fun a => ?_
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [taoSection7OffsetPrefix_cons, taoTupleWeight_cons]
  change ((geom2PNatListPMF k w).toReal : ℂ) * (eM (ξ * (x *
    (((2 : ZMod (3^n))^(a+1))⁻¹ * (1 + 3 * taoSection7OffsetPrefix n k w)))) *
    f (a+1+taoTupleWeight w)) = _
  rw [show ξ * (x * (((2 : ZMod (3^n))^(a+1))⁻¹ * (1 + 3 * taoSection7OffsetPrefix n k w))) =
    ξ * (x * ((2 : ZMod (3^n))^(a+1))⁻¹) +
    ξ * (3 * x * ((2 : ZMod (3^n))^(a+1))⁻¹ * taoSection7OffsetPrefix n k w) by ring, eM_add]
  ring

end CollatzConjecture.Ceiling.TritMixingPowers

namespace CollatzConjecture.Ceiling.TritMixingPowers
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritCollision
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ u₀ v₀ : ZMod (3 ^ n)} {w : List ℕ+}

theorem salt_half_power (n a : ℕ) :
    ((2 : ZMod (3 ^ n)) ^ a)⁻¹ = hf n ^ a := by
  have he : (2 : ZMod (3^n)) ^ a * hf n ^ a = 1 := by rw [← mul_pow,two_mul_hf,one_pow]
  exact left_inv_eq_right_inv (taoZModThreePow_inv_two_pow_mul n a) he

theorem salt_full (n : ℕ) (ξ : ZMod (3^n)) (k : ℕ) :
    ∀ x : ZMod (3^n), saltFourier n ξ k x (fun _ => 1) = Sv n ξ k x := by
  induction k with
  | zero => intro x; rw [salt_zero,Sv]
  | succ k ih =>
    intro x
    rw [salt_next ξ x k _ (by simp), Sv]
    apply tsum_congr
    intro a
    rw [salt_half_power,ih]

theorem pmf_character (hn : 1 ≤ n) (hξ : zmodThreePrimitive n ξ) :
    ZMod.dft (pmfComplexMass (syracPMF n)) ξ = Schi n ξ := by
  rw [TaoSection7CharacterBridgeStatement.source_law n hn ξ hξ, Schi, ← salt_full]
  unfold taoSection7SChi saltFourier
  refine tsum_congr fun w => ?_
  rw [taoSection7CharacterTerm, kernel_eM, taoSection7OffsetZMod_eq_offsetPrefix, one_mul, mul_one]

end CollatzConjecture.Ceiling.TritMixingPowers

namespace CollatzConjecture.Ceiling.TritMixingPowers
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritCollision
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b l T B : ℕ} {C : ℝ}

variable {ξ u₀ v₀ : ZMod (3 ^ n)} {w : List ℕ+}

/-- The project character bound of jtsonis, now in the interface used
by the fine-scale argument for the port. -/
theorem arbitrary_primitive (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ syracPMFPrimitivePolynomialDecayAt A C := by
  obtain ⟨C,h⟩ := tao_prop117 (A : ℝ)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro n hn ξ hξ
  rw [pmf_character hn hξ]
  have hu := h n ξ hn (primitive_unit hξ)
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv] at hu
  exact hu.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

theorem arbitrary_mixing (A : ℕ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ syracFineScaleMixingAt A C := by
  obtain ⟨C, hC, hd⟩ := arbitrary_primitive (A+1)
  exact ⟨_,lt_of_lt_of_le (by positivity : 0 < (2:ℝ)*100^A) (le_max_right _ _),
    one_power_loss hd hC.le hA⟩

theorem h_all (A : ℕ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      ∑ y ∈ range (3^n), |TaoDensity.h n y - TaoDensity.h m y| ≤
        (3:ℝ)^n * (C / (m:ℝ)^A) := by
  obtain ⟨C,hC,hd⟩ := arbitrary_mixing A hA
  exact ⟨C,hC,fun _ _ hm hmn => h_from_mixing hd hm hmn⟩

end CollatzConjecture.Ceiling.TritMixingPowers

namespace CollatzConjecture.Ceiling.TritMixingPowers
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritCollision
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

lemma salt_select {C u : ℝ} {D : ℕ} (hD : 1 ≤ D) (p : 0 < u) (b : u ≤ C) :
    ∃ j : ℕ, 1 ≤ j ∧ C ≤ (j:ℝ)^D*u ∧ (j:ℝ)^D*u ≤ 2^D*C := by
  have v : ∃ t : ℕ, C ≤ (t:ℝ)^D*u := by
    obtain ⟨t,d⟩ := exists_nat_gt (C/u)
    have h : 0 < (t:ℝ) := lt_trans (div_pos (p.trans_le b) p) d
    have r : 1 ≤ (t:ℝ) := by
      exact_mod_cast (show 1 ≤ t from Nat.succ_le_of_lt (by exact_mod_cast h))
    exact ⟨t,(div_le_iff₀ p).mp (d.le.trans (le_self_pow₀ r (by omega)))⟩
  let j := Nat.find v
  have l : C ≤ (j:ℝ)^D*u := Nat.find_spec v
  have q : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega] at l
    norm_num [show D ≠ 0 by omega] at l
    linarith
  refine ⟨j,q,l,?_⟩
  by_cases a : j=1
  · rw [a,Nat.cast_one,one_pow,one_mul]
    exact b.trans (le_mul_of_one_le_left (p.trans_le b).le (one_le_pow₀ (by norm_num)))
  have g : (↑(j-1:ℕ):ℝ)^D*u < C := lt_of_not_ge (Nat.find_min v (show j-1 < j by omega))
  have w : (j:ℝ) ≤ 2*(↑(j-1:ℕ):ℝ) := by exact_mod_cast (show j ≤ 2*(j-1) by omega)
  calc
    _ ≤ (2*(↑(j-1:ℕ):ℝ))^D*u := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) w _) p.le
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left g.le (by positivity)


theorem salt_cut {C : ℝ} {B : ℕ} (hp : 0 < C) (p : ∀ k m : ℕ, 1 ≤ k → k ≤ m →
    ∑ y ∈ range (3^m), |h m y - h k y| ≤ (3:ℝ)^m * (C / (k:ℝ)^B)) (q : 1 ≤ j) (g : S ⊆ range (3^k)) :
    (∑ z ∈ S, h k z)/(3:ℝ)^k ≤
      (3*(j:ℝ))*Real.sqrt (S.card/(3:ℝ)^k) + C/(j:ℝ)^B := by
  rcases le_total k j with v|v
  · refine (trit_card_scaled le_rfl g).trans ((mul_le_mul_of_nonneg_right ?_
      (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
    have e : (k:ℝ) ≤ j := by exact_mod_cast v
    have d : 1 ≤ (j:ℝ) := by exact_mod_cast q
    linarith
  have l : ∑ z ∈ S, h k z ≤ (∑ z ∈ S, h j z) + (3:ℝ)^k * (C/(j:ℝ)^B) := by
    refine le_trans (b:=∑ z ∈ S, (h j z + |h k z - h j z|)) ?_ ?_
    · exact sum_le_sum fun z _ => by linarith only [le_abs_self (h k z - h j z)]
    rw [sum_add_distrib]
    exact add_le_add le_rfl ((sum_le_sum_of_subset_of_nonneg g
      (fun _ _ _ => abs_nonneg _)).trans (p _ _ q v))
  refine (div_le_div_of_nonneg_right l (by positivity)).trans ?_
  rw [add_div,mul_comm ((3:ℝ)^k),mul_div_cancel_right₀ _ (by positivity)]
  refine add_le_add ((trit_card_scaled v g).trans (mul_le_mul_of_nonneg_right ?_
    (Real.sqrt_nonneg _))) le_rfl
  have d : 1 ≤ (j:ℝ) := by exact_mod_cast q
  linarith

end CollatzConjecture.Ceiling.TritMixingPowers

namespace CollatzConjecture.Ceiling.TritMixingPowers
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritCollision
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

lemma salt_optimize {C v δ : ℝ} (d : ℕ) (p : 0 < δ) (b : δ ≤ 1) (w : 0 ≤ v)
    (f : ∀ j : ℕ, 1 ≤ j → v ≤ 3*(j:ℝ)*Real.sqrt δ + C/(j:ℝ)^(2*d)) :
    v^(2*d+1) ≤ 8^(2*d+1) * max 1 C * δ^d := by
  let u := Real.sqrt δ
  obtain ⟨j,q,l,r⟩ := salt_select (D := 2*d+1) (by omega) (Real.sqrt_pos.mpr p)
    ((Real.sqrt_le_one.mpr b).trans (le_max_left 1 C))
  have g : C/(j:ℝ)^(2*d) ≤ j*u := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    exact ((le_max_right _ C).trans l).trans_eq (by unfold u; rw [pow_succ]; ring)
  have e : v ≤ 4*j*u := by
    have de := f j q
    change v ≤ 3*(j:ℝ)*u + C/(j:ℝ)^(2*d) at de
    linarith only [g,de]
  have z : u^2 = δ := Real.sq_sqrt p.le
  calc
    _ ≤ (4*(j:ℝ)*u)^(2*d+1) := pow_le_pow_left₀ w e _
    _ = 4^(2*d+1) * ((j:ℝ)^(2*d+1)*u) * δ^d := by rw [← z, ← pow_mul, mul_pow, mul_pow, pow_succ u]; ring
    _ ≤ 4^(2*d+1) * (2^(2*d+1) * max 1 C) * δ^d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (by positivity)) (by positivity)
    _ = _ := by rw [show (8:ℝ) = 4*2 by norm_num, mul_pow]; ring

end CollatzConjecture.Ceiling.TritMixingPowers

namespace CollatzConjecture.Ceiling.TritMixingPowers
open Finset Filter Topology InvariantDensity TaoDensity TritMixingLift TritCollision
open Erdos1135.Tao Erdos1135.ND.PositiveDensity TaoCosine TaoFourier
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k e q : ℕ} {S : Finset ℕ} {F : ℕ → ℝ}

open Erdos1135.Tao Erdos1135.ND.PositiveDensity

theorem transfer_all (B : ℕ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n : ℕ}, 1 ≤ m → ∀ hmn : m ≤ n,
      ∀ (c : ZMod (3^n) → ℝ) (A : ℝ), (∀ X, |c X| ≤ A) →
        |∑ X, c X * syracPMFMassVector n X
          - ∑ X, c X * (zmodPowFiberAverageScale m n *
              syracPMFMassVector m (taoZModThreeProjection hmn X))|
          ≤ A * (C / (m : ℝ)^B) := by
  obtain ⟨C,hC,h⟩ := arbitrary_mixing B hB
  refine ⟨C,hC,?_⟩
  intro m n hm hmn c A hc
  exact (TaoTransfer.syrac_fineScale_transfer hmn c A hc).trans
    (mul_le_mul_of_nonneg_left (h n m hm hmn) ((abs_nonneg _).trans (hc 0)))

/-- Small sets of arbitrary shape. The implied exponent tends to 1/2 from below. -/
theorem trit_all_sets (d : ℕ) (hd : 1 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (S : Finset ℕ), S ⊆ range (3^k) →
      ((∑ z ∈ S, h k z)/(3:ℝ)^k)^(2*d+1) ≤ A * ((S.card:ℝ)/3^k)^d := by
  obtain ⟨C,hC,c⟩ := h_all (2*d) (by omega)
  refine ⟨8^(2*d+1)*max 1 C,by positivity,?_⟩
  intro k S g
  rcases S.eq_empty_or_nonempty with s|s
  · simp [s,show d ≠ 0 by omega]
  have v := card_pos.mpr s
  have b := card_le_card g
  rw [card_range] at b
  exact salt_optimize d (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast b))
    (div_nonneg (sum_nonneg (fun _ _ => h_nonneg ..)) (by positivity))
    (fun j q => salt_cut hC c q g)

end CollatzConjecture.Ceiling.TritMixingPowers
