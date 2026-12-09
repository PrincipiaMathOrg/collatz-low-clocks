import Mathlib
import Collatz.Community.Ledger.TwicePrimeHeightDenominators

/-!
# Prime block counts with arbitrary bounded seam heights

Supporting work on Cycle Arithmetic under explore-gcd-period, coordinated
with the Fourier owner; this file does not close the general parent task.
The already accepted binary integer exclusion is covered by SingleWindowCycles.
The new class permits arbitrary natural heights eps <= H, including H >= 3.

For a positive common internal word u, a > H, q = length(u)+1,
p = sum(u)+a, A = 2^p > B = 3^q, form the actual g-block word
  w = concat(j<g) (u ++ [a + eps(j+1) - eps(j)]).
Assume PRIME g >= 5 and nonconstant cyclic eps. If
  (g * 2^H)^4 <= 2^q,
then its ACTUAL reduced root denominator b satisfies
  2^(g*q) < b^4.
Thus b != 1, also at every rotation. no_affine_cycle derives A > B
from a hypothetical closed integer trajectory, rather than assuming it.

The full integer circulant certificate R has entries 2^eps(i-j).
Its nonvanishing follows internally from prime cyclotomic vanishing relations,
positivity at the trivial character, and Vandermonde injectivity. Unlike the
binary proof, no nonzero augmentation modulo g is assumed or needed.
Leibniz gives |R| <= g! * (2^H)^g <= (g*2^H)^g.
Over the possibly composite residue ring modulo G = (A^g-B^g)/(A-B),
adjugates retain nonunit loss: G divides b*N_base*|R|.
The exact numerator includes its GENERAL initial factor 2^eps(0).

Reused without modification: PrimeBlock definitions and arbitrary-ring
character/adjugate theorem from PrimeBlockPatternDenominators; actual wider
height word identities from the accepted TwicePrimeHeightDenominators module
(namespace TwicePrimeHeightActual); old BlockUnit base numerator bounds.
These imported adapters are credited as prior work, not new coverage.

Connection to Collatz: this proves actual integral-cycle exclusion for the
stated prime-block family. Universal coverage of all nontrivial integral
cycle words remains UNPROVED; such coverage would yield the existing
IntegralCycleWordExclusion and then noNontrivialCycle via CycleBridge.
Arbitrary varying internal block profiles and the global Fourier contradiction
remain open. This file proves neither central Collatz obligation nor the
official conjecture. No literature-novelty claim is made.
-/


/-! Component: HighPrimeDefs. -/
namespace CollatzConjecture.HighPrimeBlock

def weight {g : ℕ} (eps : ZMod g → ℕ) (i : ZMod g) : ℕ := 2 ^ eps i

def certificate {g : ℕ} [NeZero g] (eps : ZMod g → ℕ) : ℤ :=
  PrimeBlock.certificate (weight eps)

end CollatzConjecture.HighPrimeBlock


/-! Component: HighPrimeBounds. -/
namespace CollatzConjecture.HighPrimeBlock

open Finset

/-- The Leibniz bound for an integer matrix with entries of absolute value
at most `M`. This includes the empty matrix. -/
theorem abs_det_le_factorial_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (M : ℕ) (hC : ∀ i j, |C i j| ≤ (M : ℤ)) :
    |C.det| ≤ ((Fintype.card ι).factorial : ℤ) * (M : ℤ) ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, |(Equiv.Perm.sign σ : ℤ) * ∏ i, C (σ i) i| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, (M : ℤ) ^ Fintype.card ι := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul, Equiv.Perm.sign_abs, one_mul, abs_prod]
      calc
        _ ≤ ∏ _i : ι, (M : ℤ) :=
          prod_le_prod₀ (by intros; exact abs_nonneg _) (by intros; exact hC _ _)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

theorem natAbs_det_le_factorial_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (M : ℕ) (hC : ∀ i j, |C i j| ≤ (M : ℤ)) :
    C.det.natAbs ≤ (Fintype.card ι).factorial * M ^ Fintype.card ι := by
  have h := abs_det_le_factorial_mul_pow C M hC
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

theorem certificate_natAbs_le_factorial_mul_pow {g : ℕ} [NeZero g]
    (eps : ZMod g → ℕ) (H : ℕ) (hheight : ∀ i, eps i ≤ H) :
    (certificate eps).natAbs ≤ g.factorial * (2 ^ H) ^ g := by
  have hC : ∀ i j, |PrimeBlock.circ (weight eps) i j| ≤ ((2 ^ H : ℕ) : ℤ) := by
    intro i j
    change |((2 ^ eps (i - j) : ℕ) : ℤ)| ≤ ((2 ^ H : ℕ) : ℤ)
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (hheight (i - j))
  have h := natAbs_det_le_factorial_mul_pow (PrimeBlock.circ (weight eps)) (2 ^ H) hC
  simpa only [certificate, PrimeBlock.certificate, ZMod.card] using h

theorem certificate_natAbs_le_pow {g : ℕ} [NeZero g]
    (eps : ZMod g → ℕ) (H : ℕ) (hheight : ∀ i, eps i ≤ H) :
    (certificate eps).natAbs ≤ (g * 2 ^ H) ^ g := by
  calc
    _ ≤ g.factorial * (2 ^ H) ^ g :=
      certificate_natAbs_le_factorial_mul_pow eps H hheight
    _ ≤ g ^ g * (2 ^ H) ^ g := Nat.mul_le_mul_right _ (Nat.factorial_le_pow g)
    _ = _ := (mul_pow g (2 ^ H) g).symm

theorem certificate_abs_le_factorial_mul_pow {g : ℕ} [NeZero g]
    (eps : ZMod g → ℕ) (H : ℕ) (hheight : ∀ i, eps i ≤ H) :
    |certificate eps| ≤ ((g.factorial * (2 ^ H) ^ g : ℕ) : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast certificate_natAbs_le_factorial_mul_pow eps H hheight

theorem certificate_abs_le_pow {g : ℕ} [NeZero g]
    (eps : ZMod g → ℕ) (H : ℕ) (hheight : ∀ i, eps i ≤ H) :
    |certificate eps| ≤ (((g * 2 ^ H) ^ g : ℕ) : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast certificate_natAbs_le_pow eps H hheight

/-- The same loss-threshold argument works for any loss base `M`; the
number of blocks remains `g` throughout. -/
theorem fourth_power_gt_of_loss_bound {g q b L M : ℕ} (hg : 5 ≤ g)
    (_hq : 0 < q) (_hb : 0 < b) (_hL : 0 < L)
    (hraw : 2 ^ ((g - 2) * q) < b * L) (hLcap : L ≤ M ^ g)
    (hsize : M ^ 4 ≤ 2 ^ q) : 2 ^ (g * q) < b ^ 4 := by
  by_contra! hsmall
  have hL4 : L ^ 4 ≤ 2 ^ (g * q) := by
    calc
      _ ≤ (M ^ g) ^ 4 := Nat.pow_le_pow_left hLcap 4
      _ = (M ^ 4) ^ g := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ (2 ^ q) ^ g := Nat.pow_le_pow_left hsize g
      _ = 2 ^ (g * q) := by rw [← pow_mul, Nat.mul_comm q g]
  have hraw4 : 2 ^ (4 * ((g - 2) * q)) < b ^ 4 * L ^ 4 := by
    calc
      _ = (2 ^ ((g - 2) * q)) ^ 4 := by rw [← pow_mul]; congr 1; omega
      _ < (b * L) ^ 4 := Nat.pow_lt_pow_left hraw (by decide)
      _ = b ^ 4 * L ^ 4 := mul_pow b L 4
  have hupper : b ^ 4 * L ^ 4 ≤ 2 ^ (2 * (g * q)) := by
    calc
      _ ≤ 2 ^ (g * q) * 2 ^ (g * q) := Nat.mul_le_mul hsmall hL4
      _ = 2 ^ (2 * (g * q)) := by rw [← pow_add]; congr 1; omega
  have he : 2 * (g * q) ≤ 4 * ((g - 2) * q) := by
    have h : 2 * g ≤ 4 * (g - 2) := by omega
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right q h
  exact (not_lt_of_ge (hupper.trans (Nat.pow_le_pow_right (by decide : 0 < 2) he))) hraw4

theorem one_lt_of_loss_bound {g q b L M : ℕ} (hg : 5 ≤ g) (hq : 0 < q)
    (hb : 0 < b) (hL : 0 < L)
    (hraw : 2 ^ ((g - 2) * q) < b * L) (hLcap : L ≤ M ^ g)
    (hsize : M ^ 4 ≤ 2 ^ q) : 1 < b := by
  have h := fourth_power_gt_of_loss_bound hg hq hb hL hraw hLcap hsize
  by_contra! hb1
  have hb4 : b ^ 4 ≤ 1 := by simpa using Nat.pow_le_pow_left hb1 4
  have h2 : 1 ≤ 2 ^ (g * q) := Nat.one_le_pow _ _ (by decide)
  omega

theorem ne_one_of_loss_bound {g q b L M : ℕ} (hg : 5 ≤ g) (hq : 0 < q)
    (hb : 0 < b) (hL : 0 < L)
    (hraw : 2 ^ ((g - 2) * q) < b * L) (hLcap : L ≤ M ^ g)
    (hsize : M ^ 4 ≤ 2 ^ q) : b ≠ 1 :=
  (one_lt_of_loss_bound hg hq hb hL hraw hLcap hsize).ne'

/-- The exact comparison needs no asymptotic size budget. -/
theorem one_lt_of_raw_exponent_le_loss {g q b L : ℕ}
    (hraw : 2 ^ ((g - 2) * q) < b * L)
    (hLexp : L ≤ 2 ^ ((g - 2) * q)) : 1 < b := by
  by_contra! hb
  have hmul : b * L ≤ L := by simpa using Nat.mul_le_mul_right L hb
  omega

end CollatzConjecture.HighPrimeBlock


/-! Component: HighPrimeNonzero. -/
/-! A nonconstant positive prime-length pattern has a nonsingular circulant.
For nontrivial prime-order characters, the only rational vanishing relation
has constant coefficients. At the trivial character every weight is positive.
Vandermonde injectivity then supplies nonsingularity of the full circulant. -/

namespace CollatzConjecture.HighPrimeBlock

open Finset
open scoped Matrix

variable {g : ℕ} [NeZero g]

private def phaseEquiv (g : ℕ) [NeZero g] : Fin g ≃ ZMod g := by
  cases g with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact Equiv.refl _

private theorem phaseEquiv_val (i : Fin g) : ((phaseEquiv g) i).val = i.val := by
  cases g with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- The weight polynomial does not vanish at any g-th root of unity.
The irreducibility of the prime cyclotomic polynomial is used through
Mathlib's exact characterization of rational vanishing relations. -/
theorem eval_ne_zero {eps : ZMod g → ℕ} (hp : g.Prime)
    (hnonconstant : ∃ i j, eps i ≠ eps j) (z : ℂ) (hz : z^g=1) :
    PrimeBlock.eval (weight eps) z ≠ 0 := by
  classical
  let e : Fin g ≃ ZMod g := phaseEquiv g
  have heIndex (i : Fin g) : (e i).val=i.val := phaseEquiv_val i
  by_cases hz1 : z=1
  · subst z
    have hpos : 0 < ∑ i, weight eps i := by
      apply sum_pos' (fun i _ => Nat.zero_le (weight eps i))
      exact ⟨0, mem_univ 0, by unfold weight; positivity⟩
    have hcast : ((∑ i, weight eps i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    simpa only [PrimeBlock.eval, one_pow, mul_one, ← Nat.cast_sum] using hcast
  have hprimitive : IsPrimitiveRoot z g :=
    isPrimitiveRoot_of_mem_nthRootsFinset hp
      ((Polynomial.mem_nthRootsFinset hp.pos 1).mpr hz) hz1
  intro hvanish
  have hfin : (∑ i : Fin g, (weight eps (e i) : ℂ)*z^i.val)=0 := by
    calc
      _ = PrimeBlock.eval (weight eps) z := by
        simpa only [heIndex, PrimeBlock.eval] using
          e.sum_comp (fun i : ZMod g => (weight eps i : ℂ)*z^i.val)
      _ = 0 := hvanish
  have hequal := (hprimitive.sum_eq_zero_iff_forall_eq_int hp
    (fun i : Fin g => (weight eps (e i) : ℤ))).mp
      (by simpa only [Int.cast_natCast] using hfin)
  obtain ⟨i, j, hij⟩ := hnonconstant
  have hweights : weight eps i = weight eps j := by
    have h := hequal (e.symm i) (e.symm j)
    simp only [Equiv.apply_symm_apply] at h
    exact_mod_cast h
  apply hij
  exact Nat.pow_right_injective (by decide : 2≤2) hweights

/-- The full complex circulant is a unit, proved by its complete family of
prime-order character rows and Vandermonde injectivity. -/
theorem complex_circulant_isUnit {eps : ZMod g → ℕ} (hp : g.Prime)
    (hnonconstant : ∃ i j, eps i ≠ eps j) :
    IsUnit ((PrimeBlock.circ (weight eps)).map (fun a : ℤ => (a:ℂ))) := by
  classical
  let C : Matrix (ZMod g) (ZMod g) ℂ :=
    (PrimeBlock.circ (weight eps)).map (fun a : ℤ => (a:ℂ))
  let e : Fin g ≃ ZMod g := phaseEquiv g
  have heIndex (i : Fin g) : (e i).val=i.val := phaseEquiv_val i
  let ζ : ℂ := Complex.exp (2*Real.pi*Complex.I/g)
  have hζ : IsPrimitiveRoot ζ g := Complex.isPrimitiveRoot_exp g hp.ne_zero
  have hinj : Function.Injective (fun i : Fin g => ζ^i.val) := by
    intro i j hij
    exact Fin.ext (hζ.pow_inj i.isLt j.isLt hij)
  have hkernel (v : ZMod g → ℂ) (hv : C *ᵥ v=0) : v=0 := by
    have hfin : (fun i : Fin g => v (e i))=0 := by
      apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hinj
      intro j
      let z : ℂ := ζ^j.val
      have hz : z^g=1 := by
        dsimp [z]
        rw [pow_right_comm, hζ.pow_eq_one, one_pow]
      have heval := eval_ne_zero hp hnonconstant z hz
      have hrow : (fun i : ZMod g => z^i.val) ᵥ* C =
          fun i : ZMod g => PrimeBlock.eval (weight eps) z*z^i.val := by
        simpa only [one_mul] using
          PrimeBlock.character_vecMul_circ (weight eps) z hz 1
      have hprod : PrimeBlock.eval (weight eps) z *
          (∑ i : ZMod g, z^i.val*v i)=0 := by
        calc
          _ = (fun i : ZMod g => PrimeBlock.eval (weight eps) z*z^i.val) ⬝ᵥ v := by
            simp only [dotProduct, mul_sum, mul_assoc]
          _ = ((fun i : ZMod g => z^i.val) ᵥ* C) ⬝ᵥ v := by rw [hrow]
          _ = (fun i : ZMod g => z^i.val) ⬝ᵥ (C *ᵥ v) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
          _ = 0 := by rw [hv]; simp [dotProduct]
      have hsum : (∑ i : ZMod g, z^i.val*v i)=0 :=
        (mul_eq_zero.mp hprod).resolve_left heval
      have hsumFin : (∑ i : Fin g, z^i.val*v (e i))=0 := by
        calc
          _ = ∑ i : ZMod g, z^i.val*v i := by
            simpa only [heIndex] using e.sum_comp (fun i => z^i.val*v i)
          _ = 0 := hsum
      simpa only [z] using hsumFin
    funext i
    have hi := congrFun hfin (e.symm i)
    simpa only [Equiv.apply_symm_apply, Pi.zero_apply] using hi
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  have hv : C *ᵥ (v-w)=0 := by rw [Matrix.mulVec_sub, h, sub_self]
  exact sub_eq_zero.mp (hkernel (v-w) hv)

/-- Arbitrary nonconstant natural heights at prime block count have a
nonzero full integer circulant certificate. No height cap is needed here. -/
theorem certificate_ne_zero {eps : ZMod g → ℕ} (hp : g.Prime)
    (hnonconstant : ∃ i j, eps i ≠ eps j) : certificate eps ≠ 0 := by
  have hunit := complex_circulant_isUnit hp hnonconstant
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hcast : (certificate eps : ℂ) =
      ((PrimeBlock.circ (weight eps)).map (fun a : ℤ => (a:ℂ))).det :=
    Int.cast_det (PrimeBlock.circ (weight eps))
  intro h
  apply hdet
  rw [← hcast, h, Int.cast_zero]

#print axioms eval_ne_zero
#print axioms certificate_ne_zero

end CollatzConjecture.HighPrimeBlock


/-! Component: HighPrimeActual. -/
namespace CollatzConjecture.HighPrimeBlock

open Finset
variable {g : ℕ} [NeZero g]

theorem height_sum_eq_eval {R : Type*} [CommRing R] (eps : ZMod g → ℕ) (z : R) :
    (∑ j ∈ range g, (2:R) ^ PrimeBlock.height eps j * z ^ j) =
      PrimeBlock.eval (weight eps) z := by
  rw [← PrimeBlock.sum_range_eq_eval]
  simp only [weight, PrimeBlock.height, Nat.cast_pow, Nat.cast_ofNat]

/-- General heights and a general residue ring: no forcing-unit assumption. -/
theorem geometric_dvd_mul_certificate (A B W N D b : ℕ) (eps : ZMod g → ℕ)
    (hGdiv : BlockUnit.geometric A B g ∣ D)
    (hB : Nat.Coprime (BlockUnit.geometric A B g) B)
    (hcancel : D ∣ b*N)
    (hnum : 2 ^ eps 0 * N = W * BlockUnit.weightedSum A B (PrimeBlock.height eps) g) :
    BlockUnit.geometric A B g ∣ b*W*(certificate eps).natAbs := by
  let G := BlockUnit.geometric A B g
  let R := ZMod G
  have hBunit : IsUnit (B:R) := (ZMod.isUnit_iff_coprime B G).mpr hB.symm
  let β : Rˣ := ZMod.unitOfCoprime B hB.symm
  have hβ : (↑β:R)=(B:R) := ZMod.coe_unitOfCoprime B hB.symm
  let z : R := (A:R)*↑(β⁻¹)
  have hA : (A:R)=z*(B:R) := by
    dsimp [z]
    rw [← hβ]
    simp [mul_assoc]
  have hGzero : (G:R)=0 := (ZMod.natCast_eq_zero_iff G G).mpr (dvd_refl G)
  have htel := BlockUnit.geometric_cast_mul_sub (R:=R) A B g
  change ((A:R)-(B:R))*(G:R)=(A:R)^g-(B:R)^g at htel
  rw [hGzero,mul_zero] at htel
  have hpow : (A:R)^g=(B:R)^g := sub_eq_zero.mp htel.symm
  have hz : z^g=1 := by
    apply (IsUnit.pow g hBunit).mul_left_cancel
    calc
      _ = (z*(B:R))^g := by rw [mul_pow]; ring
      _ = (A:R)^g := by rw [← hA]
      _ = (B:R)^g*1 := by rw [hpow,mul_one]
  have hw : (B:R)*(BlockUnit.weightedSum A B (PrimeBlock.height eps) g:R) =
      (B:R)^g*PrimeBlock.eval (weight eps) z := by
    have he := BlockUnit.weightedSum_cast_mul A B (PrimeBlock.height eps) g z hA
    rw [height_sum_eq_eval] at he
    exact he
  have hnr : (2:R)^eps 0*(N:R)=
      (W:R)*(BlockUnit.weightedSum A B (PrimeBlock.height eps) g:R) := by
    have hncast := congrArg (fun x : ℕ => (x:R)) hnum
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hncast
  have hbN : (b:R)*(N:R)=0 := by
    have hnzero := (ZMod.natCast_eq_zero_iff (b*N) G).mpr (hGdiv.trans hcancel)
    simpa only [Nat.cast_mul] using hnzero
  have hzero : ((b:R)*(W:R))*((B:R)^g*PrimeBlock.eval (weight eps) z)=0 := by
    calc
      _ = (b:R)*(W:R)*((B:R)*(BlockUnit.weightedSum A B (PrimeBlock.height eps) g:R)) :=
        by rw [hw]
      _ = (B:R)*((b:R)*((W:R)*(BlockUnit.weightedSum A B (PrimeBlock.height eps) g:R))) :=
        by ring
      _ = (B:R)*((b:R)*((2:R)^eps 0*(N:R))) := by rw [hnr]
      _ = (2:R)^eps 0*(B:R)*((b:R)*(N:R)) := by ring
      _ = 0 := by rw [hbN,mul_zero]
  have hkernel : ((b*W:ℕ):R)*PrimeBlock.eval (weight eps) z=0 := by
    have hh : (((b:R)*(W:R))*PrimeBlock.eval (weight eps) z)*(B:R)^g=0 := by
      convert hzero using 1; ring
    have he := (IsUnit.pow g hBunit).mul_left_eq_zero.mp hh
    simpa only [Nat.cast_mul] using he
  exact PrimeBlock.nat_dvd_mul_natAbs_certificate (weight eps) z hz hkernel

/-- Divisibility for the actual root denominator, not a surrogate numerator. -/
theorem geometric_factor_dvd_den_mul_certificate (u : List ℕ) {a H : ℕ}
    (eps : ZMod g → ℕ) (ha : H < a) (hheight : ∀ i, eps i ≤ H)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    BlockUnit.geometric (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) g ∣
      (cycleRoot (PrimeBlock.word u a eps)).den * wordNumerator (BlockUnit.base u a) *
        (certificate eps).natAbs := by
  let w := PrimeBlock.word u a eps
  let G := BlockUnit.geometric (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) g
  have hd : 0 < cycleDenominator w :=
    TwicePrimeHeightActual.word_denominator_pos u eps ha hheight hgap
  have hGD : G ∣ cycleDenominatorNat w := by
    rw [TwicePrimeHeightActual.word_denominator_nat u eps ha hheight]
    exact BlockUnit.geometric_dvd_pow_sub hgap.le g
  have hG3 : Nat.Coprime G 3 :=
    ((cycleDenominatorNat_coprime_three w hd).of_dvd_right hGD).symm
  exact geometric_dvd_mul_certificate
    (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) (wordNumerator (BlockUnit.base u a))
    (wordNumerator w) (cycleDenominatorNat w) (cycleRoot w).den eps hGD
    (hG3.pow_right (u.length + 1))
    (BlockUnit.cycle_denominator_dvd_den_mul_numerator w hd)
    (TwicePrimeHeightActual.word_numerator u eps ha hheight)

/-- The raw actual bound exposes only the certificate nonvanishing, to be
discharged internally in the final prime-height theorem. -/
theorem denominator_mul_certificate_exp_bound_of_ne_zero {u : List ℕ} {a H : ℕ}
    {eps : ZMod g → ℕ} (hu : ∀ x ∈ u, 0 < x) (ha : H < a)
    (hg : 3 ≤ g) (hheight : ∀ i, eps i ≤ H) (hcert : certificate eps ≠ 0)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    2 ^ ((g - 2) * (u.length + 1)) <
      (cycleRoot (PrimeBlock.word u a eps)).den * (certificate eps).natAbs := by
  have hbase : ∀ x ∈ BlockUnit.base u a, 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hu x hx
    · have hx' := List.mem_singleton.mp hx
      omega
  have hqp : u.length + 1 ≤ u.sum + a := by
    by_contra! h
    have h2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h.le
    have h3 := Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) (u.length + 1)
    exact (not_le_of_gt hgap) (h2.trans h3)
  have hW : 0 < wordNumerator (BlockUnit.base u a) :=
    wordNumerator_pos (by simp [BlockUnit.base])
  have hcap := wordNumerator_lt_pow_excess (BlockUnit.base u a) hbase
  simp only [BlockUnit.base, List.length_append, List.length_singleton, List.sum_append,
    List.sum_singleton] at hcap
  have hL : 0 < (certificate eps).natAbs := Int.natAbs_pos.mpr hcert
  have hdiv := geometric_factor_dvd_den_mul_certificate u eps ha hheight hgap
  rw [mul_right_comm _ (wordNumerator (BlockUnit.base u a))] at hdiv
  exact BlockUnit.denominator_exp_lower hqp (by omega) hg hW hcap hgap
    (Nat.mul_pos (cycleRoot (PrimeBlock.word u a eps)).den_pos hL) hdiv

#print axioms geometric_factor_dvd_den_mul_certificate
#print axioms denominator_mul_certificate_exp_bound_of_ne_zero

end CollatzConjecture.HighPrimeBlock


/-! Component: HighPrimeResult. -/
namespace CollatzConjecture.HighPrimeBlock

variable {g : ℕ} [NeZero g]

theorem denominator_mul_certificate_exp_bound {u : List ℕ} {a H : ℕ}
    {eps : ZMod g → ℕ} (hu : ∀ x ∈ u, 0 < x) (ha : H < a)
    (hp : g.Prime) (hg : 3 ≤ g) (hheight : ∀ i, eps i ≤ H)
    (hnonconstant : ∃ i j, eps i ≠ eps j)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    2 ^ ((g - 2) * (u.length + 1)) <
      (cycleRoot (PrimeBlock.word u a eps)).den * (certificate eps).natAbs :=
  denominator_mul_certificate_exp_bound_of_ne_zero hu ha hg hheight
    (certificate_ne_zero hp hnonconstant) hgap

/-- All nonvanishing, determinant loss, and actual numerator inputs are
proved from the word's parameters, including unrestricted bounded heights. -/
theorem denominator_fourth_power_exp_bound {u : List ℕ} {a H : ℕ}
    {eps : ZMod g → ℕ} (hu : ∀ x ∈ u, 0 < x) (ha : H < a)
    (hp : g.Prime) (hg : 5 ≤ g) (hheight : ∀ i, eps i ≤ H)
    (hnonconstant : ∃ i j, eps i ≠ eps j)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a))
    (hsize : (g * 2 ^ H) ^ 4 ≤ 2 ^ (u.length + 1)) :
    2 ^ (g * (u.length + 1)) < (cycleRoot (PrimeBlock.word u a eps)).den ^ 4 := by
  have hL := Int.natAbs_pos.mpr (certificate_ne_zero hp hnonconstant)
  exact fourth_power_gt_of_loss_bound hg (by omega)
    (cycleRoot (PrimeBlock.word u a eps)).den_pos hL
    (denominator_mul_certificate_exp_bound hu ha hp (by omega) hheight hnonconstant hgap)
    (certificate_natAbs_le_pow eps H hheight) hsize

/-- A complete actual-family integrality exclusion, rather than a criterion
with a caller-supplied resultant or Fourier estimate. -/
theorem no_integral_root {u : List ℕ} {a H : ℕ}
    {eps : ZMod g → ℕ} (hu : ∀ x ∈ u, 0 < x) (ha : H < a)
    (hp : g.Prime) (hg : 5 ≤ g) (hheight : ∀ i, eps i ≤ H)
    (hnonconstant : ∃ i j, eps i ≠ eps j)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a))
    (hsize : (g * 2 ^ H) ^ 4 ≤ 2 ^ (u.length + 1)) :
    (cycleRoot (PrimeBlock.word u a eps)).den ≠ 1 := by
  have h := denominator_fourth_power_exp_bound hu ha hp hg hheight hnonconstant hgap hsize
  intro he
  rw [he, one_pow] at h
  exact (not_lt_of_ge (Nat.one_le_pow _ _ (by decide))) h

theorem no_integral_rotated_root {u : List ℕ} {a H : ℕ}
    {eps : ZMod g → ℕ} (hu : ∀ x ∈ u, 0 < x) (ha : H < a)
    (hp : g.Prime) (hg : 5 ≤ g) (hheight : ∀ i, eps i ≤ H)
    (hnonconstant : ∃ i j, eps i ≠ eps j)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a))
    (hsize : (g * 2 ^ H) ^ 4 ≤ 2 ^ (u.length + 1)) (j : ℕ) :
    (cycleRoot ((PrimeBlock.word u a eps).rotate j)).den ≠ 1 := by
  rw [cycleRoot_den_list_rotate (PrimeBlock.word u a eps) j
    (TwicePrimeHeightActual.word_denominator_pos u eps ha hheight hgap)]
  exact no_integral_root hu ha hp hg hheight hnonconstant hgap hsize

/-- There is no closed integer affine trajectory for this actual word.
Contraction is derived from closure, not supplied as an additional premise. -/
theorem no_affine_cycle {u : List ℕ} {a H : ℕ}
    {eps : ZMod g → ℕ} (hu : ∀ x ∈ u, 0 < x) (ha : H < a)
    (hp : g.Prime) (hg : 5 ≤ g) (hheight : ∀ i, eps i ≤ H)
    (hnonconstant : ∃ i j, eps i ≠ eps j)
    (hsize : (g * 2 ^ H) ^ 4 ≤ 2 ^ (u.length + 1)) (x : ℕ) :
    ¬ AffineWord (PrimeBlock.word u a eps) x x := by
  intro hclosed
  have hw : PrimeBlock.word u a eps ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [PrimeBlock.word_length]
    exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne g)) (by omega)
  have hd := cycleDenominator_pos_of_affineWord hw hclosed
  have hNat : (3 : ℕ) ^ (PrimeBlock.word u a eps).length <
      2 ^ (PrimeBlock.word u a eps).sum := by
    exact_mod_cast sub_pos.mp hd
  rw [PrimeBlock.word_length, TwicePrimeHeightActual.word_sum u eps ha hheight] at hNat
  have hpow : (3 ^ (u.length + 1)) ^ g < (2 ^ (u.sum + a)) ^ g := by
    simpa only [← pow_mul, Nat.mul_comm (u.length + 1) g,
      Nat.mul_comm (u.sum + a) g] using hNat
  have hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a) := by
    by_contra! h
    exact (not_le_of_gt hpow) (Nat.pow_le_pow_left h g)
  apply no_integral_root hu ha hp hg hheight hnonconstant hgap hsize
  rw [cycleRoot_of_affineWord hw hclosed]
  simp

#print axioms denominator_fourth_power_exp_bound
#print axioms no_integral_root
#print axioms no_affine_cycle

end CollatzConjecture.HighPrimeBlock


/-! Component: HighPrimeControls. -/
namespace CollatzConjecture.HighPrimeBlock

/-- This algebraic control has nonzero integer determinant even though the
old nonzero-augmentation premise over the prime field is false. -/
def modularHeight (i : ZMod 7) : ℕ := if i = 0 ∨ i = 1 ∨ i = 3 then 3 else 0

theorem modular_augmentation_zero :
    (∑ i : ZMod 7, (weight modularHeight i : ZMod 7)) = 0 := by decide +kernel

theorem modular_certificate_nonzero : certificate modularHeight ≠ 0 := by
  apply certificate_ne_zero (by decide : Nat.Prime 7)
  exact ⟨0, 2, by decide +kernel⟩

/-- A dense height-three control, with fifty nonzero quadratic residues. -/
def controlHeight (i : ZMod 101) : ℕ :=
  if ∃ j : ZMod 101, j ≠ 0 ∧ j*j = i then 3 else 0

def controlPrefix : List ℕ := List.replicate 20 1 ++ [2] ++ List.replicate 19 1

theorem control_height_bound (i : ZMod 101) : controlHeight i ≤ 3 := by
  unfold controlHeight
  split <;> omega

theorem control_nonconstant : ∃ i j, controlHeight i ≠ controlHeight j := by
  refine ⟨0, 1, ?_⟩
  decide +kernel

theorem control_prefix_positive : ∀ x ∈ controlPrefix, 0 < x := by
  intro x hx
  simp [controlPrefix] at hx
  omega

theorem control_gap : 3 ^ (controlPrefix.length + 1) < 2 ^ (controlPrefix.sum + 24) := by
  norm_num [controlPrefix]

theorem control_size : (101 * 2 ^ 3) ^ 4 ≤ 2 ^ (controlPrefix.length + 1) := by
  norm_num [controlPrefix]

theorem control_dimensions :
    (PrimeBlock.word controlPrefix 24 controlHeight).length = 4141 ∧
    (PrimeBlock.word controlPrefix 24 controlHeight).sum = 6565 := by
  constructor
  · rw [PrimeBlock.word_length]
    norm_num [controlPrefix]
  · rw [TwicePrimeHeightActual.word_sum controlPrefix controlHeight
      (by decide : 3 < 24) control_height_bound]
    norm_num [controlPrefix]

/-- A concrete application of the fully derived bound. No numerical cycle
enumeration or pre-existing finite-period exclusion enters this proof. -/
theorem control_denominator_bound :
    2 ^ 4141 < (cycleRoot (PrimeBlock.word controlPrefix 24 controlHeight)).den ^ 4 := by
  have h := denominator_fourth_power_exp_bound control_prefix_positive (by decide : 3 < 24)
    (by decide : Nat.Prime 101) (by decide : 5 ≤ 101)
    control_height_bound control_nonconstant control_gap control_size
  convert h using 1
  congr 1

theorem control_no_affine_cycle (x : ℕ) :
    ¬ AffineWord (PrimeBlock.word controlPrefix 24 controlHeight) x x :=
  no_affine_cycle control_prefix_positive (by decide : 3 < 24)
    (by decide : Nat.Prime 101) (by decide : 5 ≤ 101)
    control_height_bound control_nonconstant control_size x

#print axioms control_denominator_bound
#print axioms control_no_affine_cycle

end CollatzConjecture.HighPrimeBlock
