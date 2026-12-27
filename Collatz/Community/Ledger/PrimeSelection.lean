import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
Prime-counting interface for finite families of reduced residue classes.
The prime character estimate is an explicit hypothesis, not a local axiom.
-/
namespace CollatzPrimeInterface
open scoped ComplexConjugate BigOperators
open Finset
noncomputable section

variable {q : ℕ} [NeZero q]
abbrev DC (m : ℕ) := DirichletCharacter ℂ m

def spectrum (r : (ZMod q)ˣ → ℝ) (χ : DC q) : ℂ :=
  ∑ a : (ZMod q)ˣ, (r a : ℂ) * χ (a : ZMod q)

omit [NeZero q] in
private lemma conj_unit (χ : DC q) (a : (ZMod q)ˣ) :
    conj (χ (a : ZMod q)) = χ ((a : ZMod q)⁻¹) := by
  have hn : ‖χ (a : ZMod q)‖ = 1 := χ.unit_norm_eq_one a
  apply mul_right_cancel₀ (show χ (a : ZMod q) ≠ 0 by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn)
  rw [Complex.conj_mul', hn, ← map_mul, ZMod.inv_mul_of_unit _ a.isUnit, map_one]
  simp

private lemma diag (a b : (ZMod q)ˣ) :
    ∑ χ : DC q, conj (χ (a : ZMod q)) * χ (b : ZMod q) =
      if a=b then (q.totient : ℂ) else 0 := by
  simp only [conj_unit, DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit,
    Units.val_inj]

theorem spectrum_energy (r : (ZMod q)ˣ → ℝ) :
    ∑ χ : DC q, ‖spectrum r χ‖^2 = (q.totient : ℝ) * ∑ a, r a ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.conj_mul', spectrum, map_sum, map_mul, Complex.conj_ofReal,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ (χ : DC q) (a b : (ZMod q)ˣ),
    (r a : ℂ)*conj (χ (a : ZMod q))*((r b : ℂ)*χ (b : ZMod q)) =
    (r a : ℂ)*r b*(conj (χ (a : ZMod q))*χ (b : ZMod q)) from by intros; ring]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,diag]
  simp [mul_ite,sq,mul_comm]

/-- Every K-element selection has total absolute error at most sqrt(K) E. -/
theorem selection (r : (ZMod q)ˣ → ℝ) (E : ℝ)
    (bound : ∀ χ : DC q, ‖spectrum r χ‖ ≤ E) (C : Finset (ZMod q)ˣ) :
    ∑ a ∈ C, |r a| ≤ Real.sqrt C.card * E := by
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc : Fintype.card (DC q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hE : 0 ≤ E := (norm_nonneg _).trans (bound 1)
  have hb : ∑ a, r a^2 ≤ E^2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [← spectrum_energy]
    calc
      _ ≤ ∑ _χ : DC q, E^2 := Finset.sum_le_sum fun χ _ =>
        pow_le_pow_left₀ (norm_nonneg _) (bound χ) _
      _ = _ := by simp [hc]
  have sub : ∑ a ∈ C, r a^2 ≤ E^2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      (fun a _ _ => sq_nonneg (r a))).trans hb
  have cs := Real.sum_mul_le_sqrt_mul_sqrt C (fun _ => 1) (fun a => |r a|)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,sq_abs] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hE,sub⟩) (Real.sqrt_nonneg _))

omit [NeZero q] in
/-- Mark a prime-power divisor of each occurrence. The cofactor keeps its
own character value, even if the argument is composite or a prime power. -/
theorem mark (χ : DC q) (x : ℕ) (hx : 1 < x) :
    ∑ d ∈ x.divisors, ((ArithmeticFunction.vonMangoldt d : ℂ) /
        (Real.log x : ℂ)) * (χ ((x / d : ℕ) : ZMod q) * χ (d : ZMod q)) =
      χ (x : ZMod q) := by
  have hn : (Real.log x : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)).ne'
  calc
    _ = ∑ d ∈ x.divisors, ((ArithmeticFunction.vonMangoldt d : ℂ) /
        (Real.log x : ℂ)) * χ (x : ZMod q) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [← map_mul, ← Nat.cast_mul, Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1]
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_div, ← Complex.ofReal_sum,
        ArithmeticFunction.vonMangoldt_sum, div_self hn, one_mul]

omit [NeZero q] in
/-- Every sample is counted with its own weight. Indices may share values. -/
theorem markOccurrences {ι : Type*} (s : Finset ι) (x : ι → ℕ) (χ : DC q)
    (hx : ∀ i ∈ s, 1 < x i) :
    ∑ i ∈ s, ∑ d ∈ (x i).divisors,
      ((ArithmeticFunction.vonMangoldt d : ℂ) / (Real.log (x i) : ℂ)) *
      (χ ((x i / d : ℕ) : ZMod q) * χ (d : ZMod q)) =
      ∑ i ∈ s, χ (x i : ZMod q) :=
  Finset.sum_congr rfl fun i hi => mark χ (x i) (hx i hi)

/-- Interface with real-valued packet weights. R is the sum of all
logarithmic row budgets. The weighted score S has three contributions. -/
theorem packetBound (A G R J S B D E horizontal vertical rest : ℝ)
    (price : 832*A ≤ 13*R + 21*J)
    (rows : 4*J + S ≤ 128*A + 6*G)
    (decomp : S = horizontal + vertical + rest)
    (intervalEstimate : -E ≤ horizontal)
    (balance : vertical = 0)
    (floorBound : -2*D ≤ rest)
    (cost : 2*D + E ≤ 3*J/4 + B) :
    64*A ≤ 169*R + 504*G + 84*B := by
  linarith

#print axioms packetBound
#print axioms mark
#print axioms markOccurrences
#print axioms spectrum_energy
#print axioms selection
end
end CollatzPrimeInterface
