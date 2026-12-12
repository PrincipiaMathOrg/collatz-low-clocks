import Collatz.Community.Ledger.DyadicErasureOperator
import Collatz.Community.Ledger.DyadicErasureCoefficients
import Collatz.Community.Ledger.Profile214GapThreeF6Fixed

/-! The weighted step and dyadic push on ℓ¹ coordinates normalized by the power weight. -/
namespace CollatzConjecture.DyadicErasure

noncomputable abbrev weight (s x : ℝ) : ℝ := x^(-s)

private theorem weight_pos (s : ℝ) {x : ℝ} (positive : 0 < x) : 0 < weight s x :=
  Real.rpow_pos_of_pos positive _

private theorem decay_nonneg (s : ℝ) : 0 ≤ weight s 2 := (weight_pos s (by norm_num)).le

section Weighted
variable {α : Type*} [DecidableEq α]
variable (size : α → ℝ) (f : α → α) (s : ℝ)


private theorem coeff_le (positive : ∀ n, 0 < size n) (bound : ∀ n, size n ≤ 2*size (f n))
    (hs : 0 ≤ s) (n : α) :
    ‖weight s (size (f n))/weight s (size n)‖ ≤ (2:ℝ)^s := by
  rw [Real.norm_of_nonneg (div_pos (weight_pos s (positive (f n))) (weight_pos s (positive n))).le,
    div_le_iff₀ (weight_pos s (positive n))]
  have lower : size n/2 ≤ size (f n) := by linarith only [bound n]
  calc
    weight s (size (f n)) ≤ weight s (size n/2) :=
      Real.rpow_le_rpow_of_nonpos (div_pos (positive n) (by norm_num : (0:ℝ) < 2)) lower (by linarith only [hs])
    _ = (2:ℝ)^s*weight s (size n) := by
      change (size n/2)^(-s)=(2:ℝ)^s*(size n)^(-s)
      rw [Real.div_rpow (positive n).le (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) s,div_inv_eq_mul,mul_comm]

/-- A step on coefficients normalized by scaling the nth coordinate by its weight. -/
noncomputable def weightedStep (positive : ∀ n, 0 < size n) (bound : ∀ n, size n ≤ 2*size (f n))
    (hs : 0 ≤ s) : Coefficients α →L[ℝ] Coefficients α :=
  push f (fun n => weight s (size (f n))/weight s (size n)) (coeff_le size f s positive bound hs)

noncomputable def weightedDouble (d : α → α) : Coefficients α →L[ℝ] Coefficients α :=
  push d (fun _ => weight s 2) (fun _ => by rw [Real.norm_of_nonneg (decay_nonneg s)])

theorem weightedStep_atom (positive : ∀ n, 0 < size n) (bound : ∀ n, size n ≤ 2*size (f n))
    (hs : 0 ≤ s) (n : α) (x : ℝ) :
    weightedStep size f s positive bound hs (atom n x)=
      atom (f n) ((weight s (size (f n))/weight s (size n))*x) :=
  push_atom f _ (coeff_le size f s positive bound hs) n x

/-- An unnormalized unit basis vector has normalized coefficient equal to its weight. -/
theorem weightedStep_basis (positive : ∀ n, 0 < size n) (bound : ∀ n, size n ≤ 2*size (f n))
    (hs : 0 ≤ s) (n : α) :
    weightedStep size f s positive bound hs (atom n (weight s (size n)))=
      atom (f n) (weight s (size (f n))) := by
  rw [weightedStep_atom,div_mul_cancel₀ _ (weight_pos s (positive n)).ne']

theorem weightedDouble_atom (d : α → α) (n : α) (x : ℝ) :
    weightedDouble s d (atom n x)=atom (d n) (weight s 2*x) :=
  push_atom d _ _ n x

theorem weightedDouble_norm_le (d : α → α) :
    ‖weightedDouble s d‖ ≤ weight s 2 :=
  push_norm d _ _ (decay_nonneg s)

private theorem weight_double (positive : ∀ n, 0 < size n) (d : α → α) (double : ∀ n, size (d n)=2*size n) (n : α) :
    weight s (size (d n))=weight s 2*weight s (size n) := by
  simp only [double,weight,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (positive n).le]

theorem weightedDouble_ratio (positive : ∀ n, 0 < size n) (d : α → α) (double : ∀ n, size (d n)=2*size n) (n : α) :
    weight s (size (d n))/weight s (size n)=weight s 2 := by
  rw [weight_double size s positive d double]
  exact mul_div_cancel_right₀ _ (weight_pos s (positive n)).ne'

theorem weightedDouble_basis (positive : ∀ n, 0 < size n) (d : α → α)
    (double : ∀ n, size (d n)=2*size n) (n : α) :
    weightedDouble s d (atom n (weight s (size n)))=
      atom (d n) (weight s (size (d n))) := by
  rw [weightedDouble_atom,weight_double size s positive d double]

theorem weighted_halve_double (positive : ∀ n, 0 < size n) (bound : ∀ n, size n ≤ 2*size (f n))
    (hs : 0 ≤ s) (d : α → α)
    (double : ∀ n, size (d n)=2*size n) (halve : ∀ n, f (d n)=n) :
    weightedStep size f s positive bound hs*weightedDouble s d=1 := by
  apply ext_atom
  intro n x
  rw [mul_apply_eq_comp,weightedDouble_atom,weightedStep_atom,halve,
    weight_double size s positive d double]
  change atom n (weight s (size n)/(weight s 2*weight s (size n))*(weight s 2*x))=atom n x
  congr 1
  field_simp [(weight_pos s (positive n)).ne',(weight_pos s (by norm_num : (0:ℝ) < 2)).ne']

theorem weightedStep_norm [Nonempty α] (positive : ∀ n, 0 < size n) (bound : ∀ n, size n ≤ 2*size (f n))
    (hs : 0 ≤ s) (d : α → α)
    (double : ∀ n, size (d n)=2*size n) (halve : ∀ n, f (d n)=n) :
    ‖weightedStep size f s positive bound hs‖=(2:ℝ)^s := by
  apply le_antisymm (push_norm f _ _ (by positivity))
  obtain ⟨n⟩ := ‹Nonempty α›
  have reverse : weight s (size (f (d n)))/weight s (size (d n))=(2:ℝ)^s := by
    rw [halve,weight_double size s positive d double]
    calc
      _ = (weight s 2)⁻¹ := by
        field_simp [(weight_pos s (positive n)).ne',(weight_pos s (by norm_num : (0:ℝ) < 2)).ne']
      _ = _ := by dsimp [weight]; rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) s,inv_inv]
  have one_col := (weightedStep size f s positive bound hs).le_opNorm (atom (d n) 1)
  rw [weightedStep_atom,reverse,norm_atom,norm_atom,norm_one,mul_one,mul_one,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^s)] at one_col
  exact one_col

theorem weightedDouble_norm_image [Nonempty α] (positive : ∀ n, 0 < size n) (bound : ∀ n, size n ≤ 2*size (f n))
    (hs : 0 ≤ s) (d : α → α)
    (double : ∀ n, size (d n)=2*size n) (halve : ∀ n, f (d n)=n) (x : Coefficients α) :
    ‖weightedDouble s d x‖=weight s 2*‖x‖ := by
  apply le_antisymm
    (((weightedDouble s d).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (weightedDouble_norm_le s d) (norm_nonneg x)))
  have reverse := (weightedStep size f s positive bound hs).le_opNorm (weightedDouble s d x)
  rw [←mul_apply_eq_comp,weighted_halve_double size f s positive bound hs d double halve,
    weightedStep_norm size f s positive bound hs d double halve] at reverse
  change ‖x‖ ≤ (2:ℝ)^s*‖weightedDouble s d x‖ at reverse
  change (2:ℝ)^(-s)*‖x‖ ≤ ‖weightedDouble s d x‖
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) s,←div_eq_inv_mul,div_le_iff₀ (by positivity)]
  rwa [mul_comm]

/-- Applicable to any halving-preserving domain with the displayed size bounds.
In particular the positive coprime domain of the 3x+1091 control satisfies them. -/
theorem weighted_erasure (positive : ∀ n, 0 < size n) (bound : ∀ n, size n ≤ 2*size (f n))
    (hs : 0 < s) (d : α → α)
    (double : ∀ n, size (d n)=2*size n) (halve : ∀ n, f (d n)=n) :
    Function.Surjective (1-weightedStep size f s positive bound hs.le : Coefficients α →L[ℝ] Coefficients α) := by
  have deltaSmall : weight s 2 < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs])
  have small := (weightedDouble_norm_le s d).trans_lt deltaSmall
  have eq := inverseTail_right (weighted_halve_double size f s positive bound hs.le d double halve) small
  intro x
  refine ⟨inverseTail (weightedDouble s d) x,?_⟩
  exact congrArg (fun L : Coefficients α →L[ℝ] Coefficients α => L x) eq

end Weighted

abbrev PositiveNatural := { n : ℕ // 0 < n }

def doubleNatural (n : PositiveNatural) : PositiveNatural := ⟨2*n.val, Nat.mul_pos (by decide) n.property⟩

def shortcutNatural (n : PositiveNatural) : PositiveNatural :=
  ⟨shortcutStep n.val, by
    have lower := Profile214GapThreeF6Fixed.le_two_mul_step n.val
    have pos := n.property
    omega⟩

private abbrev natSize (n : PositiveNatural) : ℝ := n.val

private theorem size_positive (n : PositiveNatural) : 0 < natSize n :=
  Nat.cast_pos.mpr n.property

private theorem shortcut_lower (n : PositiveNatural) : natSize n ≤ 2*natSize (shortcutNatural n) := by
  change (n.val:ℝ) ≤ 2*(shortcutStep n.val:ℝ)
  exact_mod_cast Profile214GapThreeF6Fixed.le_two_mul_step n.val

private theorem normal_double (n : PositiveNatural) : natSize (doubleNatural n)=2*natSize n := by
  simp [natSize,doubleNatural,Nat.cast_mul]

private theorem shortcut_double (n : PositiveNatural) : shortcutNatural (doubleNatural n)=n := by
  apply Subtype.ext
  change shortcutStep (2*n.val)=n.val
  rw [TowerJumpIsCollatz.ss_even _ (by omega)]
  omega

/-- Literal normalized pushforward of the ordinary shortcut. -/
noncomputable abbrev collatzStepOperator (s : ℝ) (hs : 0 ≤ s) :
    Coefficients PositiveNatural →L[ℝ] Coefficients PositiveNatural :=
  weightedStep natSize shortcutNatural s size_positive shortcut_lower hs

theorem collatzStepOperator_norm (s : ℝ) (hs : 0 ≤ s) :
    ‖collatzStepOperator s hs‖=(2:ℝ)^s := by
  letI : Nonempty PositiveNatural := ⟨⟨1,by decide⟩⟩
  exact weightedStep_norm natSize shortcutNatural s size_positive shortcut_lower hs
    doubleNatural normal_double shortcut_double

theorem decaying_coinvariants_erased (s : ℝ) (hs : 0 < s) :
    Function.Surjective
      (1-collatzStepOperator s hs.le : Coefficients PositiveNatural →L[ℝ] Coefficients PositiveNatural) :=
  weighted_erasure natSize shortcutNatural s size_positive shortcut_lower hs
    doubleNatural normal_double shortcut_double

#print axioms weighted_erasure
#print axioms weightedDouble_norm_image
#print axioms collatzStepOperator_norm
#print axioms decaying_coinvariants_erased

end CollatzConjecture.DyadicErasure
