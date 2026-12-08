import Collatz.Community.Ledger.RepeatedStretchSites
import Collatz.Community.Ledger.RationalCycleWordPowers

/-!
# Signed cofactor transport on an integer or common-denominator orbit

For an odd rational orbit with positive common denominator `b`, a valuation
step on its integer numerators has the form `2^e * y = 3*x+b`. The theorem
`physical_gap_transport` takes these individual steps as its input.
-/

namespace CollatzConjecture.CofactorGapTransport

abbrev P (w : List ℕ) : ℤ := 3 ^ w.length
abbrev Q (w : List ℕ) : ℤ := 2 ^ w.sum
abbrev C (w : List ℕ) : ℤ := wordNumerator w
abbrev excess (w : List ℕ) : ℤ := P w - Q w

/-- Numerator steps of the valuation word with common denominator `b`. -/
inductive ScaledWord (b : ℤ) : List ℕ → ℤ → ℤ → Prop
  | nil (x : ℤ) : ScaledWord b [] x x
  | cons {e : ℕ} {w : List ℕ} {x y z : ℤ} :
    2 ^ e * y = 3 * x + b → ScaledWord b w y z → ScaledWord b (e :: w) x z

/-- Clearing the fixed denominator of one rational valuation step. -/
theorem scaled_step_iff {b x y : ℤ} (e : ℕ) (hb : b ≠ 0) :
    (2 : ℤ)^e * y = 3*x+b ↔
      (2 : ℚ)^e * ((y : ℚ)/b) = 3*((x : ℚ)/b)+1 := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  field_simp [hb']
  exact_mod_cast Iff.rfl

/-- An integer valuation path from the ledger is the denominator-one instance. -/
theorem ScaledWord.of_affineWord {w : List ℕ} {x y : ℕ} (h : AffineWord w x y) :
    ScaledWord 1 w x y := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by exact_mod_cast hs) ih

theorem ScaledWord.formula {b x y : ℤ} {w : List ℕ} (hw : ScaledWord b w x y) :
    Q w * y = P w * x + b * C w := by
  induction hw with
  | nil => simp [Q, P, C, wordNumerator]
  | @cons e w x y z step _ ih =>
    simp only [Q, P, C, List.sum_cons, List.length_cons, pow_add, pow_succ,
      wordNumerator, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at *
    linear_combination (2 : ℤ)^e * ih + (3 : ℤ)^w.length * step

/-- The same signed integer occurs at the first and last copy boundaries. -/
def HasCofactor (w : List ℕ) (m : ℕ) (b first last d : ℤ) : Prop :=
  Q w ^ m * d = excess w * first + b * C w ∧
  P w ^ m * d = excess w * last + b * C w

theorem physical_cofactor {b : ℤ} {w : List ℕ} {m : ℕ} {x : ℕ → ℤ}
    (steps : ∀ k < m, ScaledWord b w (x k) (x (k+1))) :
    ∃ d, HasCofactor w m b (x 0) (x m) d := by
  have hx := fun k (hk : k < m) => (steps k hk).formula
  obtain ⟨a, ha⟩ := (RepeatedStretchSites.dvd_defect w.length w.sum m (b*C w) x hx).1
  have transport := RepeatedStretchSites.defect_iterate (P w) (Q w) (b*C w) x m hx
  change (Q w - P w) * x 0 - b*C w = Q w ^ m * a at ha
  refine ⟨-a, ?_, ?_⟩
  · dsimp only [excess]
    linear_combination ha
  · have hq : Q w ^ m ≠ 0 := by unfold Q; positivity
    apply mul_left_cancel₀ hq
    dsimp only [excess]
    linear_combination transport + P w ^ m * ha

/-- A copy which moves its entrance has a nonzero cofactor. -/
theorem cofactor_ne_zero_of_copy_moves {u : List ℕ} {m : ℕ} {b x y t d : ℤ}
    (hu : HasCofactor u m b x t d) (step : ScaledWord b u x y) (hxy : x ≠ y) :
    d ≠ 0 := by
  rintro rfl
  apply hxy
  have hq : Q u ≠ 0 := by unfold Q; positivity
  apply mul_left_cancel₀ hq
  have h := hu.1
  dsimp only [excess] at h
  linear_combination -step.formula + h

def junction (u g v : List ℕ) (m n : ℕ) (du dv : ℤ) : ℤ :=
  excess u * Q g * Q v ^ n * dv - excess v * P g * P u ^ m * du

def gapCarry (u g v : List ℕ) : ℤ :=
  excess u * Q g * C v - excess v * P g * C u + excess u * excess v * C g

theorem transport_across_gap {u g v : List ℕ} {m n : ℕ} {b x y z t du dv : ℤ}
    (hu : HasCofactor u m b x y du) (hg : ScaledWord b g y z)
    (hv : HasCofactor v n b z t dv) :
    junction u g v m n du dv = b * gapCarry u g v := by
  unfold junction gapCarry
  linear_combination excess u * Q g * hv.1 - excess v * P g * hu.2 +
    excess u * excess v * hg.formula

/-- Extract both cofactors from individual physical steps and transport across the gap. -/
theorem physical_gap_transport {u g v : List ℕ} {m n : ℕ}
    {b : ℤ} {x y : ℕ → ℤ}
    (hu : ∀ k < m, ScaledWord b u (x k) (x (k+1)))
    (hg : ScaledWord b g (x m) (y 0))
    (hv : ∀ k < n, ScaledWord b v (y k) (y (k+1))) :
    ∃ du dv, HasCofactor u m b (x 0) (x m) du ∧
      HasCofactor v n b (y 0) (y n) dv ∧
      junction u g v m n du dv = b * gapCarry u g v := by
  obtain ⟨du, hdu⟩ := physical_cofactor hu
  obtain ⟨dv, hdv⟩ := physical_cofactor hv
  exact ⟨du, dv, hdu, hdv, transport_across_gap hdu hg hdv⟩

/-- The rational affine map of the unscaled gap. -/
def gapMap (g : List ℕ) (x : ℚ) : ℚ := ((P g : ℚ)*x+C g)/(Q g : ℚ)

theorem gapCarry_zero_iff {u g v : List ℕ} (hu : excess u ≠ 0) (hv : excess v ≠ 0) :
    gapCarry u g v = 0 ↔ gapMap g (cycleRoot u) = cycleRoot v := by
  have hq : (Q g : ℚ) ≠ 0 := by unfold Q; positivity
  have hdu : (cycleDenominator u : ℚ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hu))
  have hdv : (cycleDenominator v : ℚ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hv))
  rw [show gapCarry u g v = 0 ↔ (gapCarry u g v : ℚ) = 0 by exact_mod_cast Iff.rfl]
  unfold gapMap cycleRoot
  field_simp [hq, hdu, hdv]
  push_cast [gapCarry, excess, cycleDenominator, P, Q, C]
  constructor <;> intro h <;> linear_combination h

theorem physical_junction_zero_iff {u g v : List ℕ} {m n : ℕ} {b x y z t du dv : ℤ}
    (hb : b ≠ 0) (eu : excess u ≠ 0) (ev : excess v ≠ 0)
    (hu : HasCofactor u m b x y du) (hg : ScaledWord b g y z)
    (hv : HasCofactor v n b z t dv) :
    junction u g v m n du dv = 0 ↔ gapMap g (cycleRoot u) = cycleRoot v := by
  rw [transport_across_gap hu hg hv, mul_eq_zero, or_iff_right hb, gapCarry_zero_iff eu ev]

theorem empty_gap_mixed_sign_ne {u v : List ℕ} (hu : u ≠ []) (hv : v ≠ [])
    (hs : (0 < excess u ∧ excess v < 0) ∨ (excess u < 0 ∧ 0 < excess v)) :
    gapCarry u [] v ≠ 0 := by
  have cu : 0 < C u := by exact_mod_cast wordNumerator_pos hu
  have cv : 0 < C v := by exact_mod_cast wordNumerator_pos hv
  simp only [gapCarry, Q, P, C, List.sum_nil, List.length_nil, pow_zero,
    wordNumerator, Nat.cast_zero, mul_one, mul_zero, add_zero]
  rcases hs with ⟨pu, nv⟩ | ⟨nu, pv⟩
  · exact (sub_pos.mpr ((mul_neg_of_neg_of_pos nv cu).trans (mul_pos pu cv))).ne'
  · exact (sub_neg.mpr ((mul_neg_of_neg_of_pos nu cv).trans (mul_pos pv cu))).ne

/-- The vanishing test can equivalently be stated as an actual fixed-point equation. -/
theorem gapCarry_zero_iff_fixed {u g v : List ℕ} (hu : excess u ≠ 0) (hv : excess v ≠ 0) :
    gapCarry u g v = 0 ↔
      (2 : ℚ)^v.sum * gapMap g (cycleRoot u) =
        (3 : ℚ)^v.length * gapMap g (cycleRoot u) + wordNumerator v := by
  have hd : cycleDenominator v ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hv))
  rw [gapCarry_zero_iff hu hv]
  constructor
  · intro h
    rw [h]
    exact RationalCycleWordPowers.cycleRoot_fixed v hd
  · intro h
    exact (RationalCycleWordPowers.fixed_point_unique v _ hd h).symm

theorem physical_empty_gap_mixed_sign_ne {u v : List ℕ} {m n : ℕ} {b x y t du dv : ℤ}
    (hb : b ≠ 0) (hu : u ≠ []) (hv : v ≠ [])
    (hs : (0 < excess u ∧ excess v < 0) ∨ (excess u < 0 ∧ 0 < excess v))
    (hdu : HasCofactor u m b x y du) (hdv : HasCofactor v n b y t dv) :
    junction u [] v m n du dv ≠ 0 := by
  rw [transport_across_gap hdu (ScaledWord.nil y) hdv]
  exact mul_ne_zero hb (empty_gap_mixed_sign_ne hu hv hs)

end CollatzConjecture.CofactorGapTransport

#print axioms CollatzConjecture.CofactorGapTransport.physical_gap_transport
#print axioms CollatzConjecture.CofactorGapTransport.physical_junction_zero_iff
#print axioms CollatzConjecture.CofactorGapTransport.physical_empty_gap_mixed_sign_ne
#print axioms CollatzConjecture.CofactorGapTransport.gapCarry_zero_iff_fixed
