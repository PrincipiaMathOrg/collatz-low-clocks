import Collatz.Ledger.ShortcutIncomingSignBlocks

/-! # Reindexing odd sources by actual incoming Syracuse branches -/

namespace CollatzConjecture

open Erdos1135.Tao

private theorem two_pow_mod_three_for_odd_reindex (e : ℕ) :
    (2 : ℕ)^e % 3 = if e % 2 = 0 then 1 else 2 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : e % 2 = 0
    · have hn : (e + 1) % 2 ≠ 0 := by omega
      simp [h, hn]
    · have hn : (e + 1) % 2 = 0 := by omega
      simp [h, hn]

private theorem syracuse_mod_three_ne_zero_for_odd_reindex (x : ℕ) : syracuse x % 3 ≠ 0 := by
  intro h
  exact syracuse_phase_unit x (Nat.dvd_iff_mod_eq_zero.mpr h)

/-- Every actual odd-source exponent belongs to the legal progression for
its own next odd label. The displayed integer quotient is its index. -/
theorem syracuseExponent_eq_shortcutIncomingBase_add_two {x : ℕ} (hx : Odd x) :
    let e := syracuseExponent x
    let b := shortcutIncomingBaseExponent (syracuse x)
    b + 2 * ((e-b)/2) = e := by
  let y := syracuse x
  let e := syracuseExponent x
  have he : 0 < e := syracuseExponent_pos_of_odd hx
  have hy := syracuse_mod_three_ne_zero_for_odd_reindex x
  have hmod := congrArg (fun z : ℕ => z % 3) (two_pow_syracuseExponent_mul_syracuse x)
  change ((2 : ℕ)^e * y) % 3 = (3*x+1) % 3 at hmod
  rw [Nat.mul_mod, two_pow_mod_three_for_odd_reindex, show (3*x+1) % 3 = 1 by omega] at hmod
  change shortcutIncomingBaseExponent y + 2 * ((e - shortcutIncomingBaseExponent y) / 2) = e
  by_cases hy₁ : y % 3 = 1
  · have he₂ : e % 2 = 0 := by
      by_contra h
      simp [h, hy₁] at hmod
    simp only [shortcutIncomingBaseExponent, hy₁, ite_true]
    omega
  · have hy₂ : y % 3 = 2 := by
      change y % 3 ≠ 0 at hy
      omega
    have he₂ : e % 2 ≠ 0 := by
      intro h
      simp [h, hy₂] at hmod
    simp only [shortcutIncomingBaseExponent, hy₁, ite_false]
    omega

theorem shortcutIncomingPredecessor_syracuseExponent (x : ℕ) :
    shortcutIncomingPredecessor (syracuse x) (syracuseExponent x) = x := by
  unfold shortcutIncomingPredecessor
  rw [two_pow_syracuseExponent_mul_syracuse]
  omega

/-- Odd sources are in bijection with an actual odd target coprime to three
and an index in the target's legal exponent progression. -/
def shortcutIncomingOddSourceEquiv : {x : ℕ // Odd x} ≃ ({y : ℕ // Odd y ∧ y % 3 ≠ 0} × ℕ) where
  toFun x :=
    (⟨syracuse x.val, syracuse_odd x.val, syracuse_mod_three_ne_zero_for_odd_reindex x.val⟩,
      (syracuseExponent x.val - shortcutIncomingBaseExponent (syracuse x.val)) / 2)
  invFun q :=
    ⟨shortcutIncomingPredecessor q.1.val (shortcutIncomingBaseExponent q.1.val + 2 * q.2),
      (shortcutIncomingPredecessor_odd_hit q.1.property.1 q.1.property.2 q.2).1⟩
  left_inv x := by
    apply Subtype.ext
    change shortcutIncomingPredecessor (syracuse x.val)
      (shortcutIncomingBaseExponent (syracuse x.val) +
        2 * ((syracuseExponent x.val - shortcutIncomingBaseExponent (syracuse x.val)) / 2)) = x.val
    rw [syracuseExponent_eq_shortcutIncomingBase_add_two x.property]
    exact shortcutIncomingPredecessor_syracuseExponent x.val
  right_inv q := by
    let y := q.1.val
    let k := q.2
    let b := shortcutIncomingBaseExponent y
    let x := shortcutIncomingPredecessor y (b + 2*k)
    have hdata : Odd x ∧ syracuse x = y ∧ syracuseExponent x = b + 2*k :=
      shortcutIncomingPredecessor_odd_hit q.1.property.1 q.1.property.2 k
    apply Prod.ext
    · apply Subtype.ext
      exact hdata.2.1
    · change (syracuseExponent x - shortcutIncomingBaseExponent (syracuse x)) / 2 = k
      rw [hdata.2.1, hdata.2.2]
      change (b + 2*k - b) / 2 = k
      omega

@[simp] theorem shortcutIncomingOddSourceEquiv_fst (x : {x : ℕ // Odd x}) :
    (shortcutIncomingOddSourceEquiv x).1.val = syracuse x.val := rfl

@[simp] theorem shortcutIncomingOddSourceEquiv_symm_val
    (y : {y : ℕ // Odd y ∧ y % 3 ≠ 0}) (k : ℕ) :
    (shortcutIncomingOddSourceEquiv.symm (y,k)).val =
      shortcutIncomingPredecessor y.val (shortcutIncomingBaseExponent y.val + 2*k) := rfl

/-- Absolute summability survives exactly on the joint target-exponent domain. -/
theorem shortcutIncomingOddSource_abs_summable_iff (f : ℕ → ℝ) :
    Summable (fun x : {x : ℕ // Odd x} => |f x.val|) ↔
      Summable (fun q : {y : ℕ // Odd y ∧ y % 3 ≠ 0} × ℕ =>
        |f (shortcutIncomingPredecessor q.1.val (shortcutIncomingBaseExponent q.1.val + 2*q.2))|) := by
  exact (shortcutIncomingOddSourceEquiv.symm.summable_iff).symm

/-- An absolutely summable odd-source sum can be grouped by actual odd
targets, with the whole legal incoming progression in the inner sum. -/
theorem tsum_odd_eq_tsum_shortcutIncoming (f : ℕ → ℝ)
    (habs : Summable (fun x : {x : ℕ // Odd x} => |f x.val|)) :
    (∑' x : {x : ℕ // Odd x}, f x.val) =
      ∑' y : {y : ℕ // Odd y ∧ y % 3 ≠ 0}, ∑' k : ℕ,
        f (shortcutIncomingPredecessor y.val (shortcutIncomingBaseExponent y.val + 2*k)) := by
  let g := fun x : {x : ℕ // Odd x} => f x.val
  let e := shortcutIncomingOddSourceEquiv.symm
  have hg : Summable g := Summable.of_norm (by simpa only [g, Real.norm_eq_abs] using habs)
  calc
    _ = ∑' q : {y : ℕ // Odd y ∧ y % 3 ≠ 0} × ℕ, g (e q) := (e.tsum_eq g).symm
    _ = ∑' y : {y : ℕ // Odd y ∧ y % 3 ≠ 0}, ∑' k : ℕ, g (e (y,k)) :=
      (hg.comp_injective e.injective).tsum_prod
    _ = _ := rfl

#print axioms syracuseExponent_eq_shortcutIncomingBase_add_two
#print axioms shortcutIncomingPredecessor_syracuseExponent
#print axioms shortcutIncomingOddSourceEquiv
#print axioms shortcutIncomingOddSourceEquiv_fst
#print axioms shortcutIncomingOddSourceEquiv_symm_val
#print axioms shortcutIncomingOddSource_abs_summable_iff
#print axioms tsum_odd_eq_tsum_shortcutIncoming

end CollatzConjecture
