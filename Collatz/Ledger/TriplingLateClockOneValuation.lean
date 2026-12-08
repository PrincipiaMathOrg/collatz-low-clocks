import Collatz.Ledger.TriplingRevisedRank

namespace CollatzConjecture

open Function

private theorem lateOneValuationLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n a x : ℕ} (h : shortcutStep^[n] a = x) : P a ↔ P x := by
  subst x
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem lateOneValuationAffine {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (n a u s x v k : ℕ) (hstride : 2 ^ n * u = s) (ha : shortcutStep^[n] a = x)
    (hs : shortcutSlope n a * u = v) : P (a + s * k) ↔ P (x + v * k) := by
  apply lateOneValuationLabel hp
  rw [← hstride, mul_assoc, shortcutIterate_add_pow, ha, ← mul_assoc, hs]

/-- Three affine comparisons join the initial ternary phases on the odd
cofactor progression of the valuation-one late-clock branch. -/
theorem triplingLateClock_ternaryAdjacencyOfResidue95WithPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b p : ℕ} (hodd : Odd p) (hmod : p % 243 = 95)
    (hprice : 1048576 * (1024 * p + 38) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 * p) ↔ P (9 * p) := by
  let k := p / 486
  have hm := Nat.mod_add_div p 243
  rw [hmod] at hm
  have hP : p = 95 + 486 * k := by
    have ho := Nat.odd_iff.mp hodd
    dsimp [k]
    omega
  let c₁ := 16228 + 82944 * k
  let c₂ := 8110 + 41472 * k
  let c₃ := 97318 + 497664 * k
  have hc₃ : c₃ = 1024 * p + 38 := by rw [hP]; dsimp [c₃]; ring
  have hpaid {c : ℕ} (hpos : 0 < c) (hc9 : c % 9 = 1) (hsize : c ≤ c₃) :
      P c ↔ P (9 * c - 1) := by
    apply hbelow c hpos hc9
    exact (hcap c).trans_lt ((Nat.mul_le_mul_left _ hsize).trans_lt (hc₃.symm ▸ hprice))
  have hpay₁ := hpaid (c := c₁) (by dsimp [c₁]; positivity) (by dsimp [c₁]; omega)
    (by dsimp [c₁, c₃]; omega)
  have hpay₂ := hpaid (c := c₂) (by dsimp [c₂]; positivity) (by dsimp [c₂]; omega)
    (by dsimp [c₂, c₃]; omega)
  have hpay₃ := hpaid (c := c₃) (by dsimp [c₃]; positivity) (by dsimp [c₃]; omega) le_rfl
  have hx : P (3 * p) ↔ P (428 + 2187 * k) := by
    rw [show 3 * p = 285 + 1458 * k by rw [hP]; ring]
    exact lateOneValuationAffine hp 1 285 729 1458 428 2187 k (by decide) (by decide) (by decide)
  have hy : P (9 * p) ↔ P (1283 + 6561 * k) := by
    rw [show 9 * p = 855 + 4374 * k by rw [hP]; ring]
    exact lateOneValuationAffine hp 1 855 2187 4374 1283 6561 k (by decide) (by decide) (by decide)
  have hl₁ : P c₁ ↔ P (428 + 2187 * k) :=
    lateOneValuationAffine hp 10 16228 81 82944 428 2187 k (by decide) (by decide) (by decide)
  have hr₁ : P (9 * c₁ - 1) ↔ P (3851 + 19683 * k) := by
    rw [show 9 * c₁ - 1 = 146051 + 746496 * k by dsimp [c₁]; omega]
    exact lateOneValuationAffine hp 10 146051 729 746496 3851 19683 k (by decide) (by decide) (by decide)
  have hl₂ : P c₂ ↔ P (3851 + 19683 * k) :=
    lateOneValuationAffine hp 9 8110 81 41472 3851 19683 k (by decide) (by decide) (by decide)
  have hr₂ : P (9 * c₂ - 1) ↔ P (34643 + 177147 * k) := by
    rw [show 9 * c₂ - 1 = 72989 + 373248 * k by dsimp [c₂]; omega]
    exact lateOneValuationAffine hp 9 72989 729 373248 34643 177147 k (by decide) (by decide) (by decide)
  have hl₃ : P c₃ ↔ P (34643 + 177147 * k) :=
    lateOneValuationAffine hp 11 97318 243 497664 34643 177147 k (by decide) (by decide) (by decide)
  have hr₃ : P (9 * c₃ - 1) ↔ P (1283 + 6561 * k) := by
    rw [show 9 * c₃ - 1 = 875861 + 4478976 * k by dsimp [c₃]; omega]
    exact lateOneValuationAffine hp 11 875861 2187 4478976 1283 6561 k (by decide) (by decide) (by decide)
  calc
    P (3 * p) ↔ P c₁ := hx.trans hl₁.symm
    _ ↔ P (9 * c₁ - 1) := hpay₁
    _ ↔ P c₂ := hr₁.trans hl₂.symm
    _ ↔ P (9 * c₂ - 1) := hpay₂
    _ ↔ P c₃ := hr₂.trans hl₃.symm
    _ ↔ P (9 * c₃ - 1) := hpay₃
    _ ↔ P (9 * p) := hr₃.trans hy.symm

/-- The whole comparison path costs less than `2^31 * p` under the original full cap. -/
theorem triplingLateClock_ternaryAdjacencyOfResidue95 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b p : ℕ} (hodd : Odd p) (hmod : p % 243 = 95) (hprice : 2 ^ 31 * p ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * p) ↔ P (9 * p) := by
  have hmin : 95 ≤ p := by simpa only [hmod] using Nat.mod_le p 243
  have hstrict : 1048576 * (1024 * p + 38) < 2 ^ 31 * p := by omega
  exact triplingLateClock_ternaryAdjacencyOfResidue95WithPrice hp hW.2.1 hodd hmod
    (hstrict.trans_le (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))) hbelow

#print axioms triplingLateClock_ternaryAdjacencyOfResidue95WithPrice
#print axioms triplingLateClock_ternaryAdjacencyOfResidue95

end CollatzConjecture
