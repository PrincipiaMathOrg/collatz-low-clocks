import Mathlib

/-!
Shield tree/lift recurrence and intercept merge criterion
(lean-0906d98fb6c4, n-124644f39b).

Abstract affine stage.  At level `L` the donor/buyer states are
affine in the class parameter `a`:
`x(a) = f + coeffX * a`, `y(a) = g + coeffY * a` over `ℚ`, with
`coeffX = 9 * odd(k) * 3^op / 2^L` and
`coeffY = 9 * odd(s) * 3^oq / 2^L` (upper arm: `81` in place of
`9`).  Then:

* lift increments: `x(a + 2^L) = x(a) + 9 * odd(k) * 3^op`, and
  the three analogues, all odd, so the lift flips all four
  parities simultaneously;
* if `odd(s) = odd(k) * 3^d` and `op = oq + d` then
  `coeffX = coeffY`, so merge `x(a) = y(a)` holds iff the
  intercepts agree, `f = g`, independently of `a`;
* hence a merge persists to every lift `a + t * 2^L` and under
  any common deterministic step applied to both states.

The concrete `T`-word realization of the affine forms, the tree
enumeration, and the absorption analysis of n-124644f39b are NOT
formalized here.
-/

namespace Collatz.Community.Ledger.ShieldLiftMerge

/-- Affine state in the class parameter `a`. -/
def affine (intercept coeff : ℚ) (a : ℕ) : ℚ :=
  intercept + coeff * a

theorem affine_lift (intercept coeff : ℚ) (a L : ℕ) :
    affine intercept coeff (a + 2 ^ L)
      = affine intercept coeff a + coeff * 2 ^ L := by
  unfold affine
  push_cast
  ring

/-- Donor lift increment `9 * odd(k) * 3^op`. -/
theorem lift_increment_nine (intercept : ℚ) (ok op a L : ℕ) :
    affine intercept (9 * (ok : ℚ) * 3 ^ op / 2 ^ L) (a + 2 ^ L)
      = affine intercept (9 * (ok : ℚ) * 3 ^ op / 2 ^ L) a
        + 9 * ok * 3 ^ op := by
  rw [affine_lift]
  congr 1
  exact div_mul_cancel₀ _ (pow_ne_zero L (by norm_num))

/-- Upper-arm lift increment `81 * odd(k) * 3^orr`. -/
theorem lift_increment_eightyone (intercept : ℚ) (ok orr a L : ℕ) :
    affine intercept (81 * (ok : ℚ) * 3 ^ orr / 2 ^ L) (a + 2 ^ L)
      = affine intercept (81 * (ok : ℚ) * 3 ^ orr / 2 ^ L) a
        + 81 * ok * 3 ^ orr := by
  rw [affine_lift]
  congr 1
  exact div_mul_cancel₀ _ (pow_ne_zero L (by norm_num))

/-- All four lift increments are odd when the odd parts are odd,
so the lift flips every parity simultaneously. -/
theorem lift_increment_odd {c o e : ℕ} (hc : Odd c) (ho : Odd o) :
    Odd (c * o * 3 ^ e) := by
  exact (hc.mul ho).mul (Odd.pow ⟨1, by ring⟩)

theorem nine_odd : Odd (9 : ℕ) := ⟨4, by ring⟩

theorem eightyone_odd : Odd (81 : ℕ) := ⟨40, by ring⟩

/-- Coefficient equality from the odd-part ratio
`odd(s) = odd(k) * 3^d` and odd-count difference `op = oq + d`. -/
theorem coeff_eq_of_oddpart_ratio {ok os op oq d L : ℕ}
    (hos : os = ok * 3 ^ d) (hop : op = oq + d) :
    (9 * (ok : ℚ) * 3 ^ op) / 2 ^ L = (9 * (os : ℚ) * 3 ^ oq) / 2 ^ L := by
  rw [hos, hop, pow_add]
  push_cast
  ring

theorem coeff_eq_of_oddpart_ratio_upper {ok os orr ou d L : ℕ}
    (hos : os = ok * 3 ^ d) (horr : orr = ou + d) :
    (81 * (ok : ℚ) * 3 ^ orr) / 2 ^ L = (81 * (os : ℚ) * 3 ^ ou) / 2 ^ L := by
  rw [hos, horr, pow_add]
  push_cast
  ring

/-- Merge criterion: with equal coefficients, merge at any class
parameter `a` is equivalent to intercept equality. -/
theorem merge_iff_intercept_eq {f g coeff : ℚ} (a : ℕ) :
    affine f coeff a = affine g coeff a ↔ f = g := by
  unfold affine
  constructor
  · intro h
    linarith
  · intro h
    rw [h]

/-- Merge criterion in donor/buyer form: when `op = oq + d` and
`odd(s) = odd(k) * 3^d`, merge iff intercepts agree. -/
theorem merge_iff_of_oddpart_ratio {f g : ℚ} {ok os op oq d L a : ℕ}
    (hos : os = ok * 3 ^ d) (hop : op = oq + d) :
    affine f ((9 * (ok : ℚ) * 3 ^ op) / 2 ^ L) a
        = affine g ((9 * (os : ℚ) * 3 ^ oq) / 2 ^ L) a
      ↔ f = g := by
  rw [coeff_eq_of_oddpart_ratio hos hop]
  exact merge_iff_intercept_eq a

/-- Persistence to lifts: a merge at `a` persists at every lift
`a + t * 2^L` when the coefficients agree. -/
theorem merge_persists_lift {f g coeff : ℚ} {a : ℕ}
    (h : affine f coeff a = affine g coeff a) (t L : ℕ) :
    affine f coeff (a + t * 2 ^ L) = affine g coeff (a + t * 2 ^ L) := by
  have hfg : f = g := (merge_iff_intercept_eq a).mp h
  rw [hfg]

/-- Persistence under a common deterministic step: equal states
stay equal after applying the same step function, any number of
times.  This is the flag-persistence step of the tree recurrence
once the two states and odd-count difference agree. -/
theorem merge_persists_step {α : Type*} (step : α → α) {x y : α}
    (h : x = y) (n : ℕ) : step^[n] x = step^[n] y := by
  rw [h]

/-- Odd-count difference persistence: if both counts increase by
the same amount under a common step, their difference is
unchanged. -/
theorem oddcount_diff_persists {op oq c : ℕ} (h : oq ≤ op) :
    (op + c) - (oq + c) = op - oq := by
  omega

end Collatz.Community.Ledger.ShieldLiftMerge
