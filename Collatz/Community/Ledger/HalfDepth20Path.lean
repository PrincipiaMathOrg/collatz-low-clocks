import Collatz.Community.Ledger.Tranche66R6CoverData

/-! Half-depth-20 direct path validity (lean-d93aec22b9d2, n-4ce9a27b76).
The length-40 op sequence below composes symbolically to `x ↦ 3x` and is
valid (tranche-66 op semantics, landed `Tranche66R6CoverData`) exactly on
1,458 residues modulo `40310784 = 2^11 * 3^9`, all in the dyadic class
`x ≡ 1989 (mod 2048)`, i.e. exactly `2/27` of that class.
Classification/finite-check hypotheses: none — the count is a kernel
`decide` over the 19,683 lifts of the class, and validity outside the
class is excluded by the integrality condition at step 14.
Connection to Collatz: this patch feeds the s=6 composition / Return
exclusion under Recovery threshold 6, the Period-to-Collatz link after
s ≤ 5, toward `noDivergentOrbit`/`noNontrivialCycle`. Full s=6
composition, Period 6, both row-314 callbacks and ChartAsk remain open;
Collatz is not proved or close. -/

namespace HalfDepth20Path

open CollatzConjecture.Tranche66R6Cover

/-- The half-depth-20 direct path of n-4ce9a27b76. -/
def word : List Op :=
  [Op.D, Op.R 8, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.H, Op.O,
   Op.H, Op.H, Op.H, Op.H, Op.Oi, Op.Oi, Op.Oi, Op.Oi, Op.D, Op.D,
   Op.D, Op.D, Op.D, Op.D, Op.Oi, Op.D, Op.D, Op.Oi, Op.D, Op.D,
   Op.D, Op.Ri 8, Op.O, Op.O, Op.O, Op.H, Op.O, Op.H, Op.H, Op.Oi]

/-- Symbolic composition is `x ↦ 3x`. -/
theorem evalQ_word (x : ℚ) : evalQ word x = 3 * x := by
  simp [word, evalQ, applyQ]
  ring

/-- Validity forces the dyadic class `x ≡ 1989 (mod 2048)`:
at step 14 the state is `(531441 * x + 139) / 2048`, which must be an
integer, and `531441 * x + 139 ≡ 0 (mod 2048)` iff `x ≡ 1989`. -/
theorem valid_imp_class {x : ℕ} (h : ValidQ word (x : ℚ)) :
    x % 2048 = 1989 := by
  have h' : ValidAff word 1 0 (x : ℚ) := by
    have := (ValidQ_iff_ValidAff word 1 0 (x : ℚ)).mp
    apply this
    simpa using h
  simp only [word, ValidAff, opA, opB] at h'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h14, -⟩ := h'
  obtain ⟨k, hk, -⟩ := h14
  have hkk : 531441 * (x : ℚ) + 139 = 2048 * k := by
    have := hk
    norm_num at this ⊢
    linarith [this]
  have hki : 531441 * (x : ℤ) + 139 = 2048 * k := by
    exact_mod_cast hkk
  omega

/-- Kernel count: exactly 1,458 of the 19,683 lifts of the class
`1989 mod 2048` modulo `40310784` are valid. -/
theorem count_class :
    (List.range 19683).countP
      (fun k => validBool word (1989 + 2048 * k)) = 1458 := by
  decide +kernel

/-- Validity is periodic with period `40310784 = 2^11 * 3^9`. -/
theorem invOK_period : invOK 40310784 word 1 0 = true := by
  decide +kernel

theorem valid_add_period (x : ℕ) :
    ValidQ word (((x + 40310784 : ℕ)) : ℚ) ↔ ValidQ word (x : ℚ) := by
  have h := ValidQ_add_period 40310784 word (x : ℤ) invOK_period
  push_cast at h ⊢
  exact h

theorem valid_add_mul_period (x q : ℕ) :
    ValidQ word (((x + q * 40310784 : ℕ)) : ℚ) ↔ ValidQ word (x : ℚ) := by
  induction q with
  | zero => simp
  | succ q ih =>
      have h1 : x + (q + 1) * 40310784 = (x + q * 40310784) + 40310784 := by ring
      rw [h1, valid_add_period]
      exact ih

/-- Exact validity domain: `x` is valid iff its residue mod `40310784`
is a valid lift `1989 + 2048 * k` with `k < 19683`. Together with
`count_class`, exactly 1,458 residues mod `40310784` are valid. -/
theorem valid_iff {x : ℕ} :
    validBool word x = true ↔
      ∃ k < 19683, validBool word (1989 + 2048 * k) = true ∧
        x % 40310784 = 1989 + 2048 * k := by
  have hbool : ∀ y : ℕ, validBool word y = true ↔ ValidQ word (y : ℚ) := by
    intro y
    unfold validBool
    rw [Option.isSome_iff_exists]
    exact (validQ_iff_evalNat word y).symm
  constructor
  · intro hx
    have hv : ValidQ word (x : ℚ) := (hbool x).mp hx
    have hclass : x % 2048 = 1989 := valid_imp_class hv
    set r := x % 40310784 with hr
    have hr2048 : r % 2048 = 1989 := by
      rw [hr, Nat.mod_mod_of_dvd x (by norm_num : 2048 ∣ 40310784)]
      exact hclass
    have hrlt : r < 40310784 := Nat.mod_lt x (by norm_num)
    obtain ⟨k, hk⟩ : ∃ k, r = 1989 + 2048 * k := by
      refine ⟨r / 2048, ?_⟩
      omega
    have hklt : k < 19683 := by omega
    refine ⟨k, hklt, ?_, hk⟩
    rw [hbool]
    have hper := (valid_add_mul_period r (x / 40310784)).mpr
    have hxeq : x = r + (x / 40310784) * 40310784 := by
      rw [hr]; omega
    have hv' : ValidQ word (((r + (x / 40310784) * 40310784 : ℕ)) : ℚ) := by
      rw [← hxeq]; exact hv
    have hvr : ValidQ word (r : ℚ) := (valid_add_mul_period r (x / 40310784)).mp hv'
    rw [hk] at hvr
    exact hvr
  · rintro ⟨k, -, hkvalid, hxmod⟩
    rw [hbool] at hkvalid ⊢
    have hper := (valid_add_mul_period (1989 + 2048 * k) (x / 40310784)).mpr hkvalid
    have hxeq : x = (1989 + 2048 * k) + (x / 40310784) * 40310784 := by
      omega
    rw [hxeq]
    exact hper

end HalfDepth20Path
