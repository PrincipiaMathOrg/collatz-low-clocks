import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsCertificateAssembly
import Collatz.Community.Ledger.ShortcutBasics

/-!
# B17 slope tests: concrete arm sequences

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the definitions in n-7ec91daf1c.  This identifies the
abstract exponent/value sequences of
`B17SlopeTestsCertificateAssembly` with the concrete forward
shortcut orbit: for arm exponent `e = 5` or `e = 7`,

* `K j = e + o_j`, where `o_j` is the odd count of the first
  `j` shortcut steps from the arm start, and
* `A j = a_j`, the `j`-th shortcut iterate.

Through `j ≤ 48` this gives `5 ≤ K j ≤ 55` unconditionally,
discharging the exponent-range hypothesis of the representative
assembly.  Also: the residue evolution mod 3, the slope
recurrence (`× 3/2` on an odd step, `× 1/2` on an even step),
the depth-one child arithmetic (`a % 3 = 2` gives an odd `u`
with `3u + 1 = 2a`), the cleared-denominator certificate test
for the concrete arm, the earliest-certificate classification,
and the representative-ratio pass for the concrete arm under
the explicit factor bounds.

Remaining open: identification with the actual pruned
backward-tree traversal (visit/prune rules, representative
ratio bound `R/L` for the concrete arms) and the full
certificate iff.
-/

namespace B17SlopeTests

open CollatzConjecture

/-- Arm 1 start at parameter `r` (n-7ec91daf1c). -/
def arm1Start (r : ℕ) : ℕ :=
  1442098 + 4478976 * r

/-- Arm 2 start at parameter `r` (n-08b6c0ba28 §1). -/
def arm2Start (r : ℕ) : ℕ :=
  9 * arm1Start r - 1

/-- Forward value `a_j` of the arm starting at `a`. -/
def fwd (a j : ℕ) : ℕ :=
  shortcutStep^[j] a

/-- Exponent `K j = e + o_j` along the arm starting at `a`. -/
def expOf (e a j : ℕ) : ℕ :=
  e + shortcutOddCount j a

theorem fwd_zero (a : ℕ) : fwd a 0 = a := rfl

theorem fwd_succ (a j : ℕ) :
    fwd a (j + 1) = shortcutStep (fwd a j) := by
  unfold fwd
  rw [Function.iterate_succ_apply']

theorem expOf_zero (e a : ℕ) : expOf e a 0 = e := by
  have h : shortcutOddCount 0 a = 0 := rfl
  unfold expOf
  rw [h, Nat.add_zero]

theorem oddCount_le (j a : ℕ) : shortcutOddCount j a ≤ j := by
  induction j with
  | zero =>
    have h : shortcutOddCount 0 a = 0 := rfl
    omega
  | succ j ih =>
    rw [shortcutOddCount_succ_last]
    have h : shortcutStep^[j] a % 2 ≤ 1 := by omega
    omega

/-- Through `j ≤ 48`, both arms (`e = 5` or `e = 7`) have
exponent in `[5, 55]`, as the representative assembly needs. -/
theorem expOf_bounds {e a j : ℕ} (he : e = 5 ∨ e = 7)
    (hj : j ≤ 48) : 5 ≤ expOf e a j ∧ expOf e a j ≤ 55 := by
  unfold expOf
  have h := oddCount_le j a
  rcases he with rfl | rfl <;> omega

theorem expOf_succ (e a j : ℕ) :
    expOf e a (j + 1) = expOf e a j + fwd a j % 2 := by
  unfold expOf fwd
  rw [shortcutOddCount_succ_last]
  omega

/-- Residue evolution: an odd step lands at residue `2` mod 3. -/
theorem fwd_succ_mod_three_of_odd {a j : ℕ}
    (h : fwd a j % 2 = 1) : fwd a (j + 1) % 3 = 2 := by
  rw [fwd_succ]
  have h2 := two_mul_shortcutStep_of_mod_two_eq_one h
  omega

/-- Residue evolution: an even step doubles the residue mod 3. -/
theorem fwd_succ_mod_three_of_even {a j : ℕ}
    (h : fwd a j % 2 = 0) :
    fwd a (j + 1) % 3 = (2 * (fwd a j % 3)) % 3 := by
  rw [fwd_succ]
  have h2 := two_mul_shortcutStep_of_mod_two_eq_zero h
  omega

/-- Slope recurrence on an odd step: `L` multiplies by `3/2`. -/
theorem slope_succ_of_odd {e a j : ℕ} (h : fwd a j % 2 = 1) :
    slope (expOf e a (j + 1)) (j + 1) =
      3 / 2 * slope (expOf e a j) j := by
  rw [expOf_succ, h]
  unfold slope
  rw [pow_succ, show j + 1 + 19 = (j + 19) + 1 by omega, pow_succ]
  field_simp

/-- Slope recurrence on an even step: `L` multiplies by `1/2`. -/
theorem slope_succ_of_even {e a j : ℕ} (h : fwd a j % 2 = 0) :
    slope (expOf e a (j + 1)) (j + 1) =
      1 / 2 * slope (expOf e a j) j := by
  rw [expOf_succ, h, Nat.add_zero]
  unfold slope
  rw [show j + 1 + 19 = (j + 19) + 1 by omega, pow_succ]
  field_simp

/-- Depth-one child arithmetic: residue `2` mod 3 gives an odd
child `u = (2a - 1) / 3` with `3u + 1 = 2a`. -/
theorem child_of_mod_three_eq_two {a : ℕ} (h : a % 3 = 2) :
    ∃ u : ℕ, Odd u ∧ 3 * u + 1 = 2 * a ∧ u = (2 * a - 1) / 3 := by
  obtain ⟨q, hq⟩ : ∃ q, a = 3 * q + 2 := ⟨a / 3, by omega⟩
  subst hq
  exact ⟨2 * q + 1, ⟨q, rfl⟩, by ring, by omega⟩

/-- The concrete-arm certificate test, denominators cleared:
some `j ≤ J` passes the root test or the child test. -/
theorem certThrough_concrete_iff_nat (e a J : ℕ) :
    CertThrough (expOf e a) (fwd a) J ↔
      ∃ j ≤ J,
        393218 * 3 ^ (expOf e a j) < 4 * 2 ^ (j + 19) ∨
          (fwd a j % 3 = 2 ∧
            393218 * 3 ^ (expOf e a j) < 6 * 2 ^ (j + 19)) :=
  certThrough_iff_nat (expOf e a) (fwd a) J

/-- Earliest concrete certificate: before it, every clock is a
no-hit clock, classified by `not_hit_cases`. -/
theorem exists_earliest_concrete (e a J : ℕ)
    (h : CertThrough (expOf e a) (fwd a) J) :
    ∃ j ≤ J, HitAt (expOf e a) (fwd a) j ∧
      ∀ i < j,
        (4 < slope (expOf e a i) i ∧
            slope (expOf e a i) i < 6 ∧ fwd a i % 3 ≠ 2) ∨
          6 < slope (expOf e a i) i := by
  obtain ⟨j, hjJ, hj, hbefore⟩ :=
    exists_earliest_cert (expOf e a) (fwd a) J h
  refine ⟨j, hjJ, hj, fun i hi => ?_⟩
  exact not_hit_cases (expOf e a i) i (fwd a i) (hbefore i hi)

/-- Representative pass for the concrete arm: a slope
certificate through `J ≤ 48` on either arm, with representative
ratios obeying both factor bounds, yields a representative
certificate whose ratio is `< 3.902 < 4`.  The exponent range
is discharged by `expOf_bounds`. -/
theorem exists_repCert_concrete {e a J : ℕ} (r : ℕ → ℚ)
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hr_root : ∀ j ≤ J,
      r j ≤ slope (expOf e a j) j * repFactor)
    (hr_child : ∀ j ≤ J,
      r j ≤ (2 * slope (expOf e a j) j / 3) * repFactor)
    (h : CertThrough (expOf e a) (fwd a) J) :
    RepCertThrough (expOf e a) (fwd a) r J ∧
      ∃ j ≤ J, r j < 3902 / 1000 :=
  exists_repCert_ratio_lt (expOf e a) (fwd a) r J hJ
    (fun _j hj => expOf_bounds he (le_trans hj hJ))
    hr_root hr_child h

end B17SlopeTests

#print axioms B17SlopeTests.expOf_bounds
#print axioms B17SlopeTests.expOf_succ
#print axioms B17SlopeTests.fwd_succ_mod_three_of_odd
#print axioms B17SlopeTests.fwd_succ_mod_three_of_even
#print axioms B17SlopeTests.slope_succ_of_odd
#print axioms B17SlopeTests.slope_succ_of_even
#print axioms B17SlopeTests.child_of_mod_three_eq_two
#print axioms B17SlopeTests.certThrough_concrete_iff_nat
#print axioms B17SlopeTests.exists_earliest_concrete
#print axioms B17SlopeTests.exists_repCert_concrete
