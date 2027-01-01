import Mathlib.Tactic

-- 33-clock helper, further staged slice (lean-6f6bd21e0c65;
-- Helper33ClockCore, Helper33RelationCore, Helper33GcdCore and
-- Helper33TariffCore already landed).
-- Distinct exact coprimality / residue / injectivity arithmetic.
-- NOT established: no Shield / no Mark for the actual helper,
-- CarrySix gcd sweep, Safe join replay, cost identification.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.Helper33CoprimeCore

def buyerParam (w : ℕ) : ℕ := 18225 + 65536 * w
def helperParam (w : ℕ) : ℕ := 2278 + 8192 * w

theorem buyer_helper_gcd (w : ℕ) :
    Nat.gcd (buyerParam w) (helperParam w) = 1 := by
  have h : buyerParam w = 1 + helperParam w * 8 := by
    unfold buyerParam helperParam; ring
  rw [h]
  exact (Nat.coprime_add_mul_left_left 1 (helperParam w) 8).mpr
    (Nat.coprime_one_left _)

theorem buyer_mod_eight (w : ℕ) : buyerParam w % 8 = 1 := by
  unfold buyerParam; omega

theorem helper_mod_eight (w : ℕ) : helperParam w % 8 = 6 := by
  unfold helperParam; omega

theorem buyer_injective : Function.Injective buyerParam := by
  intro a b hab
  unfold buyerParam at hab
  omega

theorem helper_injective : Function.Injective helperParam := by
  intro a b hab
  unfold helperParam at hab
  omega

theorem clock33_residues :
    18225 % 33 = 9 ∧ 65536 % 33 = 31 ∧
    2278 % 33 = 1 ∧ 8192 % 33 = 8 := by
  norm_num

theorem buyer_sub_helper (w : ℕ) :
    buyerParam w - helperParam w = 15947 + 57344 * w := by
  unfold buyerParam helperParam
  omega

end CollatzConjecture.Helper33CoprimeCore
