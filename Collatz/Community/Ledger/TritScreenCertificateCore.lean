import Mathlib.Tactic

-- 729-trit negative screen, fourth staged slice
-- (lean-49a064f77e0f; TritScreen729Core,
-- TritScreenDepthCore, TritScreenResidueCore landed).
-- Distinct exact V arithmetic and certificate-soundness
-- interfaces with hypotheses explicit.
-- NOT established: signed first-hit/registration certificate
-- over all 729 lifts to depth 23, WalletPoleOpenings contact
-- at 24, strict tariff, cofinal registrations.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.TritScreenCertificateCore

theorem V_factor :
    114241740 = 4 * 28560435 ∧ 114241740 % 5 = 0 ∧
    Nat.gcd 114241740 729 = 3 := by
  norm_num

theorem V_fixed_residues :
    114241740 % 576 = 204 ∧ 114241740 % 1024 = 204 ∧
    114241740 % 2187 = 1608 := by
  norm_num

/-- Ternary tree node count through depth 23 (exact count
    only; this does not evaluate the signed screen). -/
theorem ternary_tree_size :
    (∑ i ∈ Finset.range 24, 3 ^ i) = 141214768240 := by
  norm_num [Finset.sum_range_succ]

/-- Certificate soundness interface: if a certificate
    verifies negativity through depth 23 and contact at 24
    for a lift, and verification is sound, then that lift's
    first contact is exactly 24. Soundness is explicit. -/
theorem certificate_sound {Lift : Type*}
    {firstContact : Lift → ℕ} {verified : Lift → Prop}
    (hsound : ∀ l, verified l →
      (∀ d, d ≤ 23 → firstContact l ≠ d) ∧ firstContact l ≤ 24)
    {l : Lift} (h : verified l) :
    firstContact l = 24 := by
  obtain ⟨hno, hle⟩ := hsound l h
  by_contra hne
  exact hno (firstContact l) (by omega) rfl

/-- All-lifts interface: a sound verified certificate for
    every one of the lifts gives first contact 24 for each,
    as a form only. -/
theorem certificate_all {Lift : Type*}
    {firstContact : Lift → ℕ} {verified : Lift → Prop}
    (hsound : ∀ l, verified l →
      (∀ d, d ≤ 23 → firstContact l ≠ d) ∧ firstContact l ≤ 24)
    (hall : ∀ l, verified l) (l : Lift) :
    firstContact l = 24 :=
  certificate_sound hsound (hall l)

/-- Tariff interface: strict tariff plus cofinal
    registrations give their conjunction only; neither is
    established here. -/
theorem tariff_cofinal_form {tariff cofinal : Prop}
    (h1 : tariff) (h2 : cofinal) :
    tariff ∧ cofinal := ⟨h1, h2⟩

end CollatzConjecture.TritScreenCertificateCore
