import Collatz.Community.Ledger.ContactInvariant

/-!
# Finite-box alpha-escape reduction

Formalizes the reduction of findings note n-08bdba628b, using
the invariant characterization `ContactInvariant`. A key is
`(t % 2, A, t' % 2, A')` with doubled invariants
`A = 2o - t`. If every box key (`|A|, |A'| ≤ A₀`) is realized by
a Shield donor `C = 424 mod 576` with `C ≤ M` (certificate data,
explicit hypothesis; table values such as `M(12)`, `M(20)` enter
only this way), then any buyer `B > M` whose target key lies in
the box has a donor `C < B` with `K(C) = target(B)`, hence
both-contact-ever. Contrapositively, an uncovered `B > M` must
escape the box in alpha.
-/

namespace CollatzConjecture.AlphaEscapeReduction

open CollatzConjecture.ContactInvariant

/-- Key of a donor/buyer: parities and doubled alphas of both arms. -/
abbrev Key := ℕ × ℤ × ℕ × ℤ

/-- Key of `x` given reaching times `t, t'` for `x, 9x-1`. -/
def keyOf (x t t' : ℕ) : Key :=
  (t % 2, alpha2 x t, t' % 2, alpha2 (9 * x - 1) t')

/-- Target key of buyer `B`: donor alphas shifted by `-4`
(doubled `-2`). -/
def targetOf (B t t' : ℕ) : Key :=
  (t % 2, alpha2 B t - 4, t' % 2, alpha2 (9 * B - 1) t' - 4)

/-- Box of keys with `|A|, |A'| ≤ A₀`. -/
def InBox (A₀ : ℤ) (k : Key) : Prop :=
  |k.2.1| ≤ A₀ ∧ |k.2.2.2| ≤ A₀

/-- Shield donor congruence. -/
def IsShieldDonor (C : ℕ) : Prop := C % 576 = 424 % 576

/-- Reduction: certificate that every box key is realized by a
Shield donor `C ≤ M` (with reaching times) implies every buyer
`B > M` with target in box has a donor `C < B` matching its
target, hence both-contact-ever (given reaching hypotheses). -/
theorem box_reduction {A₀ : ℤ} {M B tB tB' : ℕ}
    (hcert : ∀ k : Key, InBox A₀ k →
      ∃ C tC tC' : ℕ, IsShieldDonor C ∧ C ≤ M ∧
        T^[tC] C = 1 ∧ T^[tC'] (9 * C - 1) = 1 ∧
        keyOf C tC tC' = k)
    (hB : M < B)
    (hreachB : T^[tB] B = 1) (hreachB' : T^[tB'] (9 * B - 1) = 1)
    (hbox : InBox A₀ (targetOf B tB tB')) :
    ∃ C tC tC' : ℕ, IsShieldDonor C ∧ C < B ∧
      keyOf C tC tC' = targetOf B tB tB' ∧
      (∃ L, Contact C B L) ∧
      ∃ L, Contact (9 * C - 1) (9 * B - 1) L := by
  obtain ⟨C, tC, tC', hshield, hCM, hreachC, hreachC', hkey⟩ :=
    hcert (targetOf B tB tB') hbox
  refine ⟨C, tC, tC', hshield, by omega, hkey, ?_⟩
  have hboth := (both_contact_ever_iff hreachC hreachB hreachC' hreachB').mpr
  apply hboth
  unfold keyOf targetOf at hkey
  exact hkey

/-- Alpha escape: if `B > M` has no matching Shield donor
`C < B` (with reaching times), then its target key is outside
the box: `|A(B) - 4| > A₀` or `|A(9B-1) - 4| > A₀`. -/
theorem alpha_escape {A₀ : ℤ} {M B tB tB' : ℕ}
    (hcert : ∀ k : Key, InBox A₀ k →
      ∃ C tC tC' : ℕ, IsShieldDonor C ∧ C ≤ M ∧
        T^[tC] C = 1 ∧ T^[tC'] (9 * C - 1) = 1 ∧
        keyOf C tC tC' = k)
    (hB : M < B)
    (hreachB : T^[tB] B = 1) (hreachB' : T^[tB'] (9 * B - 1) = 1)
    (hnone : ∀ C tC tC' : ℕ, IsShieldDonor C → C < B →
      keyOf C tC tC' ≠ targetOf B tB tB') :
    A₀ < |alpha2 B tB - 4| ∨ A₀ < |alpha2 (9 * B - 1) tB' - 4| := by
  by_contra h
  push_neg at h
  obtain ⟨C, tC, tC', hshield, hCB, hkey, -⟩ :=
    box_reduction hcert hB hreachB hreachB' ⟨h.1, h.2⟩
  exact hnone C tC tC' hshield hCB hkey

/-- Parity constraint: doubled alpha has the parity of `t`:
`A ≡ t (mod 2)`, so key parity is determined by alpha parity.
Hence box keys with `|A|, |A'| ≤ A₀` number at most
`(2A₀+1)^2` alpha pairs (times the determined parities). -/
theorem alpha2_parity (x t : ℕ) :
    alpha2 x t % 2 = (t : ℤ) % 2 ∨ alpha2 x t % 2 = -((t : ℤ) % 2) := by
  unfold alpha2
  omega

/-- Count of alpha values in `[-A₀, A₀]` is `2A₀+1` for `A₀ ≥ 0`,
so alpha pairs in the box number `(2A₀+1)^2`. -/
theorem box_alpha_count {A₀ : ℕ} :
    (Finset.Icc (-(A₀ : ℤ)) A₀).card = 2 * A₀ + 1 := by
  rw [Int.card_Icc]
  omega

theorem box_pair_count {A₀ : ℕ} :
    ((Finset.Icc (-(A₀ : ℤ)) A₀) ×ˢ
      (Finset.Icc (-(A₀ : ℤ)) A₀)).card = (2 * A₀ + 1) ^ 2 := by
  rw [Finset.card_product, box_alpha_count]
  ring

end CollatzConjecture.AlphaEscapeReduction
