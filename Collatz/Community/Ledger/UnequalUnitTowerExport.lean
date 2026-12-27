import Collatz.Community.Ledger.NativeTowerCores

/-! # The unequal-unit tower equivalences at both original ranks

Export of `NativeTowerCores.sparse_iff` and `NativeTowerCores.three_iff`
(joaobasso) with every quantifier written out.

For a shortcut-invariant label `P`, each original callback becomes the tower
comparison `P (3^(l+h)*u-1) ↔ P (3^(r+g)*w-1)`, where `2^h*u` and `2^g*w`
are the odd factorizations of the two post-prefix cores. The odd units `u, w`
are prime to three and distinct, and at least one of `h, g` is at most `1`
(sparse row and rows 224, 303) or at most `3` (row 314). The guards are exactly
the original `Funded` guards, with the original `Below` at each rank:

* sparse rank: parent `B = 10+144k`, `0<B`, `S B`, `Residual4 B`,
  `TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B`; cores `9k+1`
  (grade 1) and `243k+17` (grade 2);
* Three rank: `0<B`, `B%9=1`, `Free B`, `Bottom B`,
  `TriplingAgreementBelowWith TriplingNineStackedThree.rank P B`, on
  row 224 (`B = 244+288k`, cores `9k+8`, grade 1, and `243k+206`, grade 2),
  row 303 (`B = 91+144k`, cores `81k+52` and `243k+154`, both grade 1),
  row 314 (`B = 82+288k`, cores `27k+8`, grade 2, and `729k+208`, grade 1).

Each of the two families is equivalent to `∀ n, 0 < n → ReachesOne n`.
-/
namespace CollatzConjecture.UnequalUnitTowerExport
open NativeTowerCores

/-- The tower test of one row at one index, with the odd factorizations
quantified explicitly instead of bundled in `Pair`. -/
def Explicit (P : ℕ → Prop) (r : Row) (k : ℕ) : Prop :=
  Funded P r k → ∀ h g u w : ℕ, u%2=1 → w%2=1 → u%3≠0 → w%3≠0 →
    left r k = 2^h*u → right r k = 2^g*w → u ≠ w →
    (h ≤ shortBound r ∨ g ≤ shortBound r) →
    (P (3^(leftGrade r+h)*u-1) ↔ P (3^(rightGrade r+g)*w-1))

theorem onRows_iff_explicit (choose : Row → Prop) :
    OnRows choose ↔ ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      ∀ r, choose r → ∀ k, Explicit P r k := by
  constructor
  · intro H P hp r sel k f h g u w ou ow _ _ hl hr ne b
    exact H P hp r sel k f ⟨h,g,u,w,ou,ow,hl,hr⟩ ne b
  · intro H P hp r sel k f p ne b
    obtain ⟨u3,w3⟩ := unit_cores p
    exact H P hp r sel k f p.h p.g p.u p.w p.ou p.ow u3 w3 p.hl p.hr ne b

private theorem funded_sparse (P : ℕ → Prop) (k : ℕ) :
    Funded P .sparse k ↔ (0 < 10+144*k ∧ TriplingMersenneSupport.S (10+144*k) ∧
      TriplingFullHorizonResidual.Residual4 (10+144*k) ∧
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10+144*k)) := Iff.rfl

private theorem funded_224 (P : ℕ → Prop) (k : ℕ) :
    Funded P .row224 k ↔ (0 < 244+288*k ∧ (244+288*k)%9=1 ∧
      TriplingNineStackedThree.Free (244+288*k) ∧ TriplingNineStackedThree.Bottom (244+288*k) ∧
      TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244+288*k)) := Iff.rfl

private theorem funded_303 (P : ℕ → Prop) (k : ℕ) :
    Funded P .row303 k ↔ (0 < 91+144*k ∧ (91+144*k)%9=1 ∧
      TriplingNineStackedThree.Free (91+144*k) ∧ TriplingNineStackedThree.Bottom (91+144*k) ∧
      TriplingAgreementBelowWith TriplingNineStackedThree.rank P (91+144*k)) := Iff.rfl

private theorem funded_314 (P : ℕ → Prop) (k : ℕ) :
    Funded P .row314 k ↔ (0 < 82+288*k ∧ (82+288*k)%9=1 ∧
      TriplingNineStackedThree.Free (82+288*k) ∧ TriplingNineStackedThree.Bottom (82+288*k) ∧
      TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82+288*k)) := Iff.rfl

/-- Sparse rank: Collatz is equivalent to the unequal-unit tower comparison on
every funded sparse Residual4 parent `10+144k`, with `min(h,g) ≤ 1`. -/
theorem sparse_tower_equivalence :
    (∀ n, 0 < n → ReachesOne n) ↔
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → ∀ k : ℕ,
      0 < 10+144*k → TriplingMersenneSupport.S (10+144*k) →
      TriplingFullHorizonResidual.Residual4 (10+144*k) →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10+144*k) →
      ∀ h g u w : ℕ, u%2=1 → w%2=1 → u%3≠0 → w%3≠0 →
        9*k+1 = 2^h*u → 243*k+17 = 2^g*w → u ≠ w → (h ≤ 1 ∨ g ≤ 1) →
        (P (3^(1+h)*u-1) ↔ P (3^(2+g)*w-1)) := by
  rw [sparse_iff, onRows_iff_explicit]
  constructor
  · intro H P hp k a b c d
    exact H P hp .sparse rfl k ((funded_sparse P k).mpr ⟨a,b,c,d⟩)
  · intro H P hp r sel k f
    subst sel
    obtain ⟨a,b,c,d⟩ := (funded_sparse P k).mp f
    exact H P hp k a b c d

/-- Three rank: Collatz is equivalent to the unequal-unit tower comparisons on
the three bottom rows 224, 303, 314 under the original Three guard, with
`min(h,g) ≤ 1` on rows 224 and 303 and `min(h,g) ≤ 3` on row 314. -/
theorem three_tower_equivalence :
    (∀ n, 0 < n → ReachesOne n) ↔
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ k : ℕ, 0 < 244+288*k → (244+288*k)%9=1 →
        TriplingNineStackedThree.Free (244+288*k) → TriplingNineStackedThree.Bottom (244+288*k) →
        TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244+288*k) →
        ∀ h g u w : ℕ, u%2=1 → w%2=1 → u%3≠0 → w%3≠0 →
          9*k+8 = 2^h*u → 243*k+206 = 2^g*w → u ≠ w → (h ≤ 1 ∨ g ≤ 1) →
          (P (3^(1+h)*u-1) ↔ P (3^(2+g)*w-1))) ∧
      (∀ k : ℕ, 0 < 91+144*k → (91+144*k)%9=1 →
        TriplingNineStackedThree.Free (91+144*k) → TriplingNineStackedThree.Bottom (91+144*k) →
        TriplingAgreementBelowWith TriplingNineStackedThree.rank P (91+144*k) →
        ∀ h g u w : ℕ, u%2=1 → w%2=1 → u%3≠0 → w%3≠0 →
          81*k+52 = 2^h*u → 243*k+154 = 2^g*w → u ≠ w → (h ≤ 1 ∨ g ≤ 1) →
          (P (3^(1+h)*u-1) ↔ P (3^(1+g)*w-1))) ∧
      (∀ k : ℕ, 0 < 82+288*k → (82+288*k)%9=1 →
        TriplingNineStackedThree.Free (82+288*k) → TriplingNineStackedThree.Bottom (82+288*k) →
        TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82+288*k) →
        ∀ h g u w : ℕ, u%2=1 → w%2=1 → u%3≠0 → w%3≠0 →
          27*k+8 = 2^h*u → 729*k+208 = 2^g*w → u ≠ w → (h ≤ 3 ∨ g ≤ 3) →
          (P (3^(2+h)*u-1) ↔ P (3^(1+g)*w-1))) := by
  rw [three_iff, onRows_iff_explicit]
  constructor
  · intro H P hp
    refine ⟨fun k a b c d e => ?_, fun k a b c d e => ?_, fun k a b c d e => ?_⟩
    · exact H P hp .row224 (by decide) k ((funded_224 P k).mpr ⟨a,b,c,d,e⟩)
    · exact H P hp .row303 (by decide) k ((funded_303 P k).mpr ⟨a,b,c,d,e⟩)
    · exact H P hp .row314 (by decide) k ((funded_314 P k).mpr ⟨a,b,c,d,e⟩)
  · intro H P hp r sel k f
    obtain ⟨h224, h303, h314⟩ := H P hp
    cases r with
    | sparse => exact absurd rfl sel
    | row224 =>
      obtain ⟨a,b,c,d,e⟩ := (funded_224 P k).mp f
      exact h224 k a b c d e
    | row303 =>
      obtain ⟨a,b,c,d,e⟩ := (funded_303 P k).mp f
      exact h303 k a b c d e
    | row314 =>
      obtain ⟨a,b,c,d,e⟩ := (funded_314 P k).mp f
      exact h314 k a b c d e

#print axioms onRows_iff_explicit
#print axioms sparse_tower_equivalence
#print axioms three_tower_equivalence

end CollatzConjecture.UnequalUnitTowerExport
