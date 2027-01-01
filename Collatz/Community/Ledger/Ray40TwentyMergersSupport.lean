import Collatz.Community.Ledger.Ray40TwentyMergers
import Collatz.Community.Ledger.Row314Ray40SmallOdd

/-! # The 21 ray-40 merger classes give original-wallet support at the fixed odd helper

`Ray40TwentyMergers` gives `Merged (buyer v)` on 21 whole classes and on cofinal exact-depth-8480 families.
Here `buyer v = value Row314Ray40Expanded.caller (1+8v)` (`buyer_eq`), an ordinary merger gives the
comparison `Q P (buyer v)` for every shortcut-invariant `P` (`q_of_merged`), hence `Supports W` at every
budget, and `Row314Ray40SmallOdd.support_iff` moves it to the fixed odd helper
`c = value Row314Ray40SmallOdd.helper (1+8v)` (`supports_of_merged`). In particular
`Supports Row314PrepaidFrontier.old c k` for every `k`, the certificate n-bb90075df1 asks for. -/

namespace CollatzConjecture.Ray40TwentyMergersSupport
open Function
open Ray40IntervalGeometry (buyer terminal)
open OriginalPaidRayResidual (Merged)
open ThreeHeightSixGateCertificates (value)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)

theorem buyer_eq (v : ℕ) : buyer v = value Row314Ray40Expanded.caller (1+8*v) := by
  show 48158230212370+169075682574336*v = _
  dsimp only [value, Row314Ray40Expanded.caller]
  omega

theorem q_of_merged {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (m : Merged B) : P B ↔ P (9*B-1) := by
  obtain ⟨t, ht⟩ := m
  have it (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      exact ih.trans (inv _)
  exact (it t B).trans ((Iff.of_eq (congrArg P ht)).trans (it t (9*B-1)).symm)

theorem supports_of_merged {v : ℕ} (m : Merged (buyer v)) (W : ℕ → ℕ) (k : ℕ) :
    Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k := by
  apply (Row314Ray40SmallOdd.support_iff W k (1+8*v)).mp
  intro P inv _
  have h := q_of_merged inv m
  rw [buyer_eq] at h
  exact h

theorem support_family {N : ℕ}
    (fam : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧ Merged (buyer v)) :
    ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
      ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k := by
  obtain ⟨v, w, hv, hw, ht, m⟩ := fam
  exact ⟨v, w, hv, hw, ht, fun W k => supports_of_merged m W k⟩

theorem support_7_49 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_7_49 N)

theorem support_8_145 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_8_145 N)

theorem support_9_65 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_9_65 N)

theorem support_9_209 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_9_209 N)

theorem support_9_293 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_9_293 N)

theorem support_10_157 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_10_157 N)

theorem support_10_193 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_10_193 N)

theorem support_10_421 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_10_421 N)

theorem support_10_473 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_10_473 N)

theorem support_10_587 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_10_587 N)

theorem support_10_593 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_10_593 N)

theorem support_11_315 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_11_315 N)

theorem support_11_769 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_11_769 N)

theorem support_11_843 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_11_843 N)

theorem support_11_849 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_11_849 N)

theorem support_11_961 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_11_961 N)

theorem support_11_997 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_11_997 N)

theorem support_11_1189 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_11_1189 N)

theorem support_11_1301 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_11_1301 N)

theorem support_11_1753 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_11_1753 N)

theorem support_11_1949 (N : ℕ) : ∃ v w, N ≤ v ∧ w % 2 = 1 ∧ terminal v = 1+4^4240*w ∧
    ∀ W k, Supports W (value Row314Ray40SmallOdd.helper (1+8*v)) k :=
  support_family (Ray40TwentyMergers.cofinal_11_1949 N)

#print axioms supports_of_merged
#print axioms support_7_49
#print axioms support_11_1949
end CollatzConjecture.Ray40TwentyMergersSupport
