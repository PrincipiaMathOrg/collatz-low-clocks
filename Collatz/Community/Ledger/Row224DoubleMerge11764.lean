import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.Row224InsertedLevels

/-! # A Row 224 double-merge subfamily: `b = 11764 + 1179648 k` paid by `c = 1396 + 139968 k`

For every `k`, with `b k = 11764 + 1179648 k` (so `b ≡ 244 (mod 576)`, share `1/2048` of the row)
and `c k = 1396 + 139968 k` (`c ≡ 1 (mod 9)`, `c < b`, slope ratio `243/2048`):

* `low_merge`:  `T^14 (b k) = T^3 (c k) = 524 + 52488 k`;
* `high_merge`: `T^11 (9 b k − 1) = 9 c k − 1 = 12563 + 1259712 k`;
* `helper_small`: `0 < c k`, `c k % 9 = 1`, `c k < b k`;
* `of_helper`: for shortcut-invariant `P`, `Q P (c k) → Q P (b k)`;
* `pay`: for every rank `W` with `W (c k) < W (b k)`,
  `TriplingAgreementBelowWith W P (b k) → Q P (b k)`.
-/

namespace CollatzConjecture.Row224DoubleMerge11764
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeLowPairRank (Q)
open private endpoints_labels endpoint_value upper_value from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates

def caller : Form := ⟨11764, 1179648⟩
def helper : Form := ⟨1396, 139968⟩

def b (k : ℕ) : ℕ := 11764 + 1179648 * k
def c (k : ℕ) : ℕ := 1396 + 139968 * k

private theorem e_low_b : endpoint caller 14 = ⟨524, 52488⟩ := by decide +kernel
private theorem e_low_c : endpoint helper 3 = ⟨524, 52488⟩ := by decide +kernel
private theorem e_high : endpoint (upper caller) 11 = upper helper := by decide +kernel

theorem row (k : ℕ) : b k % 576 = 244 := by unfold b; omega

/-- `T^14 b = T^3 c = 524 + 52488 k`. -/
theorem low_merge (k : ℕ) :
    shortcutStep^[14] (b k) = 524 + 52488 * k ∧ shortcutStep^[3] (c k) = 524 + 52488 * k := by
  constructor
  · change shortcutStep^[14] (value caller k) = _
    rw [endpoint_value _ _ _ (by decide), e_low_b]; rfl
  · change shortcutStep^[3] (value helper k) = _
    rw [endpoint_value _ _ _ (by decide), e_low_c]; rfl

/-- `T^11 (9b − 1) = 9c − 1 = 12563 + 1259712 k`. -/
theorem high_merge (k : ℕ) :
    shortcutStep^[11] (9 * b k - 1) = 9 * c k - 1 ∧ 9 * c k - 1 = 12563 + 1259712 * k := by
  constructor
  · change shortcutStep^[11] (9 * value caller k - 1) = 9 * value helper k - 1
    rw [← upper_value caller k (by decide), endpoint_value _ _ _ (by decide), e_high,
      upper_value helper k (by decide)]
  · unfold c; omega

theorem helper_small (k : ℕ) : 0 < c k ∧ c k % 9 = 1 ∧ c k < b k := by
  unfold b c; refine ⟨by omega, by omega, by omega⟩

/-- The helper's agreement transfers to the caller along the two merges. -/
theorem of_helper {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hc : Q P (c k)) : Q P (b k) := by
  have hc' : P (value helper k) ↔ P (9 * value helper k - 1) := hc
  change P (value caller k) ↔ P (9 * value caller k - 1)
  have lb := (endpoints_labels inv (f := caller) (j := 14) (k := k) (by decide) (by decide)).1
  have lc := (endpoints_labels inv (f := helper) (j := 3) (k := k) (by decide) (by decide)).1
  have hb := (endpoints_labels inv (f := caller) (j := 11) (k := k) (by decide) (by decide)).2
  rw [e_low_b] at lb
  rw [e_low_c] at lc
  rw [e_high, upper_value helper k (by decide)] at hb
  exact lb.trans (lc.symm.trans (hc'.trans hb.symm))

/-- Any rank that prices the helper below the caller pays the whole family. -/
theorem pay {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (cheap : W (c k) < W (b k)) (below : TriplingAgreementBelowWith W P (b k)) :
    Q P (b k) := by
  obtain ⟨pos, mod, -⟩ := helper_small k
  exact of_helper inv k (below _ pos mod cheap)

#print axioms low_merge
#print axioms high_merge
#print axioms helper_small
#print axioms of_helper
#print axioms pay

end CollatzConjecture.Row224DoubleMerge11764
