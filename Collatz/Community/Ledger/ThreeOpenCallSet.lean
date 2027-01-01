import Collatz.Community.Ledger.TriplingNineStackedThreeRankChange

/-! # Three route: only the open call-set of a rank matters

For any rank `W` of the cap/fixed form used by
`TriplingNineStackedThree.agreement_of_rank_change`, and any predicate `Paid` on bottom parents
whose callbacks have certificates at `W` (from `TriplingAgreementBelowWith W P c`), the full
hypothesis `TriplingAgreementBelowWith W P B` is equivalent to the callbacks at the UNPAID bottom
parents `d` with `W d < W B` (`openBelow_iff_below`). This is `below_of_bottomBelow` with paid
bottom parents eliminated in the same strong induction.

Consequence (`transfer_open`): a callback proved at a rank `W'` holds at a rank `W` at every
caller `B` whose open call-set at `W'` is contained in its open call-set at `W`. In particular the
level of a paid class is irrelevant to every other caller: lowering a paid class below the row-224
heights 3-18 (by any factor) adds no open hypothesis to any caller. Only the relative levels of
the open classes change what a callback may use.
-/

namespace CollatzConjecture.ThreeOpenCallSet
open CollatzConjecture.TriplingNineStackedThree

/-- Callbacks at the unpaid bottom parents strictly below `B` at rank `W`. -/
def OpenBelow (W : ℕ → ℕ) (Paid : ℕ → Prop) (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ d, 0 < d → d % 9 = 1 → Bottom d → ¬ Paid d → W d < W B → (P d ↔ P (9 * d - 1))

/-- Paid and nonbottom parents below `B` are recovered from the open ones. -/
theorem below_of_openBelow {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {M : ℕ} (positive : 0 < M)
    (cap : ∀ c, 0 < c → c % 9 = 1 → W c ≤ M * rank c)
    (fixed : ∀ b, 0 < b → b % 9 = 1 → ¬ Bottom b → W b = M * rank b)
    {Paid : ℕ → Prop}
    (cert : ∀ c, 0 < c → c % 9 = 1 → Bottom c → Paid c →
      TriplingAgreementBelowWith W P c → (P c ↔ P (9 * c - 1)))
    {B : ℕ} (openBelow : OpenBelow W Paid P B) : TriplingAgreementBelowWith W P B := by
  have bounded : ∀ k : ℕ, k ≤ W B → ∀ d, 0 < d → d % 9 = 1 → W d < k →
      (P d ↔ P (9 * d - 1)) := by
    intro k
    induction k with
    | zero =>
      intro _ d _ _ lt
      exact (Nat.not_lt_zero (W d) lt).elim
    | succ k ih =>
      intro inside d pd ad hd
      have belowD : TriplingAgreementBelowWith W P d := by
        intro c pc ac lt
        exact ih ((Nat.le_succ k).trans inside) c pc ac (lt.trans_le (Nat.le_of_lt_succ hd))
      by_cases hb : Bottom d
      · by_cases hpaid : Paid d
        · exact cert d pd ad hb hpaid belowD
        · exact openBelow d pd ad hb hpaid (hd.trans_le inside)
      · exact nonbottom_step_W hp positive cap fixed pd ad hb belowD
  exact bounded (W B) le_rfl

/-- **Only the open call-set matters.** -/
theorem openBelow_iff_below {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {M : ℕ} (positive : 0 < M)
    (cap : ∀ c, 0 < c → c % 9 = 1 → W c ≤ M * rank c)
    (fixed : ∀ b, 0 < b → b % 9 = 1 → ¬ Bottom b → W b = M * rank b)
    {Paid : ℕ → Prop}
    (cert : ∀ c, 0 < c → c % 9 = 1 → Bottom c → Paid c →
      TriplingAgreementBelowWith W P c → (P c ↔ P (9 * c - 1)))
    {B : ℕ} : OpenBelow W Paid P B ↔ TriplingAgreementBelowWith W P B :=
  ⟨below_of_openBelow hp positive cap fixed cert,
    fun below d pd ad _ _ lt => below d pd ad lt⟩

/-- **Transfer by open call-sets.** If the open call-set of `B` at `W'` (paid set `Paid'`, with
its certificates at `W'`) is contained in the call-set of `B` at `W`, then a callback proved
from `Below` at `W'` holds from `Below` at `W`. No condition on paid or nonbottom parents. -/
theorem transfer_open {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W W' : ℕ → ℕ} {M' : ℕ} (positive' : 0 < M')
    (cap' : ∀ c, 0 < c → c % 9 = 1 → W' c ≤ M' * rank c)
    (fixed' : ∀ b, 0 < b → b % 9 = 1 → ¬ Bottom b → W' b = M' * rank b)
    {Paid' : ℕ → Prop}
    (cert' : ∀ c, 0 < c → c % 9 = 1 → Bottom c → Paid' c →
      TriplingAgreementBelowWith W' P c → (P c ↔ P (9 * c - 1)))
    {B : ℕ}
    (contained : ∀ d, 0 < d → d % 9 = 1 → Bottom d → ¬ Paid' d → W' d < W' B → W d < W B)
    (proved : TriplingAgreementBelowWith W' P B → (P B ↔ P (9 * B - 1)))
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9 * B - 1) :=
  proved (below_of_openBelow hp positive' cap' fixed' cert'
    (fun d pd ad hb hpaid lt => below d pd ad (contained d pd ad hb hpaid lt)))

#print axioms below_of_openBelow
#print axioms openBelow_iff_below
#print axioms transfer_open

end CollatzConjecture.ThreeOpenCallSet
