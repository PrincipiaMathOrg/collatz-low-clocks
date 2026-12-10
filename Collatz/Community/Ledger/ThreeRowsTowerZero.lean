import Collatz.Community.Ledger.SecondaryComparisonForms
import Collatz.Community.Ledger.OneFamilyChainEndToEnd
import Collatz.Community.Ledger.TriplingNineStackedThree

/-!
The same tower-to-base comparison represents all three physical bottom
callbacks at the original Three rank. The representation is exact at every
height, including the walled heights, and does not require a shell split.
It is a separate coordinate choice from the near-wall tower jump forms.
-/
namespace CollatzConjecture.ThreeRowsTowerZero

open TriplingOneFamilySparseRequests (Q)
open TriplingNineStackedThree (Free Bottom rank)
open Function OneFamilyChainEndToEnd

/-- Physical row 224 has odd part `61+72k` and tower exponent four. -/
theorem row224_iff_zero {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    Q P (244+288*k) ↔ (P (3^4*(61+72*k)-1) ↔ P (61+72*k)) :=
  (SecondaryComparisonForms.Q_of_dyadic hp (n := 2) (by omega) (by ring)).trans iff_comm

/-- Physical row 303 is odd, so its tower exponent is two. -/
theorem row303_iff_zero {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ) :
    Q P (91+144*i) ↔ (P (3^2*(91+144*i)-1) ↔ P (91+144*i)) :=
  (SecondaryComparisonForms.Q_of_dyadic hp (n := 0) (by omega) (by ring)).trans iff_comm

/-- Physical row 314 has odd part `41+144k` and tower exponent three. -/
theorem row314_iff_zero {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    Q P (82+288*k) ↔ (P (3^3*(41+144*k)-1) ↔ P (41+144*k)) :=
  (SecondaryComparisonForms.Q_of_dyadic hp (n := 1) (by omega) (by ring)).trans iff_comm

/-- The exact domain expected by the existing Three-rank convergence theorem. -/
def BottomCallbacks : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ B, 0<B → B%9=1 → Free B → Bottom B → TriplingAgreementBelowWith rank P B → Q P B

/-- The same domain in tower-to-base coordinates, with the same Below. -/
def BottomZero : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ B, 0<B → B%9=1 → Free B → Bottom B → TriplingAgreementBelowWith rank P B →
      ∀ a w, w%2=1 → B=2^a*w → (P (3^(a+2)*w-1) ↔ P w)

theorem bottom_callbacks_iff_zero : BottomCallbacks ↔ BottomZero := by
  constructor
  · intro callbacks P hp B pos nine free bottom below a w odd form
    exact ((SecondaryComparisonForms.Q_of_dyadic hp odd form).mp
      (callbacks P hp B pos nine free bottom below)).symm
  · intro towers P hp B pos nine free bottom below
    obtain ⟨a,w,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
    have parity := Nat.odd_iff.mp odd
    exact (SecondaryComparisonForms.Q_of_dyadic hp parity form).mpr
      (towers P hp B pos nine free bottom below a w parity form).symm

/-- Just the exact tower-to-base questions of the original Three bottom
parents are equivalent to the conjecture. -/
theorem collatz_iff_bottom_zero : (∀ n, 0<n → ReachesOne n) ↔ BottomZero := by
  constructor
  · intro h P hp B _ _ _ _ _ a w odd _
    have power : (3:ℕ)^2≤3^(a+2) := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega)
    have wpos : 0<w := by omega
    let z := 3^(a+2)*w-1
    have zpos : 0<z := by
      have big : 3^(a+2)≤3^(a+2)*w := Nat.le_mul_of_pos_right _ wpos
      norm_num at power
      dsimp [z]
      omega
    obtain ⟨left,hl⟩ := (reachesOne_iff_shortcut z).mp (h z zpos)
    obtain ⟨right,hr⟩ := (reachesOne_iff_shortcut w).mp (h w wpos)
    have pz := label_iterate hp left z
    have pw := label_iterate hp right w
    rw [hl] at pz
    rw [hr] at pw
    exact pz.trans pw.symm
  · intro towers
    apply TriplingNineStackedThree.collatz_of
    exact (bottom_callbacks_iff_zero.mpr towers) ReachesOne
      OneFamilyChainEndToEnd.reachesOne_shortcut_invariant

#print axioms row224_iff_zero
#print axioms row303_iff_zero
#print axioms row314_iff_zero
#print axioms bottom_callbacks_iff_zero
#print axioms collatz_iff_bottom_zero

end CollatzConjecture.ThreeRowsTowerZero
