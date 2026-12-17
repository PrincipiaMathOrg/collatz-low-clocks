import Collatz.Community.Ledger.HeightOneWalletBallot
import Collatz.Community.Ledger.OneFamilySparseThreeAffineComparisons
namespace CollatzConjecture.OneFamilySparsePrimitiveBallot
open Function FullHorizonOccupancy HeightOneWalletBallot OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open private label from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

private theorem positive (m y : ℕ) (py : 0 < y) : 0 < shortcutStep^[m] y := by
  induction m generalizing y with
  | zero => exact py
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    simp only [shortcutStep,Nat.even_iff]
    split <;> omega

theorem original_label (B Y C m : ℕ) (pos : 0 < Y) (floor : 196609*256 ≤ B)
    (cap : 196609*Y ≤ C*B) (miss : prefixPass (gate C) m Y = false)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : TriplingAgreementBelowWith V P B) :
    P Y ↔ P 1 := by
  obtain ⟨j,_,cash⟩ := purchased 196609 B Y C m floor cap miss
  exact (label inv j Y).trans (price inv below (positive j Y pos) cash)

private theorem affine_cap (f y z c b d j : ℕ) (at_zero : f*y ≤ c*b) (slope : f*z ≤ c*d) :
    f*(y+z*j) ≤ c*(b+d*j) := by
  simp only [Nat.mul_add,← Nat.mul_assoc]
  exact Nat.add_le_add at_zero (Nat.mul_le_mul_right j slope)

private theorem align18713 (u : ℕ) : 9*(65266843+43046721*u)-23 = 587401564+387420489*u := by omega

theorem original18713 (t m : ℕ) (miss : prefixPass (gate 6) m (587401564+387420489*t) = false)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (22505367443338+14843406974976*t)) : Q P (22505367443338+14843406974976*t) := by
  apply (OneFamilySparseThreeAffineComparisons.original18713 t inv below).mpr
  rw [align18713]
  exact original_label _ _ 6 m (Nat.add_pos_left (by decide) _)
    (le_trans (by decide : 196609*256 ≤ 22505367443338) (Nat.le_add_right _ _))
    (affine_cap 196609 587401564 387420489 6 22505367443338 14843406974976 t (by decide) (by decide)) miss inv below
#print axioms original18713

private theorem align18714 (u : ℕ) : 9*(79615750+43046721*u)-23 = 716541727+387420489*u := by omega

theorem original18714 (t m : ℕ) (miss : prefixPass (gate 6) m (716541727+387420489*t) = false)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (27453169768330+14843406974976*t)) : Q P (27453169768330+14843406974976*t) := by
  apply (OneFamilySparseThreeAffineComparisons.original18714 t inv below).mpr
  rw [align18714]
  exact original_label _ _ 6 m (Nat.add_pos_left (by decide) _)
    (le_trans (by decide : 196609*256 ≤ 27453169768330) (Nat.le_add_right _ _))
    (affine_cap 196609 716541727 387420489 6 27453169768330 14843406974976 t (by decide) (by decide)) miss inv below
#print axioms original18714

private theorem align18715 (u : ℕ) : 81*(75099575+43046721*u)+20 = 6083065595+3486784401*u := by omega

theorem original18715 (t m : ℕ) (miss : prefixPass (gate 35) m (6083065595+3486784401*t) = false)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (34527865765258+19791209299968*t)) : Q P (34527865765258+19791209299968*t) := by
  apply (OneFamilySparseThreeAffineComparisons.original18715 t inv below).mpr
  rw [align18715]
  exact original_label _ _ 35 m (Nat.add_pos_left (by decide) _)
    (le_trans (by decide : 196609*256 ≤ 34527865765258) (Nat.le_add_right _ _))
    (affine_cap 196609 6083065595 3486784401 35 34527865765258 19791209299968 t (by decide) (by decide)) miss inv below
#print axioms original18715

private theorem align18806 (u : ℕ) : 81*(79584832+43046721*u)-19 = 6446371373+3486784401*u := by omega

theorem original18806 (t m : ℕ) (miss : prefixPass (gate 5) m (6446371373+3486784401*t) = false)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (292720100441482+158329674399744*t)) : Q P (292720100441482+158329674399744*t) := by
  apply (OneFamilySparseThreeAffineComparisons.original18806 t inv below).mpr
  rw [align18806]
  exact original_label _ _ 5 m (Nat.add_pos_left (by decide) _)
    (le_trans (by decide : 196609*256 ≤ 292720100441482) (Nat.le_add_right _ _))
    (affine_cap 196609 6446371373 3486784401 5 292720100441482 158329674399744 t (by decide) (by decide)) miss inv below
#print axioms original18806

end CollatzConjecture.OneFamilySparsePrimitiveBallot
