import Collatz.Community.Ledger.Row314Exact62FourReadings
import Collatz.Community.Ledger.Row314PaidCrossed

namespace CollatzConjecture.Row314JacobiTwoPort

open Row314SmallerTransfers (Meets)
open Row314CommonRank (parent)
open Row314Exact62FourReadings (four expand_contact contract_contact)
open private split_positive from Collatz.Community.Ledger.Row314Exact62FourReadings
open private compose_meet from Collatz.Community.Ledger.Row314Exact62CouponSwitch

/-- An observed donor endpoint agrees with the source endpoint, or is its
    selected factor-of-three neighbour after adding one. -/
def Fits (positive : Prop) (x y : ℕ) : Prop :=
  x = y ∨ (positive ∧ y + 1 = 3 * (x + 1)) ∨ (¬positive ∧ x + 1 = 3 * (y + 1))

theorem selected_meets {x y : ℕ} (fit : Fits (four (x + 1)) x y) : Meets x y := by
  rcases fit with rfl | ⟨yes, expand⟩ | ⟨no, contract⟩
  · exact ⟨0, 0, rfl⟩
  · obtain ⟨a, w, opening, odd⟩ := split_positive (x + 1) (by omega)
    have chosen := expand_contact a w odd (opening ▸ yes)
    have first : 2 ^ a * w - 1 = x := by omega
    have last : 3 * (2 ^ a * w) - 1 = y := by omega
    rwa [first, last] at chosen
  · obtain ⟨a, w, opening, odd⟩ := split_positive (y + 1) (by omega)
    have triple : x + 1 = 2 ^ a * (3 * w) := by rw [contract,opening]; ring
    have chosen := contract_contact a w odd (triple ▸ no)
    have first : 2 ^ a * (3 * w) - 1 = x := by omega
    have last : 2 ^ a * w - 1 = y := by omega
    rwa [first,last] at chosen

/-- Both rail readings must select the same strictly cheaper donor. -/
def Coupon (W : ℕ → ℕ) (h x y : ℕ) (lower upper : Prop) : Prop :=
  ∃ d, 0 < d ∧ d % 9 = 1 ∧ W d < W (parent h) ∧
    ∃ u v, Fits lower x u ∧ Fits upper y v ∧
      ((Meets u d ∧ Meets v (9 * d - 1)) ∨ (Meets u (9 * d - 1) ∧ Meets v d))

private theorem select_donor {W : ℕ → ℕ} {h x y : ℕ}
    (left : Meets (parent h) x) (right : Meets (9 * parent h - 1) y)
    (choices : ∀ a b : Bool, Coupon W h x y (a = true) (b = true)) :
    ∃ d, 0 < d ∧ d % 9 = 1 ∧ W d < W (parent h) ∧
      ((Meets (parent h) d ∧ Meets (9 * parent h - 1) (9 * d - 1)) ∨
       (Meets (parent h) (9 * d - 1) ∧ Meets (9 * parent h - 1) d)) := by
  classical
  have ticket : Coupon W h x y (four (x + 1)) (four (y + 1)) := by
    simpa using choices (decide (four (x + 1))) (decide (four (y + 1)))
  obtain ⟨d, pos, unit, cheap, u, v, fitU, fitV, routes⟩ := ticket
  have lu := compose_meet left (selected_meets fitU)
  have rv := compose_meet right (selected_meets fitV)
  refine ⟨d, pos, unit, cheap, ?_⟩
  rcases routes with ⟨low, high⟩ | ⟨high, low⟩
  · exact Or.inl ⟨compose_meet lu low, compose_meet rv high⟩
  · exact Or.inr ⟨compose_meet lu high, compose_meet rv low⟩

theorem paid_of_four_choices {W : ℕ → ℕ} {h x y : ℕ}
    (left : Meets (parent h) x) (right : Meets (9 * parent h - 1) y)
    (choices : ∀ a b : Bool, Coupon W h x y (a = true) (b = true)) :
    Row314CommonRank.Paid W h ∨ Row314PaidCrossed.Crossed W h := by
  obtain ⟨d, pos, unit, cheap, straight | crossed⟩ := select_donor left right choices
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨d, pos, unit, cheap, straight⟩)))
  · exact Or.inr ⟨d, pos, unit, cheap, crossed⟩

private theorem labels {P : ℕ → Prop} (inv : ∀ t, P t ↔ P (shortcutStep t))
    {x y : ℕ} (meet : Meets x y) : P x ↔ P y := by
  have path (n x : ℕ) : P x ↔ P (shortcutStep^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
  obtain ⟨i,j,hit⟩ := meet
  exact (path i x).trans (hit ▸ (path j y).symm)

theorem original {W : ℕ → ℕ} {h x y : ℕ} {P : ℕ → Prop}
    (inv : ∀ t, P t ↔ P (shortcutStep t))
    (left : Meets (parent h) x) (right : Meets (9 * parent h - 1) y)
    (choices : ∀ a b : Bool, Coupon W h x y (a = true) (b = true))
    (below : ∀ d, 0 < d → d % 9 = 1 → W d < W (parent h) → (P d ↔ P (9 * d - 1))) :
    P (parent h) ↔ P (9 * parent h - 1) := by
  obtain ⟨d, pos, unit, cheap, routes⟩ := select_donor left right choices
  have paid := below d pos unit cheap
  rcases routes with ⟨low, high⟩ | ⟨high, low⟩
  · exact (labels inv low).trans (paid.trans (labels inv high).symm)
  · exact (labels inv high).trans (paid.symm.trans (labels inv low).symm)

#print axioms selected_meets
#print axioms paid_of_four_choices
#print axioms original
end CollatzConjecture.Row314JacobiTwoPort
