import Collatz.Community.Ledger.TriplingClockThirteenPhaseTwoBand
import Collatz.Community.Ledger.TriplingInitialInterval38

/-!
# Clock 13, depth at least six: the price of the parent comparison

B = 2^d u, 3^D u = 1 + 2^13 v, v odd, D = d+2 or d+3.
The upper arm 9B − 1 has the ordinary label of B/8 − 1 (phase two) or of
B/4 − 1 (phase three). The lower arm B has the label of u. So a factor-38
interval at any rank R settles the comparison as soon as
38 (B/8 − 1) < R, respectively 38 (B/4 − 1) < R; in particular R ≥ 5B,
respectively R ≥ 10B, suffices. The interval is a hypothesis, so the same
statements serve the landed compatible-weight interval and any amended one.
-/
namespace CollatzConjecture.TriplingClockThirteenParentBudget

private theorem strip {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (e u : ℕ) : P (2^e*u) ↔ P u := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

private theorem eighth (e u : ℕ) : 2^(e+3)*u/8 = 2^e*u := by
  rw [show 2^(e+3)*u = 8*(2^e*u) by ring, Nat.mul_div_cancel_left _ (by decide : 0<8)]

private theorem quarter (e u : ℕ) : 2^(e+2)*u/4 = 2^e*u := by
  rw [show 2^(e+2)*u = 4*(2^e*u) by ring, Nat.mul_div_cancel_left _ (by decide : 0<4)]

/-- Phase two: the upper arm and the site B/8 − 1 carry the same ordinary label. -/
theorem upper_iff_eighth {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d u v : ℕ} (depth : 3 ≤ d) (hu : 0 < u) (hv : Odd v)
    (physical : 3^(d+2)*u = 1 + 2^13*v) :
    P (9*(2^d*u)-1) ↔ P (2^d*u/8-1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e+3 := ⟨d-3, by omega⟩
  have top := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 13)
    (Or.inl rfl : e+3+2 = e+3+2 ∨ e+3+2 = e+3+3) physical
  have phys : 3^(e+5)*u = 1 + 2^13*v := by
    rw [show e+5 = e+3+2 by omega]
    exact physical
  have site := TriplingClockThirteenPhaseTwoBand.triplingClockThirteenFiveDonorLabel hp hu hv phys
  rw [eighth]
  exact top.trans site.symm

/-- Phase three: the upper arm and the site B/4 − 1 carry the same ordinary label. -/
theorem upper_iff_quarter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d u v : ℕ} (depth : 2 ≤ d) (hu : 0 < u) (hv : Odd v)
    (physical : 3^(d+3)*u = 1 + 2^13*v) :
    P (9*(2^d*u)-1) ↔ P (2^d*u/4-1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e+2 := ⟨d-2, by omega⟩
  have top := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 13)
    (Or.inr rfl : e+2+3 = e+2+2 ∨ e+2+3 = e+2+3) physical
  have phys : 3^(e+5)*u = 1 + 2^13*v := by
    rw [show e+5 = e+2+3 by omega]
    exact physical
  have site := TriplingClockThirteenPhaseTwoBand.triplingClockThirteenFiveDonorLabel hp hu hv phys
  rw [quarter]
  exact top.trans site.symm

private theorem eighthPos (e u : ℕ) (hu : 0 < u) : 8*u ≤ 2^(e+3)*u ∧ 8 ≤ 2^(e+3)*u/8*8 ∧
    2^(e+3)*u/8*8 = 2^(e+3)*u := by
  have one : 0 < 2^e := Nat.pow_pos (by decide)
  have q : u ≤ 2^e*u := Nat.le_mul_of_pos_left u one
  have r : 2^(e+3)*u = 8*(2^e*u) := by ring
  rw [eighth, r]
  omega

private theorem quarterPos (e u : ℕ) (hu : 0 < u) (big : 1 ≤ e) : 8*u ≤ 2^(e+2)*u ∧
    8 ≤ 2^(e+2)*u/4*4 ∧ 2^(e+2)*u/4*4 = 2^(e+2)*u := by
  have two : 2 ≤ 2^e := by
    calc 2 = 2^1 := (pow_one 2).symm
      _ ≤ 2^e := Nat.pow_le_pow_right (by decide) big
  have q : 2*u ≤ 2^e*u := Nat.mul_le_mul_right u two
  have r : 2^(e+2)*u = 4*(2^e*u) := by ring
  rw [quarter, r]
  omega

/-- Phase two with exact prices: an interval at rank `R` that reaches the
cofactor and the site B/8 − 1 gives the parent comparison. -/
theorem agreement_of_interval_eighth {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {R d u v : ℕ} (interval : ∀ y, 0 < y → 38*y < R → (P y ↔ P 1))
    (depth : 4 ≤ d) (hu : 0 < u) (hv : Odd v) (physical : 3^(d+2)*u = 1 + 2^13*v)
    (low : 38*u < R) (high : 38*(2^d*u/8-1) < R) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have upper := upper_iff_eighth hp (by omega : 3 ≤ d) hu hv physical
  obtain ⟨e, rfl⟩ : ∃ e, d = e+3 := ⟨d-3, by omega⟩
  obtain ⟨_, pos, _⟩ := eighthPos e u hu
  have sitePos : 0 < 2^(e+3)*u/8-1 := by
    have one : 1 ≤ e := by omega
    have two : 2 ≤ 2^e := by
      calc 2 = 2^1 := (pow_one 2).symm
        _ ≤ 2^e := Nat.pow_le_pow_right (by decide) one
    have q : 2*u ≤ 2^e*u := Nat.mul_le_mul_right u two
    rw [eighth]
    omega
  exact ((strip hp (e+3) u).trans (interval u hu low)).trans
    (upper.trans (interval _ sitePos high)).symm

/-- Phase three with exact prices. -/
theorem agreement_of_interval_quarter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {R d u v : ℕ} (interval : ∀ y, 0 < y → 38*y < R → (P y ↔ P 1))
    (depth : 3 ≤ d) (hu : 0 < u) (hv : Odd v) (physical : 3^(d+3)*u = 1 + 2^13*v)
    (low : 38*u < R) (high : 38*(2^d*u/4-1) < R) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have upper := upper_iff_quarter hp (by omega : 2 ≤ d) hu hv physical
  obtain ⟨e, rfl⟩ : ∃ e, d = e+2 := ⟨d-2, by omega⟩
  obtain ⟨_, pos, _⟩ := quarterPos e u hu (by omega)
  have sitePos : 0 < 2^(e+2)*u/4-1 := by omega
  exact ((strip hp (e+2) u).trans (interval u hu low)).trans
    (upper.trans (interval _ sitePos high)).symm

/-- Phase two: rank five times the parent is enough. -/
theorem agreement_of_interval_five {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {R d u v : ℕ} (interval : ∀ y, 0 < y → 38*y < R → (P y ↔ P 1))
    (depth : 4 ≤ d) (hu : 0 < u) (hv : Odd v) (physical : 3^(d+2)*u = 1 + 2^13*v)
    (price : 5*(2^d*u) ≤ R) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have sizes : 38*u < R ∧ 38*(2^d*u/8-1) < R := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e+3 := ⟨d-3, by omega⟩
    obtain ⟨a, b, c⟩ := eighthPos e u hu
    omega
  exact agreement_of_interval_eighth hp interval depth hu hv physical sizes.1 sizes.2

/-- Phase three: rank ten times the parent is enough. -/
theorem agreement_of_interval_ten {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {R d u v : ℕ} (interval : ∀ y, 0 < y → 38*y < R → (P y ↔ P 1))
    (depth : 3 ≤ d) (hu : 0 < u) (hv : Odd v) (physical : 3^(d+3)*u = 1 + 2^13*v)
    (price : 10*(2^d*u) ≤ R) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have sizes : 38*u < R ∧ 38*(2^d*u/4-1) < R := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e+2 := ⟨d-2, by omega⟩
    obtain ⟨a, b, c⟩ := quarterPos e u hu (by omega)
    omega
  exact agreement_of_interval_quarter hp interval depth hu hv physical sizes.1 sizes.2

/-- Both phases at once, for an interval at any rank. -/
theorem agreement_of_interval {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {R d D u v : ℕ} (interval : ∀ y, 0 < y → 38*y < R → (P y ↔ P 1))
    (depth : 4 ≤ d) (hu : 0 < u) (hv : Odd v) (physical : 3^D*u = 1 + 2^13*v)
    (price : (D = d+2 ∧ 5*(2^d*u) ≤ R) ∨ (D = d+3 ∧ 10*(2^d*u) ≤ R)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  rcases price with ⟨rfl, price⟩ | ⟨rfl, price⟩
  · exact agreement_of_interval_five hp interval depth hu hv physical price
  · exact agreement_of_interval_ten hp interval (by omega) hu hv physical price

/-- The landed interval: a compatible weight with W(B) ≥ 5B in phase two or
W(B) ≥ 10B in phase three closes the clock-13 profile at every depth ≥ 4. -/
theorem agreement_of_parent_weight {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (depth : 4 ≤ d) (hu : 0 < u) (hv : Odd v)
    (physical : 3^D*u = 1 + 2^13*v)
    (price : (D = d+2 ∧ 5*(2^d*u) ≤ W (2^d*u)) ∨ (D = d+3 ∧ 10*(2^d*u) ≤ W (2^d*u)))
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) :=
  agreement_of_interval (R := W (2^d*u)) hp
    (fun _ hy small => TriplingInitialInterval38.initial_interval hp hw below hy small)
    depth hu hv physical price

/-- The exact thresholds for the landed interval. -/
theorem agreement_of_parent_weight_exact {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (depth : 6 ≤ d) (hu : 0 < u) (hv : Odd v)
    (physical : 3^D*u = 1 + 2^13*v)
    (price : (D = d+2 ∧ 38*(2^d*u/8-1) < W (2^d*u)) ∨
      (D = d+3 ∧ 38*(2^d*u/4-1) < W (2^d*u)))
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have rank := (extendedTriplingWeight_ge (2^d*u)).trans (hw.1 _)
  have low : 38*u < W (2^d*u) := by
    have big : 64 ≤ 2^d := by
      calc 64 = 2^6 := by norm_num
        _ ≤ 2^d := Nat.pow_le_pow_right (by decide) depth
    have q : 64*u ≤ 2^d*u := Nat.mul_le_mul_right u big
    omega
  have interval : ∀ y, 0 < y → 38*y < W (2^d*u) → (P y ↔ P 1) :=
    fun _ hy small => TriplingInitialInterval38.initial_interval hp hw below hy small
  rcases price with ⟨rfl, price⟩ | ⟨rfl, price⟩
  · exact agreement_of_interval_eighth hp interval (by omega) hu hv physical low price
  · exact agreement_of_interval_quarter hp interval (by omega) hu hv physical low price

#print axioms upper_iff_eighth
#print axioms upper_iff_quarter
#print axioms agreement_of_interval
#print axioms agreement_of_parent_weight
#print axioms agreement_of_parent_weight_exact
end CollatzConjecture.TriplingClockThirteenParentBudget
