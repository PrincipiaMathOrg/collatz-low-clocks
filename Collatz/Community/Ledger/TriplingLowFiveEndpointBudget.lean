import Collatz.Ledger.BasinDensityBridge

/-! The bought low-five helper supplies an endpoint equality. Its remaining
lower endpoint must still be joined to the old lower arm. Direct use of
the bounded-cover local-label prefix there asks for the original gate. -/

namespace CollatzConjecture.TriplingLowFiveEndpointBudget
open Function

theorem invariant_iterate {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (e n : ℕ) :
    P n ↔ P (shortcutStep^[e] n) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simpa only [Function.iterate_succ_apply'] using ih.trans (hp (shortcutStep^[e] n))

theorem lower_coordinates {a B' : ℕ} (member : B'%144=10)
    (physical : 27*B'+2=128*a) :
    ∃ t, a=19+27*t ∧ B'=90+128*t ∧ B'/2=45+64*t ∧ a+1=20+27*t := by
  have residue : a%27=19 := by omega
  refine ⟨a/27,?_,?_,?_,?_⟩ <;> omega

theorem six_steps (t : ℕ) : shortcutStep^[6] (45+64*t)=20+27*t := by
  rw [show 45+64*t=45+2^6*t by ring,shortcutIterate_add_pow,
    show shortcutStep^[6] 45=20 by decide +kernel,
    show shortcutSlope 6 45=27 by decide +kernel]

theorem upper_three_steps (t : ℕ) :
    shortcutStep^[3] (809+1152*t)=911+1296*t := by
  rw [show 809+1152*t=809+2^3*(144*t) by ring,shortcutIterate_add_pow,
    show shortcutStep^[3] 809=911 by decide +kernel,
    show shortcutSlope 3 809=9 by decide +kernel]
  ring

theorem lower_iterate {a B' : ℕ} (member : B'%144=10)
    (physical : 27*B'+2=128*a) : shortcutStep^[6] (B'/2)=a+1 := by
  obtain ⟨t,ha,hB,hu,hz⟩ := lower_coordinates member physical
  rw [hu,six_steps,←hz]

theorem upper_iterate {a B' : ℕ} (member : B'%144=10)
    (physical : 27*B'+2=128*a) : shortcutStep^[3] (9*B'-1)=48*a-1 := by
  obtain ⟨t,ha,hB,hu,hz⟩ := lower_coordinates member physical
  have start : 9*B'-1=809+1152*t := by omega
  have finish : 48*a-1=911+1296*t := by omega
  rw [start,upper_three_steps,finish]

/-- Bought Q(B') gives equality with a+1, not a convergence conclusion.
For complement low-five a=m; for phase1 low-five a=2m. -/
theorem endpoint_after_purchase {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {a B' : ℕ}
    (member : B'%144=10) (physical : 27*B'+2=128*a)
    (bought : P B' ↔ P (9*B'-1)) : P (48*a-1) ↔ P (a+1) := by
  have even : Even B' := by rw [Nat.even_iff]; omega
  have step : shortcutStep B'=B'/2 := by delta shortcutStep; rw [ite_eq_left even]
  have lower : P B' ↔ P (B'/2) := by simpa only [step] using hp B'
  have lowPath := invariant_iterate hp 6 (B'/2)
  rw [lower_iterate member physical] at lowPath
  have upPath := invariant_iterate hp 3 (9*B'-1)
  rw [upper_iterate member physical] at upPath
  exact upPath.symm.trans (bought.symm.trans (lower.trans lowPath))

theorem remaining_equality_after_purchase {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {a B' oldLower oldUpper : ℕ}
    (member : B'%144=10) (physical : 27*B'+2=128*a)
    (bought : P B' ↔ P (9*B'-1)) (transport : P oldUpper ↔ P (48*a-1)) :
    (P oldLower ↔ P oldUpper) ↔ (P oldLower ↔ P (a+1)) := by
  have finish := transport.trans (endpoint_after_purchase hp member physical bought)
  exact ⟨fun h => h.trans finish,fun h => h.trans finish.symm⟩

theorem complement_endpoint_larger {B Q m : ℕ} (positive : 0 < B)
    (physical : 27*B+2=8*Q) (crest : 243*m+87551=131072*Q) : B < m+1 := by
  omega

theorem phase1_endpoint_larger {B Q m : ℕ} (positive : 0 < B)
    (physical : 27*B+2=8*Q) (crest : 243*m+14914901=134217728*Q) : B < 2*m+1 := by
  omega

/-- This is precisely the F-prefix shape of the landed
OneFamilyReduction.invariant_below_of_profile214 API. If it contains B,
no rank can pay every requested gate just by original Below at B. -/
theorem self_prefix_unpayable (W : ℕ → ℕ) (k n : ℕ)
    (inside : 10+144*k < 196609*n) :
    ¬(∀ j, 10+144*j < 196609*n → W (10+144*j) < W (10+144*k)) := by
  intro pay
  exact Nat.lt_irrefl _ (pay k inside)

theorem complement_rank_only_wallet_fails (W : ℕ → ℕ) {k Q m : ℕ}
    (physical : 27*(10+144*k)+2=8*Q)
    (crest : 243*m+87551=131072*Q) :
    ¬(∀ j, 10+144*j < 196609*(m+1) → W (10+144*j) < W (10+144*k)) := by
  apply self_prefix_unpayable
  have endpoint := complement_endpoint_larger (by omega : 0 < 10+144*k) physical crest
  have scale : m+1 ≤ 196609*(m+1) := Nat.le_mul_of_pos_left _ (by decide)
  exact endpoint.trans_le scale

theorem phase1_rank_only_wallet_fails (W : ℕ → ℕ) {k Q m : ℕ}
    (physical : 27*(10+144*k)+2=8*Q)
    (crest : 243*m+14914901=134217728*Q) :
    ¬(∀ j, 10+144*j < 196609*(2*m+1) → W (10+144*j) < W (10+144*k)) := by
  apply self_prefix_unpayable
  have endpoint := phase1_endpoint_larger (by omega : 0 < 10+144*k) physical crest
  have scale : 2*m+1 ≤ 196609*(2*m+1) := Nat.le_mul_of_pos_left _ (by decide)
  exact endpoint.trans_le scale

#print axioms endpoint_after_purchase
#print axioms remaining_equality_after_purchase
#print axioms complement_rank_only_wallet_fails
#print axioms phase1_rank_only_wallet_fails

end CollatzConjecture.TriplingLowFiveEndpointBudget
