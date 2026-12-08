import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Community.Ledger.TriplingJointClock26Width150 -- 2026-12-08 runner sync: the refactored interval file no longer imports this; proofs unchanged

/-!
# Upper-clock rows whose odd cofactor already lies in the initial interval

B = 2^d u, 3^D u = 1 + 2^g v, D = d+2 or d+3, any clock g ≥ 2. The upper label
9B − 1 has the label of v (`triplingUpperHalving_upperLabel`). When
38·3^D ≤ 2^(d+g) the cofactor v is below B/38, so the initial interval of B pays
it; from depth six the same interval pays u. No certificate and no restriction on
the cofactor is needed. For clock g this covers every depth d ≥ 6 with
38·9·(3/2)^d ≤ 2^g in phase d+2 and 38·27·(3/2)^d ≤ 2^g in phase d+3.
-/
namespace CollatzConjecture.TriplingUpperClockCheapRows

private theorem strip {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d u : ℕ) :
    P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

private theorem cheap_bound {T G E u v : ℕ} (hG : 0<G) (cheap : 38*T ≤ E*G)
    (physical : T*u=1+G*v) : 38*v<E*u := by
  have h3 : G*(38*v)+38=38*(T*u) := by rw [physical]; ring
  have h4 : 38*(T*u)=(38*T)*u := by ring
  have h5 : (38*T)*u ≤ (E*G)*u := Nat.mul_le_mul_right u cheap
  have h6 : (E*G)*u=G*(E*u) := by ring
  have h7 : G*(38*v)<G*(E*u) := by omega
  exact Nat.lt_of_mul_lt_mul_left h7

/-- A row with a cheap odd cofactor closes as soon as its lower arm is paid. -/
theorem agreement_of_cheap_upper_of_low {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {g d D u v : ℕ} (clock : 2≤g) (actual : D=d+2 ∨ D=d+3)
    (cheap : 38*3^D ≤ 2^d*2^g) (hu : 0<u) (hv : 0<v) (physical : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P (2^d*u))
    (low : P (2^d*u) ↔ P 1) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have rank := (extendedTriplingWeight_ge (2^d*u)).trans (hw.1 _)
  have upper := triplingUpperHalving_upperLabel hp hu clock actual physical
  have gPos : 0<2^g := Nat.pow_pos (by decide)
  have vSmall : 38*v<2^d*u := cheap_bound gPos cheap physical
  have vPay := TriplingInitialInterval38.initial_interval hp hw below hv (vSmall.trans_le rank)
  exact low.trans (upper.trans vPay).symm

/-- Every upper-clock row of depth at least six with 38·3^D ≤ 2^(d+g), for every
compatible rank and every cofactor. -/
theorem agreement_of_cheap_upper {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {g d D u v : ℕ} (clock : 2≤g) (depth : 6≤d) (actual : D=d+2 ∨ D=d+3)
    (cheap : 38*3^D ≤ 2^d*2^g) (adm : (2^d*u)%9=1) (hv : 0<v)
    (physical : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have hu : 0<u := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp at adm
  have rank := (extendedTriplingWeight_ge (2^d*u)).trans (hw.1 _)
  have lowPrice := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 38<2^6)
    (Nat.pow_le_pow_right (by decide) depth)) hu
  have low : P (2^d*u) ↔ P 1 := (strip hp d u).trans
    (TriplingInitialInterval38.initial_interval hp hw below hu (lowPrice.trans_le rank))
  exact agreement_of_cheap_upper_of_low hp hw clock actual cheap hu hv physical below low

#print axioms agreement_of_cheap_upper
end CollatzConjecture.TriplingUpperClockCheapRows
