import Collatz.Community.Ledger.TriplingDyadicRankInterval

namespace CollatzConjecture.TriplingDyadicRankOddPhase
open TriplingAffineRoute TriplingDyadicRankInterval
open private avoids_sound from Collatz.Ledger.TriplingIntervalRoute

/-- The interval bank prices only forms which avoid one modulo four. -/
theorem light_mod_four {x : Form} (safe : light x=true) (k : ℕ) : value x k%4≠1 := by
  simp only [light,Bool.and_eq_true] at safe
  exact avoids_sound safe.1.1.1.1.1.1.1.1 k

/-- A rank paying for the ordinary visitor `4B−1` resolves this parent. -/
theorem of152budget {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (oracle : GatePrices V) {B : ℕ}
    (pos : 0<B) (price : 152*B≤V B) (below : TriplingAgreementBelowWith V P B) :
    P B ↔ P (9*B-1) := by
  have low := initial_interval hp oracle below pos (show 38*B<V B by omega)
  have high := initial_interval hp oracle below (show 0<4*B-1 by omega) (show 38*(4*B-1)<V B by omega)
  have odd1 : ¬Even (4*B-1) := by rw [Nat.not_even_iff_odd,Nat.odd_iff];omega
  have odd2 : ¬Even (6*B-1) := by rw [Nat.not_even_iff_odd,Nat.odd_iff];omega
  have s1 : shortcutStep (4*B-1)=6*B-1 := by rw [shortcutStep,ite_eq_right odd1];omega
  have s2 : shortcutStep (6*B-1)=9*B-1 := by rw [shortcutStep,ite_eq_right odd2];omega
  have a := hp (4*B-1)
  have b := hp (6*B-1)
  rw [s1] at a
  rw [s2] at b
  exact low.trans (high.symm.trans (a.trans b))

/-- Lift compatible baseline prices at multiples of 512 and at one modulo four. -/
def weightPlus (base : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n%512=0 ∨ n%4=1 then max (base n) (152*n) else base n

theorem prices {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) :
    GatePrices (weightPlus base) := by
  intro x k safe off
  simpa [weightPlus,off,light_mod_four safe k] using light_sound hb safe k

theorem bounds {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n≤weightPlus base n ∧ weightPlus base n≤2^20*n := by
  by_cases h : n%512=0 ∨ n%4=1
  · rw [weightPlus,ite_eq_left h]
    exact ⟨le_max_left ..,max_le (hb.2.1 n) (Nat.mul_le_mul_right n (by decide))⟩
  · rw [weightPlus,ite_eq_right h]
    exact ⟨le_rfl,hb.2.1 n⟩

theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base) {B : ℕ}
    (pos : 0<B) (row : 512∣B ∨ B%4=1)
    (below : TriplingAgreementBelowWith (weightPlus base) P B) : P B ↔ P (9*B-1) := by
  apply of152budget hp (prices hb) pos _ below
  rw [weightPlus,ite_eq_left (row.imp_left Nat.mod_eq_zero_of_dvd)]
  exact le_max_right ..

/-- Depth zero, phase two, with every physical upper clock. -/
theorem zero_phase_two {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B g v : ℕ} (hg : 2≤g) (shape : 9*B=1+2^g*v)
    (below : TriplingAgreementBelowWith (weightPlus base) P B) : P B ↔ P (9*B-1) := by
  rw [show g=2+(g-2) by omega,pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_assoc] at shape
  exact agreement hp hb (by omega) (Or.inr (by omega)) below

#print axioms light_mod_four
#print axioms of152budget
#print axioms prices
#print axioms bounds
#print axioms agreement
#print axioms zero_phase_two
end CollatzConjecture.TriplingDyadicRankOddPhase
