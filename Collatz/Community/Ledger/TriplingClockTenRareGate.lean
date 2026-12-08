import Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

namespace CollatzConjecture.TriplingClockTenRareGate
open Function TriplingAffineRoute
open private affine from Collatz.Community.Ledger.TriplingLowerFirstMiddleGate
open private reached from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
set_option maxHeartbeats 800000

private theorem atClock (f l : Form) (i : ℕ)
    (ok : 2^i∣f.2 ∧ reached f i=l) (n : ℕ) :
    shortcutStep^[i] (value f n)=value l n := by
  have h := affine (a:=f.1) (m:=f.2) (d:=i) rfl ok.1 rfl n
  change shortcutStep^[i] (value f n) = value (reached f i) n at h
  simpa only [ok.2] using h

/-- On the minus-seventeen half-parent progression, the upper arm of one gate
visits the parent at clock thirteen. Its lower arm visits a smaller cofactor at
clock twenty-three. The final inequality gives a uniform gate price allowance. -/
theorem visits (k : ℕ) :
    let B:=5385623059+9795520512*k
    let g:=6724435924+12230590464*k
    shortcutStep^[13] (9*g-1)=B ∧ shortcutStep^[23] g=47334578+86093442*k ∧
      shortcutStep^[10] (9*B-1)=142003733+258280326*k ∧ 4*g<5*B := by
  dsimp only
  have upper := atClock (60519923315,110075314176) (5385623059,9795520512) 13 (by decide) k
  have lower := atClock (6724435924,12230590464) (47334578,86093442) 23 (by decide) k
  have parentUpper := atClock (48470607530,88159684608) (142003733,258280326) 10 (by decide) k
  dsimp only [value] at upper lower parentUpper
  exact ⟨(show 9*(6724435924+12230590464*k)-1=60519923315+110075314176*k by omega) ▸ upper,
    lower,(show 9*(5385623059+9795520512*k)-1=48470607530+88159684608*k by omega) ▸ parentUpper,by omega⟩

/-- Funding the displayed gate and the strict interval under the same original
budget gives the entire parent comparison, independently of cofactor parity. -/
theorem agreement {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (marked : B%9795520512=5385623059)
    (room : 5*B≤4*V B)
    (gatePrice : ∀ k : ℕ, V (6724435924+12230590464*k)≤6724435924+12230590464*k)
    (interval : ∀ n : ℕ, 0<n → 38*n<V B → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P B) : P B ↔ P (9*B-1) := by
  let k:=B/9795520512
  have form : B=5385623059+9795520512*k := by dsimp [k];rw [←marked,Nat.mod_add_div]
  obtain ⟨hit,small,other,fee⟩:=visits k
  rw [←form] at hit other fee
  have ask := below (6724435924+12230590464*k) (by omega) (by omega)
    ((gatePrice k).trans_lt (by omega))
  have left := (label hp hit).symm.trans (ask.symm.trans (label hp small))
  have right := label hp other
  exact left.trans ((interval _ (by omega) (by omega)).trans ((interval _ (by omega) (by omega)).symm.trans right.symm))

#print axioms visits
#print axioms agreement
end CollatzConjecture.TriplingClockTenRareGate
