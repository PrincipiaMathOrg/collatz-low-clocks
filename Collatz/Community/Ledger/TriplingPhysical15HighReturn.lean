import Collatz.Community.Ledger.TriplingWeakSignedGrid

/-! # Three returns on the original physical clock 15

The ordinary clock of João sends the lower input to 1+2r. On each indicated
phase the two inputs r and 1+2r reach signed-grid entries paid at the same
positive cofactor. The three progressions and their fixed ordinary paths
are recorded in n-5a8e065223.
-/

namespace CollatzConjecture.TriplingPhysical15HighReturn

private theorem odd_of_phase {r c p : ℕ} (phase : p ∣ r+c) (even : 2 ∣ p)
    (offset : c%2=1) : Odd r := by
  have h := dvd_trans even phase
  rw [Nat.odd_iff]
  omega

/-- Parametrize the original clock with odd output, including its least point. -/
private theorem clock_fibre (k r : ℕ) (clock : 243*(5+144*k)+1=2^15*r) (odd : Odd r) :
    ∃ t : ℕ, k=2460+4096*t ∧ r=2627+4374*t := by
  have quotient : 76+2187*k=2048*r := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<16)
    calc
      16*(76+2187*k) = 243*(5+144*k)+1 := by ring
      _ = 2^15*r := clock
      _ = 16*(2048*r) := by ring
  obtain ⟨q,hq⟩ := odd
  have lift : k+4096*(2069*k+72)=2460+4096*(3875*q+1937) := by
    calc
      k+4096*(2069*k+72) = 3875*(76+2187*k)+412 := by ring
      _ = 3875*(2048*r)+412 := by rw [quotient]
      _ = 2460+4096*(3875*q+1937) := by rw [hq]; ring
  have residue : k%4096=2460 := by
    simpa using congrArg (fun x : ℕ => x%4096) lift
  let t := k/4096
  have hk : k=2460+4096*t := by
    simpa only [residue,t] using (Nat.mod_add_div k 4096).symm
  refine ⟨t,hk,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2048)
  calc
    2048*r = 76+2187*k := quotient.symm
    _ = 2048*(2627+4374*t) := by rw [hk]; ring

section
open private affine halve from Collatz.Community.Ledger.TriplingSignedPairsClock35

/-- The original lower, H, and upper words are OHHHOHHHHOOHHO, H, and OHOOH H^11. -/
private theorem physical {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k r : ℕ)
    (clock : 243*(5+144*k)+1=2^15*r) (odd : Odd r)
    (paid : ∀ t : ℕ, r=2627+4374*t → (P r ↔ P (1+2*r))) :
    (P (5+144*k) ↔ P r) ∧ (P (2*(5+144*k)) ↔ P (9*(2*(5+144*k))-1)) := by
  obtain ⟨t,hk,hr⟩ := clock_fibre k r clock odd
  have entry : P (5+144*k) ↔ P (1+2*r) := by
    rw [show 5+144*k=354245+2^14*(36*t) by rw [hk]; ring,
        show 1+2*r=5255+3^5*(36*t) by rw [hr]; ring]
    exact affine hp 14 5 354245 5255 (36*t) (by decide +kernel)
  have upper : P (9*(2*(5+144*k))-1) ↔ P r := by
    rw [show 9*(2*(5+144*k))=(6376409+2^16*(162*t))+1 by rw [hk]; ring,
        Nat.add_sub_cancel,show r=2627+3^3*(162*t) by rw [hr]; ring]
    exact affine hp 16 3 6376409 2627 (162*t) (by decide +kernel)
  have comparison := entry.trans (paid t hr).symm
  exact ⟨comparison,(halve hp _).trans (comparison.trans upper.symm)⟩
end

private theorem same_cofactor {P : ℕ → Prop} (r A c v : ℕ) (shape : r+c=A*v) (hc : 0<c)
    (lower : P (A*v-c) ↔ TriplingWeakSignedGrid.R P v)
    (upper : P ((2*A)*v-(2*c-1)) ↔ TriplingWeakSignedGrid.R P v) :
    P r ↔ P (1+2*r) := by
  rw [← shape,Nat.add_sub_cancel] at lower
  have high : (2*A)*v-(2*c-1)=1+2*r := by rw [Nat.mul_assoc,←shape]; omega
  rw [high] at upper
  exact lower.trans upper.symm

open private affine from Collatz.Community.Ledger.TriplingWeakSignedGrid

/-- The two signed endpoints at grades 95 and 347 have the same label. -/
theorem physical15_high_return
    {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (s10 : TriplingWeakSignedGrid.Scale P 10)
    (s11 : TriplingWeakSignedGrid.Scale P 11)
    (s12 : TriplingWeakSignedGrid.Scale P 12)
    (s19 : TriplingWeakSignedGrid.Scale P 19)
    (k r : ℕ)
    (clock : 243 * (5 + 144*k) + 1 = 2^15 * r)
    (phase : 2^45 ∣ (r + 19)) :
    (P (5 + 144*k) ↔ P r) ∧
    (P (2 * (5 + 144*k)) ↔
      P (9 * (2 * (5 + 144*k)) - 1)) := by
  apply physical hp k r clock (odd_of_phase phase (by decide) (by decide))
  intro t hr
  have trits : 27 ∣ r+19 := ⟨98+162*t, by rw [hr]; ring⟩
  obtain ⟨v,shape⟩ :=
    (by decide : Nat.Coprime (2^45) 27).mul_dvd_of_dvd_of_dvd phase trits
  have hv : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at shape)
  apply same_cofactor r (2^45*27) 19 v shape (by decide)
  · exact (affine hp 5 (2^45*27) (2^40*3^5) 19 5 (by decide +kernel) v hv).trans
      (TriplingWeakSignedGrid.negativeFiveThreeLaws hp s10 s11 s19 40 5 v hv ⟨0,0,by decide⟩)
  · exact (affine hp 9 (2*(2^45*27)) (2^37*3^8) (2*19-1) 17 (by decide +kernel) v hv).trans
      (TriplingWeakSignedGrid.negativeSeventeenFourLaws hp s10 s11 s12 s19 37 8 v hv (by decide))

/-- The two five-step exits at grades 45 and 348 have the same label. -/
theorem physical15_minus11_return
    {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (s10 : TriplingWeakSignedGrid.Scale P 10)
    (s11 : TriplingWeakSignedGrid.Scale P 11)
    (s12 : TriplingWeakSignedGrid.Scale P 12)
    (s19 : TriplingWeakSignedGrid.Scale P 19)
    (k r : ℕ)
    (clock : 243 * (5 + 144*k) + 1 = 2^15 * r)
    (phase : 2^49 ∣ (r + 11)) :
    (P (5 + 144*k) ↔ P r) ∧
    (P (2 * (5 + 144*k)) ↔
      P (9 * (2 * (5 + 144*k)) - 1)) := by
  apply physical hp k r clock (odd_of_phase phase (by decide) (by decide))
  intro _ _
  obtain ⟨x,shape⟩ := phase
  have hx : 0<x := Nat.pos_of_ne_zero (by rintro rfl; simp at shape)
  apply same_cofactor r (2^49) 11 x shape (by decide)
  · exact (affine hp 5 (2^49) (2^44*3) 11 1 (by decide +kernel) x hx).trans
      (TriplingWeakSignedGrid.negativeOne30 hp s10 s11 s19 44 1 x hx (by decide))
  · exact (affine hp 5 (2*(2^49)) (2^45*3^3) (2*11-1) 17 (by decide +kernel) x hx).trans
      (TriplingWeakSignedGrid.negativeSeventeenFourLaws hp s10 s11 s12 s19 45 3 x hx (by decide))

/-- The grade-346 endpoint lies in the three-law semigroup at 317+7+2·11. -/
theorem physical15_minus139_return
    {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (s10 : TriplingWeakSignedGrid.Scale P 10)
    (s11 : TriplingWeakSignedGrid.Scale P 11)
    (s19 : TriplingWeakSignedGrid.Scale P 19)
    (k r : ℕ)
    (clock : 243 * (5 + 144*k) + 1 = 2^15 * r)
    (phase : 2^51 ∣ (r + 139)) :
    (P (5 + 144*k) ↔ P r) ∧
    (P (2 * (5 + 144*k)) ↔
      P (9 * (2 * (5 + 144*k)) - 1)) := by
  apply physical hp k r clock (odd_of_phase phase (by decide) (by decide))
  intro t hr
  have trit : 3 ∣ r+139 := ⟨922+1458*t, by rw [hr]; ring⟩
  obtain ⟨v,shape⟩ :=
    (by decide : Nat.Coprime (2^51) 3).mul_dvd_of_dvd_of_dvd phase trit
  have hv : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at shape)
  apply same_cofactor r (2^51*3) 139 v shape (by decide)
  · exact (affine hp 11 (2^51*3) (2^40*3^5) 139 5 (by decide +kernel) v hv).trans
      (TriplingWeakSignedGrid.negativeFiveThreeLaws hp s10 s11 s19 40 5 v hv ⟨0,0,by decide⟩)
  · exact (affine hp 23 (2*(2^51*3)) (2^29*3^13) (2*139-1) 17 (by decide +kernel) v hv).trans
      (TriplingWeakSignedGrid.negativeSeventeenThreeLaws hp s10 s11 s19 29 13 v hv ⟨1,2,by decide⟩)

#print axioms physical15_high_return
#print axioms physical15_minus11_return
#print axioms physical15_minus139_return

end CollatzConjecture.TriplingPhysical15HighReturn
