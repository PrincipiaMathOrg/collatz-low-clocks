import Collatz.Ledger.TriplingUpperHalvingReturn
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.TriplingClockSixOneThree

set_option maxHeartbeats 2000000

/-- The two label traces use only ordinary shortcut edges. -/
theorem labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (851+1152*k) ↔ P (283+384*k)) ∧
      (P (359+486*k) ↔ P (159+216*k)) := by
  have u0 := hp (851+1152*k)
  rw [show shortcutStep (851+1152*k)=1277+1728*k by
    unfold shortcutStep
    split <;> rename_i parity <;> simp only [Nat.even_iff] at parity <;> omega] at u0
  have u1 := hp (1277+1728*k)
  rw [show shortcutStep (1277+1728*k)=1916+2592*k by
    unfold shortcutStep
    split <;> rename_i parity <;> simp only [Nat.even_iff] at parity <;> omega] at u1
  have u2 := hp (1916+2592*k)
  rw [show shortcutStep (1916+2592*k)=958+1296*k by
    unfold shortcutStep
    split <;> rename_i parity <;> simp only [Nat.even_iff] at parity <;> omega] at u2
  have u3 := hp (958+1296*k)
  rw [show shortcutStep (958+1296*k)=479+648*k by
    unfold shortcutStep
    split <;> rename_i parity <;> simp only [Nat.even_iff] at parity <;> omega] at u3
  have u4 := hp (319+432*k)
  rw [show shortcutStep (319+432*k)=479+648*k by
    unfold shortcutStep
    split <;> rename_i parity <;> simp only [Nat.even_iff] at parity <;> omega] at u4
  have u5 := hp (638+864*k)
  rw [show shortcutStep (638+864*k)=319+432*k by
    unfold shortcutStep
    split <;> rename_i parity <;> simp only [Nat.even_iff] at parity <;> omega] at u5
  have u6 := hp (425+576*k)
  rw [show shortcutStep (425+576*k)=638+864*k by
    unfold shortcutStep
    split <;> rename_i parity <;> simp only [Nat.even_iff] at parity <;> omega] at u6
  have u7 := hp (283+384*k)
  rw [show shortcutStep (283+384*k)=425+576*k by
    unfold shortcutStep
    split <;> rename_i parity <;> simp only [Nat.even_iff] at parity <;> omega] at u7
  have v0 := hp (239+324*k)
  rw [show shortcutStep (239+324*k)=359+486*k by
    unfold shortcutStep
    split <;> rename_i parity <;> simp only [Nat.even_iff] at parity <;> omega] at v0
  have v1 := hp (159+216*k)
  rw [show shortcutStep (159+216*k)=239+324*k by
    unfold shortcutStep
    split <;> rename_i parity <;> simp only [Nat.even_iff] at parity <;> omega] at v1
  exact ⟨u0.trans (u1.trans (u2.trans (u3.trans (u4.symm.trans (u5.symm.trans (u6.symm.trans (u7.symm))))))), v0.symm.trans (v1.symm)⟩

/-- The receiver and both purchases use the same original parent. -/
theorem agreement_at {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (receiver : ∀ n, 0 < n → 36*n+19 ≤ V (1702+2304*k) →
      TriplingAgreementBelowWith V P (1702+2304*k) → (P n ↔ P 1))
    (room : 10207+13824*k ≤ V (1702+2304*k))
    (below : TriplingAgreementBelowWith V P (1702+2304*k)) :
    P (1702+2304*k) ↔ P (9*(1702+2304*k)-1) := by
  have u : 1702+2304*k = 2^1*(851+1152*k) := by omega
  have ev : Even (1702+2304*k) := ⟨851+1152*k,by omega⟩
  have low : P (1702+2304*k) ↔ P (851+1152*k) := by
    have e := hp (1702+2304*k)
    rw [shortcutStep, ite_eq_left ev, show (1702+2304*k)/2=851+1152*k by omega] at e
    exact e
  have upper := triplingUpperHalving_upperLabel hp (h := 1) (d := 3) (g := 6)
    (u := 851+1152*k) (v := 359+486*k) (by omega) (by decide)
    (Or.inl (by decide)) (by omega)
  rw [←u] at upper
  obtain ⟨hl,hr⟩ := labels hp k
  have first := receiver (283+384*k) (by omega) (by omega) below
  have second := receiver (159+216*k) (by omega) (by omega) below
  exact (low.trans (hl.trans first)).trans (upper.trans (hr.trans second)).symm

/-- The exact physical CRT row has no cofactor restriction. -/
theorem physical_coordinates {u v : ℕ} (odd : Odd v) (adm : (2*u)%9=1)
    (physical : 27*u=1+64*v) :
    ∃ k, u=851+1152*k ∧ v=359+486*k := by
  have parity := Nat.odd_iff.mp odd
  have x9 : u ≡ 851 [MOD 9] := by
    change u%9=5
    omega
  have doubled : 27*u ≡ 65 [MOD 128] := by
    change 27*u%128=65
    omega
  have mult := doubled.mul_left 19
  have m : 19*(27*u)%128 = 83 := mult
  have u128 : u ≡ 851 [MOD 128] := by
    change u%128=83
    have e : 19*(27*u)=u+128*(4*u) := by omega
    rw [e, Nat.add_mul_mod_self_left] at m
    exact m
  have all := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 128)).mp ⟨x9,u128⟩
  change u%1152=851 at all
  let k := u/1152
  have ue : u=851+1152*k := by dsimp only [k]; omega
  exact ⟨k,ue,by omega⟩

theorem physical_agreement {P : ℕ → Prop} {V : ℕ → ℕ} {u v : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (odd : Odd v) (adm : (2*u)%9=1)
    (physical : 27*u=1+64*v)
    (receiver : ∀ n, 0 < n → 36*n+19 ≤ V (2*u) →
      TriplingAgreementBelowWith V P (2*u) → (P n ↔ P 1))
    (room : 6*(2*u) ≤ V (2*u)) (below : TriplingAgreementBelowWith V P (2*u)) :
    P (2*u) ↔ P (9*(2*u)-1) := by
  obtain ⟨k,ue,_⟩ := physical_coordinates odd adm physical
  have e : 2*u=1702+2304*k := by omega
  rw [e] at receiver room below ⊢
  exact agreement_at hp k receiver (by omega) below

#print axioms labels
#print axioms agreement_at
#print axioms physical_coordinates
#print axioms physical_agreement
end CollatzConjecture.TriplingClockSixOneThree
