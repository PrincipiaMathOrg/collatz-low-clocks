import Collatz.Community.Ledger.TriplingLowClockRank

namespace CollatzConjecture.TriplingClockTwoScaledSigned

private theorem evenStep {P : ℕ → Prop} (hp : ∀x,P x ↔ P (shortcutStep x)) {a b : ℕ}
    (h : a=2*b) : P a ↔ P b := by
  have he : Even a := by rw [Nat.even_iff]; omega
  simpa [shortcutStep,he,h] using hp a

private theorem oddStep {P : ℕ → Prop} (hp : ∀x,P x ↔ P (shortcutStep x)) {a b : ℕ}
    (ha : a%2=1) (h : 3*a+1=2*b) : P a ↔ P b := by
  have he : ¬Even a := by rw [Nat.even_iff];omega
  have st : shortcutStep a=b := by rw [shortcutStep,ite_eq_right he];omega
  simpa only [st] using hp a

/-- One ordinary component for the upper physical arm and the auxiliary gate. -/
private theorem middle {P : ℕ → Prop} (hp : ∀x,P x ↔ P (shortcutStep x)) (x:ℕ) (pos:0 < x) :
    P (9*(48*x-2)-1) ↔ P (96*x-5) := by
  have o (a b : ℕ) (h:a%2=1) (e:3*a+1=2*b) := oddStep hp h e
  have e (a b : ℕ) (h:a=2*b) := evenStep hp h
  have left := (o (9*(48*x-2)-1) (648*x-28) (by omega) (by omega)).trans
    ((e _ (324*x-14) (by omega)).trans (e _ (162*x-7) (by omega)))
  have right := (o (96*x-5) (144*x-7) (by omega) (by omega)).trans
    ((o _ (216*x-10) (by omega) (by omega)).trans
      ((e _ (108*x-5) (by omega)).trans (o _ (162*x-7) (by omega) (by omega))))
  exact left.trans right.symm

private theorem top {P : ℕ → Prop} (hp : ∀x,P x ↔ P (shortcutStep x)) (x:ℕ) (pos:0 < x) :
    P (9*(96*x-5)-1) ↔ P (324*x-17) := by
  exact (evenStep hp (b:=432*x-23) (by omega)).trans
    ((oddStep hp (b:=648*x-34) (by omega) (by omega)).trans (evenStep hp (by omega)))

/-- Only the auxiliary gate must be priced when transporting the original goal. -/
theorem transfer {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀x,P x ↔ P (shortcutStep x)) {t : ℕ}
    (adm:t%3=1) (below : TriplingAgreementBelowWith W P (48*t-2))
    (fee : W (96*t-5) < W (48*t-2)) :
    (P (48*t-2) ↔ P (9*(48*t-2)-1))  ↔  (P (24*t-1) ↔ P (324*t-17)) := by
  have pos : 0 < t := by omega
  have g := below (96*t-5) (by omega) (by omega) fee
  have l := evenStep hp (a:=48*t-2) (b:=24*t-1) (by omega)
  have r := (middle hp t pos).trans (g.trans (top hp t pos))
  exact ⟨fun h=>l.symm.trans (h.trans r),fun h=>l.trans (h.trans r.symm)⟩

/-- Both comparisons are bought at the same original wallet, at every available smaller scale. -/
theorem scaled {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀x,P x ↔ P (shortcutStep x))
    (bound : ∀n,W n ≤ 152*n) {B t i : ℕ} (tr:t%3=1) (room : (5  ≤  i ∧ 48*t-2  ≤  W B) ∨ (4  ≤  i ∧ 2*(48*t-2)  ≤  W B)) (dvd : 4^i ∣ t)
    (below : TriplingAgreementBelowWith W P B) :
    P (24*(t/4^i)-1) ↔ P (324*(t/4^i)-17) := by
  obtain ⟨x,hx⟩:=dvd
  have nz : 0 < 4^i := Nat.pow_pos (by decide : 0 < (4 : ℕ))
  have quotient : t/4^i=x := by rw [hx,Nat.mul_div_cancel_left _ nz]
  have powmod : 4^i%3=1 := by rw [Nat.pow_mod];simp
  have adm : x%3=1 := by simpa only [hx,Nat.mul_mod,powmod,one_mul,Nat.mod_mod] using tr
  have pos : 0 < x := by omega
  have cost (n:ℕ) (h:n  ≤  96*x-5) : W n  <  W B := by
    apply (bound n).trans_lt
    rcases room with ⟨hi,space⟩|⟨hi,space⟩
    · have scale : 1024  ≤  4^i := Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) hi
      have tx := Nat.mul_le_mul_right x scale
      omega
    · have scale : 256  ≤  4^i := Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) hi
      have tx := Nat.mul_le_mul_right x scale
      omega
  have c := below (48*x-2) (by omega) (by omega) (cost _ (by omega))
  have g := below (96*x-5) (by omega) (by omega) (cost _ (by omega))
  rw [quotient]
  exact (evenStep hp (a:=48*x-2) (b:=24*x-1) (by omega)).symm.trans
    (c.trans ((middle hp x pos).trans (g.trans (top hp x pos))))

#print axioms transfer
#print axioms scaled
end CollatzConjecture.TriplingClockTwoScaledSigned
