import Collatz.Community.Ledger.TriplingLow0MinusFiveCompensator
namespace CollatzConjecture.MinusFiveGradeClosure
open TriplingAffineRoute TriplingTowerForkRoute
open private plain from Collatz.Community.Ledger.TriplingPairedCycleMerger
set_option maxHeartbeats 2000000

def State (P : ℕ → Prop) (H E w : ℕ) : Prop := P (2^H*3^E*w-5)
def Paid (P : ℕ → Prop) : Prop := ∀ t, 0<t → (P (2^11*3^4*t-5) ↔ P (3^11*t-5))

private theorem ordinary {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (ht : 0<t) :
    P (8*t-5) ↔ P (9*t-5) := by
  have p := plain hp (3,8) (4,9) (digits "OOH") (by decide +kernel) (t-1)
  have a : 3+8*(t-1)=8*t-5 := by omega
  have b : 4+9*(t-1)=9*t-5 := by omega
  simpa only [value,a,b] using p

theorem ordinary_shift {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (H E w : ℕ) (hw : 0<w) :
    State P (H+3) E w ↔ State P H (E+2) w := by
  have h := ordinary hp (2^H*3^E*w) (by positivity)
  simpa [State,pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

theorem normalize {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (H E w : ℕ) (hw : 0<w) :
    State P H E w ↔ State P (H+3*(E/2)) (E%2) w := by
  induction E using Nat.strong_induction_on generalizing H with
  | ind E ih =>
    by_cases he : E<2
    · have hd : E/2=0 := by omega
      have hr : E%2=E := by omega
      rw [hd,hr]
      simp
    · have ee : E-2+2=E := by omega
      have step := ordinary_shift hp H (E-2) w hw
      rw [ee] at step
      have nxt := ih (E-2) (by omega) (H+3)
      have hq : (H+3)+3*((E-2)/2)=H+3*(E/2) := by omega
      have hr : (E-2)%2=E%2 := by omega
      rw [hq,hr] at nxt
      exact step.symm.trans nxt

theorem same_grade {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (H E J F w : ℕ) (hw : 0<w)
    (same : 2*H+3*E=2*J+3*F) :
    State P H E w ↔ State P J F w := by
  have a := normalize hp H E w hw
  have b := normalize hp J F w hw
  have hr : E%2=F%2 := by omega
  have hh : H+3*(E/2)=J+3*(F/2) := by omega
  rw [hr,hh] at a
  exact a.trans b.symm

theorem paid_shift {P : ℕ → Prop} (paid : Paid P) (H E w : ℕ) (hw : 0<w) :
    State P (H+11) (E+4) w ↔ State P H (E+11) w := by
  have h := paid (2^H*3^E*w) (by positivity)
  simpa [State,pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

private theorem descent {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (paid : Paid P)
    (w : ℕ) (hw : 0<w) (K : ℕ) :
    ∀ H E, 2*H+3*E=K → 35≤K → (State P H E w ↔ State P 1 11 w) := by
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro H E same high
    by_cases base : K=35
    · exact same_grade hp H E 1 11 w hw (by omega)
    · have hk : 36≤K := by omega
      let r := K%2
      let e := 4+r
      let h := (K-3*e)/2
      have hs : 2*h+3*e=K := by dsimp [h,e,r]; omega
      have hh : 11≤h := by dsimp [h,e,r]; omega
      have p := paid_shift paid (h-11) r w hw
      have he : r+4=e := by dsimp [e]; omega
      have hq : h-11+11=h := by omega
      rw [he,hq] at p
      have next : 2*(h-11)+3*(r+11)=K-1 := by dsimp [e] at hs; omega
      have n := ih (K-1) (by omega) (h-11) (r+11) next (by omega)
      have align := same_grade hp H E h e w hw (by omega)
      exact align.trans (p.trans n)

theorem high_grade {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (paid : Paid P)
    (H E w : ℕ) (hw : 0<w) (high : 35≤2*H+3*E) :
    State P H E w ↔ State P 1 11 w :=
  descent hp paid w hw (2*H+3*E) H E rfl high

theorem low0_high_grade {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0MinusFiveCompensator.Low0 P)
    (H E w : ℕ) (hw : 0<w) (high : 35≤2*H+3*E) :
    P (2^H*3^E*w-5) ↔ P (2*3^11*w-5) := by
  have paid : Paid P := Low0MinusFiveCompensator.compensator hp low
  exact high_grade hp paid H E w hw high

#print axioms ordinary_shift
#print axioms normalize
#print axioms same_grade
#print axioms paid_shift
#print axioms high_grade
#print axioms low0_high_grade
end CollatzConjecture.MinusFiveGradeClosure
