import Collatz.Community.Ledger.B09ShiftCenter
import Collatz.Community.Ledger.B09MinusRows
import Collatz.Community.Ledger.B09FourLabels

/-! Both shifts force precisely the same two adjacent failures.
The tower starts and ends with a proved comparison. -/
namespace CollatzConjecture.B09ShiftSwitch
open AdjacentSmoothTransport B09BottomDescent B09ShiftCenter
set_option autoImplicit false
set_option maxHeartbeats 2300000

def Pattern (P : ℕ → Prop) (u : ℕ) :=
  Q P (4*u) ∧ ¬Q P (8*u) ∧ ¬Q P (16*u) ∧ Q P (32*u)

def Risk (P : ℕ → Prop) (H u : ℕ) :=
  u%81=43 ∧ 532*u<H ∧
  (∃ e q : ℕ, u=2^e*q ∧ q%2=1 ∧ 3^e*q%4=1) ∧ Pattern P u

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem views {u : ℕ} (_p : 0<u) (b : Ends P (16*u)) :
    (P u ↔ P 1) ∧ (P (81*u-1) ↔ P 1) ∧ (P (2187*u-1) ↔ P 1) := by
  rcases b with ⟨a,b,c⟩
  rw [show 16=2^4 by decide,shortcutLabel_two_pow_mul inv] at a
  rw [show 16=2^4 by decide,shortcutLabel_two_pow_mul_sub_one inv] at b
  rw [show 27*(16*u)=2^4*(27*u) by omega,shortcutLabel_two_pow_mul_sub_one inv,
    show 3^4*(27*u)=2187*u by omega] at c
  exact ⟨a,b,c⟩

private theorem qpow (u k : ℕ) :
    Q P (2^k*u) ↔ (P u ↔ P (3^k*(9*u)-1)) := by
  change (P (2^k*u) ↔ P (9*(2^k*u)-1)) ↔ _
  rw [shortcutLabel_two_pow_mul inv, mul_left_comm 9,
    shortcutLabel_two_pow_mul_sub_one inv]

theorem pair {u : ℕ} (p : 0<u) (b : Ends P (16*u)) :
    Q P (4*u) ∧ (Q P (8*u) ↔ HitOne P (16*u)) ∧
    (Q P (16*u) ↔ HitOne P (16*u)) ∧ Q P (32*u) := by
  obtain ⟨r,c,f⟩ := views inv p b
  have common : P (243*u-1) ↔ P (729*u-1) := by
    have l := B09FourLabels.opposite inv (fun _ => u) 0 4 5 p (by decide)
    have m := B09FourLabels.opposite inv (fun _ => u) 0 5 6 p (by decide)
    change (P (81*u-1) ↔ P (243*u-1)) ∨ (P (243*u-1) ↔ P (729*u-1)) at l
    change (P (243*u-1) ↔ P (729*u-1)) ∨ (P (729*u-1) ↔ P (2187*u-1)) at m
    rcases l with a|a
    · rcases m with z|z
      · exact z
      exact a.symm.trans (c.trans (f.symm.trans z.symm))
    exact a
  unfold HitOne
  rw [show 2*(16*u)=2^5*u by omega,shortcutLabel_two_pow_mul_sub_one inv,
    show 4=2^2 by decide,show 8=2^3 by decide,show 16=2^4 by decide,
    show 32=2^5 by decide,qpow inv,qpow inv,qpow inv,qpow inv,
    show 3^2*(9*u)=81*u by omega,show 3^3*(9*u)=243*u by omega,
    show 3^4*(9*u)=729*u by omega,show 3^5*(9*u)=2187*u by omega,
    show 3^5=243 by decide,r,c,f,←common]
  tauto

private theorem core {u : ℕ} (p : 0<u) (b : Ends P (16*u)) (bad : ¬HitOne P (16*u)) :
    ∃ e q : ℕ, u=2^e*q ∧ q%2=1 ∧ 3^e*q%4=1 := by
  obtain ⟨k,q,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (show u≠0 by omega)
  have h : Odd (3^k*q) := ((show Odd (3:ℕ) by decide).pow).mul odd
  refine ⟨k,q,e,Nat.odd_iff.mp odd,?_⟩
  by_contra fail
  have odd' := Nat.odd_iff.mp h
  have z : (3^k*q)%4=3 := by omega
  have eq := (views inv p b).2.1
  rw [e,mul_left_comm 81,shortcutLabel_two_pow_mul_sub_one inv,mul_left_comm] at eq
  apply bad
  rw [HitOne,show 2*(16*u)=2^5*u by omega,
    shortcutLabel_two_pow_mul_sub_one inv,show 3^5=243 by decide,e,
    mul_left_comm 243,shortcutLabel_two_pow_mul_sub_one inv,mul_left_comm]
  let v := 81*(3^k*q)
  have hv : v%4=3 := by unfold v;omega
  have step : shortcutStep (shortcutStep (3*v-1))=shortcutStep (shortcutStep (v-1)) := by
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega
  rw [show 243*(3^k*q)=3*v by unfold v;omega]
  exact ((inv _).trans (inv _)).trans ((iff_of_eq (congrArg P step)).trans
    (((inv _).trans (inv _)).symm.trans eq))

theorem riskIff {H u : ℕ} (hu : u%81=43) (fee : 532*u<H) (b : Ends P (16*u)) :
    ¬ HitOne P (16*u) ↔ Risk P H u := by
  have p : 0<u := by omega
  obtain ⟨a,x,y,d⟩ := pair inv p b
  exact ⟨fun n => ⟨hu,fee,core inv p b n,a,mt x.mp n,mt y.mp n,d⟩,
    fun g h0 => g.2.2.2.2.1 (x.mpr h0)⟩

theorem plusIff (i : ℕ) (paid : Paid P (h (4+32*i))) :
    ¬Plus P i ↔ Risk P (h (4+32*i)) (A i) :=
  (not_congr (plusCore inv i paid).1).trans
    (riskIff inv (by unfold A;omega) (by unfold A h b9 j;omega) (plusEnds inv i paid))

theorem minusIff (i : ℕ) (paid : Paid P (h (120+128*i))) :
    ¬Minus P i ↔ ((i%64=12 ∨ i%64=60) ∧ Risk P (h (120+128*i)) (V i/16)) := by
  have v := minusCore inv i paid
  have r : ¬Minus P i → i%64=12 ∨ i%64=60 :=
    fun n => B09MinusRows.restrictMinus (i:=i) ⟨P,inv,paid,fun q => n (v.1.mpr (v.2.mp q))⟩
  by_cases a : i%64=12 ∨ i%64=60
  · have m : V i=16*(V i/16) := by unfold V;omega
    have l : Ends P (V i) := by
      rw [show i=2*(i/2) by omega] at paid ⊢
      exact minusEnds inv _ paid
    have z := riskIff inv (u:=V i/16) (H:=h (120+128*i)) (by unfold V;omega)
      (by unfold V h b9 j;omega) (by rwa [←m])
    rw [←m] at z
    exact ⟨fun n => ⟨a,z.mp (mt v.1.mpr n)⟩,fun g => mt v.1.mp (z.mpr g.2)⟩
  exact ⟨fun n => (a (r n)).elim,fun g => (a g.1).elim⟩

end CollatzConjecture.B09ShiftSwitch
