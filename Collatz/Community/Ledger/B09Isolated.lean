import Collatz.Community.Ledger.B09ShiftSwitch

/-! The true, false, true pattern of C7 extends to the entire obstruction.
The central index is 229 modulo 432 on both progressions. -/
namespace CollatzConjecture.B09Isolated
open B09BottomDescent B09ShiftCenter B09ShiftSwitch AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 1800000

def N (P : ℕ → Prop) (x : ℕ) := P x ↔ P (9*x+2)
def axis (u : ℕ) := (16*u-1)/3
def Isolated (P : ℕ → Prop) (x : ℕ) :=
  N P (x/4) ∧ ¬N P x ∧ N P (4*x+1)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem changeAxis {v x : ℕ} (pos : 0<v) (e : 3*x+1=4*v) :
    N P x ↔ Q P (2*v) := by
  have a := odd_label inv (x:=x) (y:=2*v) (by omega) (by omega)
  have b := odd_label inv (x:=9*x+2) (y:=18*v-1) (by omega) (by omega)
  change (P x ↔ P (9*x+2)) ↔ (P (2*v) ↔ P (9*(2*v)-1))
  rw [a,b,show 9*(2*v)-1=18*v-1 by omega]

theorem toAxis {u : ℕ} (c : u%81=43) : N P (axis u) ↔ Q P (8*u) := by
  rw [show 8*u=2*(4*u) by omega]
  exact changeAxis inv (by omega) (by unfold axis;omega)

theorem side {u : ℕ} (p : 0<u) (b : Pattern P u) : Q P (2*u) ∧ Q P (64*u) := by
  obtain ⟨a,c,_,f⟩ := b
  have normalize (k : ℕ) : Q P (2^k*u) ↔ (P u ↔ P (3^(k+2)*u-1)) := by
    change (P (2^k*u) ↔ P (9*(2^k*u)-1)) ↔ _
    rw [shortcutLabel_two_pow_mul inv,mul_left_comm 9,shortcutLabel_two_pow_mul_sub_one inv,
      pow_add, mul_assoc, show (3:ℕ)^2=9 by decide]
  have g := (normalize 2).mp a
  have j := mt (normalize 3).mpr c
  have m := (normalize 5).mp f
  have link (i : ℕ) (odd : i%2=1) : P (3^i*u-1) ↔ P (3^(i+1)*u-1) := by
    have z := B09FourLabels.opposite inv (fun _ => u) 0 i 4 p (by omega)
    rcases z with q|q
    · exact q
    exact (j (g.trans q)).elim
  exact ⟨(normalize 1).mpr (g.trans (link 3 (by decide)).symm),
     (normalize 6).mpr (m.trans (link 7 (by decide)))⟩

theorem isolate {H u : ℕ} (b : Risk P H u) :
    Isolated P (axis u) ∧ axis u%432=229 ∧ 99*axis u<H ∧ Q P (64*u) := by
  obtain ⟨c,price,_,pat⟩ := b
  have p : 0<u := by omega
  have z := side inv p pat
  refine ⟨⟨(changeAxis inv p (by unfold axis;omega)).mpr z.1,
    mt (toAxis inv c).mp pat.2.1,?_⟩,by unfold axis;omega,by unfold axis;omega,z.2⟩
  exact (changeAxis inv (v:=16*u) (by omega) (by unfold axis;omega)).mpr
    (by rw [show 2*(16*u)=32*u by omega]; exact pat.2.2.2)

theorem plus (i : ℕ) (paid : Paid P (h (4+32*i))) :
    (Plus P i ↔ N P (axis (A i))) ∧ (¬Plus P i ↔ Isolated P (axis (A i))) := by
  have a := (plusCore inv i paid).1
  have e := (pair inv (u:=A i) (by unfold A;omega) (plusEnds inv i paid)).2.1
  have z := a.trans (e.symm.trans (toAxis inv (u:=A i) (by unfold A;omega)).symm)
  exact ⟨z, fun b => (isolate inv ((plusIff inv i paid).mp b)).1,
    fun f v => f.2.1 (z.mp v)⟩

theorem minus (i : ℕ) (paid : Paid P (h (120+128*i))) :
    ¬Minus P i ↔ ((i%64=12 ∨ i%64=60) ∧ Isolated P (axis (V i/16))) := by
  constructor
  · intro bad
    obtain ⟨a,b⟩ := (minusIff inv i paid).mp bad
    exact ⟨a,(isolate inv b).1⟩
  · rintro ⟨a,b⟩ good
    have d : V i=16*(V i/16) := by unfold V;omega
    have e : Ends P (16*(V i/16)) := by
      rw [←d]
      have k : i=2*(i/2) := by omega
      rw [k] at paid ⊢
      exact minusEnds inv _ paid
    have v := (minusCore inv i paid).1.mp good
    rw [d] at v
    exact b.2.1 ((toAxis inv (by unfold V;omega)).mpr
      ((pair inv (by unfold V;omega) e).2.1.mpr v))

end CollatzConjecture.B09Isolated
