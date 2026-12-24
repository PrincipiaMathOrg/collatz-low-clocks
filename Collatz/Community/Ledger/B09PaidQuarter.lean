import Collatz.Community.Ledger.B09TritTransport

/-! A direct reduction on the entire j = 391 mod 512 progression. -/
namespace CollatzConjecture.B09PaidQuarter
open Function AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def S (t : ℕ) := 1220089+3^13*t
def J (t : ℕ) := 391+512*t
def H (t : ℕ) := b9 (J t)
def X (t : ℕ) := 1446031+1889568*t
def Y (t : ℕ) := (4*S t-1)/3

theorem sizes (t : ℕ) :
    27*X t+11=32*S t ∧ X t%16=15 ∧ 3*Y t+1=4*S t ∧
    47*(2*S t)<H t ∧ H t<48*(2*S t) ∧ (2*S t)%9=8 ∧ 0<S t := by
  unfold X Y S H J b9;norm_num;omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem anchor {t : ℕ} (p : Paid P (H t)) : P (S t) ↔ P 1 := by
  unfold H J b9 at p
  have a := B09TritTransport.switch inv p t 5416498 18 3 135566 11 1220089 13
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have b := B09TritTransport.switch inv p t 1354123 16 3 135566 11 406700 12
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have c := B09TritTransport.switch inv p t 112843 14 2 45191 10 406700 12
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  exact a.symm.trans (b.trans (c.symm.trans (interval inv p (by positivity) (by norm_num;omega))))

theorem one {d : ℕ} (p : Paid P (H (4*d+1))) : P (3*S (4*d+1)+1) ↔ P 1 := by
  unfold H J b9 at p
  have a := B09TritTransport.switch inv p d 56224756 19 5 6332429 15 6332428 15
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have b := B09TritTransport.switch inv p d 33318379 23 2 18997286 16 6332429 15
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have c := B09TritTransport.switch inv p d 133273522 25 2 26060 10 18997286 16
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have u := B09TritTransport.image inv 8443237 2 14 d
  rw [show shortcutStep^[2] 8443237=6332428 by decide +kernel,
      show shortcutOddCount 2 8443237+14=15 by decide +kernel] at u
  rw [show 3*S (4*d+1)+1=8443237+2^2*3^14*d by unfold S;norm_num;omega]
  exact u.trans (a.symm.trans (b.symm.trans (c.symm.trans
    (interval inv p (by positivity) (by norm_num;omega)))))

theorem three {d : ℕ} (p : Paid P (H (4*d+3))) : P (3*S (4*d+3)+1) ↔ P 1 := by
  unfold H J b9 at p
  have a := B09TritTransport.switch inv p d 119925748 19 5 40520648 16 40520645 16
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have b := B09TritTransport.switch inv p d 24012235 4 13 40520648 16 121561940 17
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have c := B09TritTransport.switch inv p d 284268466 25 2 166754 11 121561940 17
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have u := B09TritTransport.image inv 18009175 2 14 d
  rw [show shortcutStep^[2] 18009175=40520645 by decide +kernel,
      show shortcutOddCount 2 18009175+14=16 by decide +kernel] at u
  rw [show 3*S (4*d+3)+1=18009175+2^2*3^14*d by unfold S;norm_num;omega]
  exact u.trans (a.symm.trans (b.trans (c.symm.trans
    (interval inv p (by positivity) (by norm_num;omega)))))

theorem other {t : ℕ} (p : Paid P (H t)) : P (3*S t+1) ↔ P 1 := by
  by_cases e : t%2=0
  · have o : S t%2=1 := by unfold S;norm_num;omega
    have g := odd_label inv o (show 2*((3*S t+1)/2)=3*S t+1 by omega)
    have l := double_label inv ((3*S t+1)/2)
    rw [show 2*((3*S t+1)/2)=3*S t+1 by omega] at l
    exact l.trans (g.symm.trans (anchor inv p))
  by_cases h : t%4=1
  · rw [show t=4*(t/4)+1 by omega] at p ⊢
    exact one inv p
  rw [show t=4*(t/4)+3 by omega] at p ⊢
  exact three inv p


private theorem raw {x y s : ℕ} (a : 27*x+11=32*s) (b : 3*y+1=4*s) :
    (P x ↔ P (3*s+1)) ∧ (P y ↔ P s) ∧
    (P (9*x+2) ↔ P (8*s-1)) ∧ (P (9*y+2) ↔ P (8*s-1)) := by
  have m := shortcutLabel_two_pow_mul_sub_one inv 4 ((x+1)/16)
  norm_num at m
  rw [show 16*((x+1)/16)-1=x by omega,
      show 81*((x+1)/16)-1=2*(3*s+1) by omega,double_label inv] at m
  refine ⟨m,?_,?_,?_⟩
  · rw [odd_label inv (x:=y) (y:=2*s) (by omega) (by omega),double_label inv]
  · rw [odd_label inv (x:=9*x+2) (y:=2*(8*s-1)) (by omega) (by omega),double_label inv]
  exact (odd_label inv (x:=8*s-1) (y:=9*y+2) (by omega) (by omega)).symm

theorem inputs (t : ℕ) :
    (P (X t) ↔ P (3*S t+1)) ∧ (P (Y t) ↔ P (S t)) ∧
    (P (9*X t+2) ↔ P (8*S t-1)) ∧ (P (9*Y t+2) ↔ P (8*S t-1)) := by
  exact raw inv (sizes t).1 (sizes t).2.2.1

private theorem directCore {x : ℕ} (o : x%16=15) :
    Near P (16*x+2) ↔ (P x ↔ P (9*x+2)) := by
  have l : P (16*x+3) ↔ P (9*x+2) := by
    rw [odd_label inv (x:=16*x+3) (y:=24*x+5) (by omega) (by omega),
        odd_label inv (x:=24*x+5) (y:=2*(2*(9*x+2))) (by omega) (by omega),
        double_label inv,double_label inv]
  have g : P (16*x+4) ↔ P x := by
    have e := odd_label inv (x:=x) (y:=(3*x+1)/2) (by omega) (by omega)
    have v := double_label inv ((3*x+1)/2)
    rw [show 2*((3*x+1)/2)=3*x+1 by omega] at v
    rw [show 16*x+4=2*(2*(4*x+1)) by omega,double_label inv,double_label inv,
      odd_label inv (x:=4*x+1) (y:=2*(3*x+1)) (by omega) (by omega),double_label inv]
    exact v.trans e.symm
  change ((P (1+(16*x+2)) ↔ P (2+(16*x+2))) ↔ _)
  rw [show 1+(16*x+2)=16*x+3 by omega,
    show 2+(16*x+2)=16*x+4 by omega,l,g]
  exact iff_comm

theorem direct (t : ℕ) : Q P (H t) ↔ (P (X t) ↔ P (9*X t+2)) := by
  have h : 48339+59049*J t=16*X t+2 := by unfold J X;omega
  rw [H,AdjacentSmoothTransport.nine inv,h]
  exact directCore inv (sizes t).2.1

theorem edge (t : ℕ) :
    (P (8*S t-1) ↔ P (9*(2*S t)-1)) ∧ (P (8*S t-1) ↔ P (27*S t-1)) := by
  have a := shortcutLabel_two_pow_mul_sub_one inv 2 (2*S t)
  have b := shortcutLabel_two_pow_mul_sub_one inv 3 (S t)
  norm_num at a b
  rw [show 8*S t=4*(2*S t) by omega] at b ⊢
  exact ⟨a,b⟩

theorem reduce {t : ℕ} (p : Paid P (H t)) :
    (P (X t) ↔ P 1) ∧ (P (Y t) ↔ P 1) ∧
    (Q P (H t) ↔ (P (Y t) ↔ P (9*Y t+2))) ∧
    (Q P (H t) ↔ Q P (2*S t)) ∧
    (Q P (H t) ↔ (P (27*S t-1) ↔ P 1)) := by
  obtain ⟨x,y,v,w⟩ := inputs inv t
  have k := x.trans (other inv p)
  have n := y.trans (anchor inv p)
  have h : Q P (H t) ↔ (P 1 ↔ P (8*S t-1)) :=
    (direct inv t).trans (iff_congr k v)
  exact ⟨k,n,h.trans (iff_congr n.symm w.symm),
    h.trans (iff_congr ((double_label inv _).trans (anchor inv p)).symm (edge inv t).1),
    h.trans (iff_comm.trans (iff_congr (edge inv t).2 Iff.rfl))⟩

theorem descent {t : ℕ} (p : Paid P (H t)) (f : ¬Q P (H t)) :
    ∃ c, 0<c ∧ 47*c<H t ∧ c%9=8 ∧ ¬Q P c := by
  have h := sizes t
  exact ⟨2*S t,by omega,by omega,by omega,mt (reduce inv p).2.2.2.1.mpr f⟩

#print axioms sizes
#print axioms anchor
#print axioms one
#print axioms three
#print axioms other
#print axioms inputs
#print axioms direct
#print axioms edge
#print axioms reduce
#print axioms descent
end CollatzConjecture.B09PaidQuarter
