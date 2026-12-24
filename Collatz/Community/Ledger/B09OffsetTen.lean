import Collatz.Community.Ledger.B09QuarterRank
import Collatz.Community.Ledger.B09M9Quarter

/-! On the opposite phase of B09M9Quarter the two arms can be taken
at the same offset. Both earlier addresses are unmarked below 24c.
Combining with B09QuarterRank gives a return at price 38 on every
subfamily where the two labels agree. -/
namespace CollatzConjecture.B09OffsetTen
open B09M9Quarter (J S W phase)
open B09QuarterRank (Earlier)
open B09BottomDescent AdjacentSmoothTransport B09ShiftRank
open B09NestedFork (nf scale)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def A (t : ℕ) := 11568250+15116544*t
def B (t : ℕ) := 58564270+76527504*t

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem left {t : ℕ} (h : Q P (A t)) : P (W t) ↔ P (81*S t-10) := by
  have g := scale inv 8 (9*11568250-1) (3^12) t
  rw [show nf 8 (9*11568250-1) (3^12)=(98827199,129140163) by decide +kernel,
      show 9*11568250-1+2^8*3^12*t=9*A t-1 by unfold A;norm_num;omega,
      show value (98827199,129140163) t=81*S t-10 by simp only [value,S];omega] at g
  rw [show W t=2*A t by unfold W J A;omega,double_label inv]
  unfold Q at h
  exact h.trans g

theorem right {t : ℕ} (h : Q P (B t)) : P (81*S t-1) ↔ P (243*S t-10) := by
  have l := scale inv 4 58564270 (3^14) t
  have g := scale inv 4 (9*58564270-1) (3^16) t
  rw [show nf 4 58564270 (3^14)=(98827208,129140163) by decide +kernel,
      show 58564270+2^4*3^14*t=B t by unfold B;norm_num,
      show value (98827208,129140163) t=81*S t-1 by simp only [value,S];omega] at l
  rw [show nf 4 (9*58564270-1) (3^16)=(296481617,387420489) by decide +kernel,
      show 9*58564270-1+2^4*3^16*t=9*B t-1 by unfold B;norm_num;omega,
      show value (296481617,387420489) t=243*S t-10 by simp only [value,S];omega] at g
  unfold Q at h
  exact l.symm.trans (h.trans g)

theorem two {t p a : ℕ} (l : Q P (A t)) (r : Q P (B t))
    (split : S t=2^p*a) (ok : 3^p*a%4=1) :
    Q P (b9 (J t)) ↔ (P (81*S t-10) ↔ P (243*S t-10)) := by
  have f := phase inv (c:=27*S t) (p:=p) (a:=27*a)
    (by rw [split,mul_left_comm]) (by rw [mul_left_comm];omega)
  rw [show 3*(27*S t)=81*S t by ring] at f
  exact (B09M9Quarter.compare inv).trans
    ((iff_congr (f.symm.trans (right inv r)) (left inv l)).trans iff_comm)

theorem price24 {t p a : ℕ} (e : Earlier P (24*(2*S t)))
    (split : S t=2^p*a) (ok : 3^p*a%4=1) :
    Q P (b9 (J t)) ↔ (P (81*S t-10) ↔ P (243*S t-10)) := by
  refine two inv ?_ ?_ split ok
  · exact e (A t) (by unfold A;omega) (by unfold A;omega)
      (B09M9Descent.low (x:=11568250) (y:=15116544) t (by decide +kernel))
      (by unfold A S;omega)
  · exact e (B t) (by unfold B;omega) (by unfold B;omega)
      (B09M9Descent.low (x:=58564270) (y:=76527504) t (by decide +kernel))
      (by unfold B S;omega)

theorem price38 {t p a : ℕ} (e : Earlier P (38*(2*S t)))
    (split : S t=2^p*a) (ok : 3^p*a%4=1) :
    Q P (2*S t) ↔ (P (81*S t-10) ↔ P (243*S t-10)) := by
  have lower : Earlier P (24*(2*S t)) := by
    intro x hx m f lt
    exact e x hx m f (by omega)
  have paid : Paid P (38*(2*S t)) := by
    intro x pos bot lt
    have h : B09M9Descent.free x 576=true := by
      simp only [B09M9Descent.free,decide_eq_true_eq]
      rcases bot with b|b|b
      · exact Or.inl ⟨by decide,Or.inr (Or.inr b)⟩
      · exact Or.inr (Or.inl ⟨by decide,Or.inr (Or.inr (Or.inr b))⟩)
      · exact Or.inr (Or.inl ⟨by decide,Or.inr (Or.inl b)⟩)
    exact e x pos (by unfold Bottom at bot;omega) (by simpa using B09M9Descent.low 0 h) lt
  have h := B09QuarterRank.quarter38 inv (t:=t) paid
  exact h.symm.trans (price24 inv lower split ok)

end CollatzConjecture.B09OffsetTen
