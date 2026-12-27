import Collatz.Community.Ledger.B09QuarterRank

/-! A whole quarter progression. The first three rows are C7's
B09PaidQuarter.anchor stopped before its interval call. The last row
meets that same affine target after 31 steps. -/
namespace CollatzConjecture.B09Quarter77
open B09PaidQuarter (S H)
open B09QuarterRank (Earlier)
open B09BottomDescent AdjacentSmoothTransport B09ShiftRank
open B09TritTransport (image)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

def T (v : ℕ) := 77+243*v
def D (v : ℕ) := 6185172124+19327352832*v

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem row {t c k l a i b m : ℕ}
    (pos : 0<c) (q : Q P (c+2^k*3^l*t))
    (left : shortcutStep^[k] c=a ∧ shortcutOddCount k c+l=i)
    (right : shortcutStep^[k] (9*c-1)=b ∧ shortcutOddCount k (9*c-1)+(l+2)=m) :
    P (a+3^i*t) ↔ P (b+3^m*t) := by
  have h : 9*(c+2^k*3^l*t)-1=9*c-1+2^k*3^(l+2)*t := by
    rw [mul_add,show 9*(2^k*3^l*t)=2^k*3^(l+2)*t by rw [pow_add];ring]
    omega
  unfold Q at q
  rw [h,image inv,image inv,left.1,left.2,right.1,right.2] at q
  exact q

theorem four (v : ℕ)
    (ha : Q P (5416498+2^18*3^3*T v))
    (hb : Q P (1354123+2^16*3^3*T v))
    (hc : Q P (112843+2^14*3^2*T v))
    (hd : Q P (D v)) : Q P (2*S (T v)) := by
  have a := row inv (a:=135566) (i:=11) (b:=1220089) (m:=13)
    (t:=T v) (c:=5416498) (k:=18) (l:=3) (by decide) ha (by decide +kernel) (by decide +kernel)
  have b := row inv (a:=135566) (i:=11) (b:=406700) (m:=12)
    (t:=T v) (c:=1354123) (k:=16) (l:=3) (by decide) hb (by decide +kernel) (by decide +kernel)
  have c := row inv (a:=45191) (i:=10) (b:=406700) (m:=12)
    (t:=T v) (c:=112843) (k:=14) (l:=2) (by decide) hc (by decide +kernel) (by decide +kernel)
  have d := row inv (t:=v) (c:=6185172124) (k:=31) (l:=2)
    (a:=4591964) (i:=15) (b:=3347539919) (m:=21)
    (by decide) hd (by decide +kernel) (by decide +kernel)
  rw [show 4591964+3^15*v=45191+3^10*T v by unfold T;norm_num <;> omega,
      show 3347539919+3^21*v=27*S (T v)-1 by unfold S T;norm_num <;> omega] at d
  have mid : P (S (T v)) ↔ P (27*S (T v)-1) :=
    a.symm.trans (b.trans (c.symm.trans d))
  obtain ⟨l,r⟩ := B09PaidQuarter.edge inv (T v)
  unfold Q
  exact (double_label inv _).trans (mid.trans (r.symm.trans l))

theorem price25 (v : ℕ) (e : Earlier P (25*(2*S (T v)))) :
    Q P (2*S (T v)) := by
  apply four inv v
  · exact e (5416498+2^18*3^3*T v) (by positivity) (by norm_num <;> omega)
      (B09M9Descent.low (x:=5416498) (y:=2^18*3^3) (T v) (by decide +kernel))
      (by unfold S;norm_num <;> omega)
  · exact e (1354123+2^16*3^3*T v) (by positivity) (by norm_num <;> omega)
      (B09M9Descent.low (x:=1354123) (y:=2^16*3^3) (T v) (by decide +kernel))
      (by unfold S;norm_num <;> omega)
  · exact e (112843+2^14*3^2*T v) (by positivity) (by norm_num <;> omega)
      (B09M9Descent.low (x:=112843) (y:=2^14*3^2) (T v) (by decide +kernel))
      (by unfold S;norm_num <;> omega)
  · exact e (D v) (by unfold D;omega) (by unfold D;omega)
      (B09M9Descent.low (x:=6185172124) (y:=19327352832) v (by decide +kernel))
      (by unfold D S T;norm_num <;> omega)

theorem close77 (v : ℕ) (e : Earlier P (38*(2*S (T v)))) : Q P (H (T v)) := by
  have paid : Paid P (38*(2*S (T v))) := by
    intro x pos bot lt
    have h : B09M9Descent.free x 576=true := by
      simp only [B09M9Descent.free,decide_eq_true_eq]
      rcases bot with b|b|b
      · exact Or.inl ⟨by decide,Or.inr (Or.inr b)⟩
      · exact Or.inr (Or.inl ⟨by decide,Or.inr (Or.inr (Or.inr b))⟩)
      · exact Or.inr (Or.inl ⟨by decide,Or.inr (Or.inl b)⟩)
    exact e x pos (by unfold Bottom at bot;omega) (by simpa using B09M9Descent.low 0 h) lt
  apply (B09QuarterRank.quarter38 inv (t:=T v) paid).mpr
  apply price25 inv
  intro x pos m f lt
  exact e x pos m f (by omega)

end CollatzConjecture.B09Quarter77
