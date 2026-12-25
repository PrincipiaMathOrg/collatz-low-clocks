import Collatz.Community.Ledger.B09TwoReturns

/-! A short self-return for the comparison at g, and a single earlier address
for fourteen low binary digits. Only the three earlier rows are used. -/
namespace CollatzConjecture.B09ThirdClock
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

theorem step (t : ℕ) : Q P (5+8*t) ↔ Q P (2+3*t) := by
  unfold Q
  rw [show 9*(5+8*t)-1=44+2^3*9*t by omega,
      nf inv 3 44 9 17 27 t (by decide +kernel),
      show 9*(2+3*t)-1=17+27*t by omega]
  exact iff_congr (nf inv 3 5 1 2 3 t (by decide +kernel)) Iff.rfl

theorem chain {g n : ℕ} (pos : 0<g) (run : 8^n ∣ 5*g-1) :
    ∃ w, 0<w ∧ 8^n*(5*w-1)=3^n*(5*g-1) ∧ (Q P g ↔ Q P w) := by
  induction n generalizing g with
  | zero => exact ⟨g,pos,by simp,Iff.rfl⟩
  | succ n ih =>
    rw [pow_succ] at run
    obtain ⟨k,h⟩ := run
    rw [show 8^n*8*k=8*(8^n*k) by ring] at h
    obtain ⟨t,et⟩ : ∃ t, g=5+8*t := ⟨g/8,by omega⟩
    subst g
    have aux : 5*(2+3*t)-1=3*(8^n*k) := by omega
    obtain ⟨w,pw,eq,q⟩ := ih (g:=2+3*t) (by omega)
      ⟨3*k,by rw [aux];ring⟩
    refine ⟨w,pw,?_,(step inv t).trans q⟩
    rw [pow_succ,pow_succ,show 8^n*8*(5*w-1)=8*(8^n*(5*w-1)) by ring,eq,aux,h]
    ring

omit inv in
theorem index {g : ℕ} (trit : g%27=17) (run : 16384 ∣ 5*g-1) :
    ∃ t, g=68813+442368*t := by
  obtain ⟨a,ha⟩ : ∃ a, g=17+27*a := ⟨g/27,by omega⟩
  subst g
  have mod : 135*a+84 ≡ 135*2548+84 [MOD 16384] := by
    rw [show 135*a+84=5*(17+27*a)-1 by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr run).trans (by decide)
  have h := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 135)
    (Nat.ModEq.add_right_cancel' 84 mod)
  change a%16384=2548%16384 at h
  exact ⟨a/16384,by omega⟩

theorem cheap {B g : ℕ} (paid : Paid P B) (trit : g%27=17)
    (run : 16384 ∣ 5*g-1) (cost : g≤6*B) : Q P g := by
  obtain ⟨t,ht⟩ := index trit run
  subst g
  clear trit run
  have p := paid (11467+73728*t) (by omega) (by unfold Bottom;omega) (by omega)
  unfold Q at *
  rw [show 9*(11467+73728*t)-1=103202+2^13*81*t by omega,
      show 11467+73728*t=11467+2^13*9*t by omega,
      nf inv 13 11467 9 1021 6561 t (by decide +kernel),
      nf inv 13 103202 81 3062 19683 t (by decide +kernel)] at p
  rw [show 9*(68813+442368*t)-1=619316+2^14*243*t by omega,
      show 68813+442368*t=68813+2^14*27*t by omega,
      nf inv 14 68813 27 1021 6561 t (by decide +kernel),
      nf inv 14 619316 243 3062 19683 t (by decide +kernel)]
  exact p

theorem close {j b q g : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (pulse : 3^(b+1)*q+1=8*g)
    (lo : 2≤b) (run : 16384 ∣ 5*g-1) (cost : g≤6*b9 j) : Q P (b9 j) := by
  have trit : g%27=17 := by
    obtain ⟨k,h⟩ := pow_dvd_pow 3 (show 3≤b+1 by omega)
    rw [h,Nat.mul_assoc] at pulse
    clear * - pulse
    norm_num at pulse
    omega
  have pair := cheap inv paid trit run cost
  rw [pow_succ,show 3^b*3*q=3*(3^b*q) by ring] at pulse
  obtain ⟨v,eq,odd⟩ : ∃ v, 3^b*q=4*v+1 ∧ v%2=1 := by
    refine ⟨3^b*q/4, ?_, ?_⟩ <;> omega
  apply (two inv paid scale eq).mpr
  unfold N
  rw [odd_label inv (x:=v) (y:=g) odd (by omega),
      odd_label inv (x:=9*v+2) (y:=9*g-1) (by omega) (by omega)]
  exact pair

#print axioms close
#print axioms chain
end CollatzConjecture.B09ThirdClock
