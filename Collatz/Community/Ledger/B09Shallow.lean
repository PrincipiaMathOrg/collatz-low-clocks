import Collatz.Community.Ledger.B09TwoReturns

/-! Direct extensions of the two-halving comparison at small depths. -/
namespace CollatzConjecture.B09Shallow
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem raw {j b q v : ℕ} (scale : 48341+59049*j=2^b*q)
    (eq : 3^b*q=4*v+1) : Q P (b9 j) ↔ (P v ↔ P q) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=2^b*q-1 by omega,
      show 2+(48339+59049*j)=2^b*q by omega,shortcutLabel_two_pow_mul_sub_one inv,
      shortcutLabel_two_pow_mul inv,eq,show 4*v+1-1=2^2*v by omega,shortcutLabel_two_pow_mul inv]

private theorem four {u : ℕ} (odd : u%2=1) : P (4*u+1) ↔ P u := by
  exact (cycle inv 1 u).trans (shortcutLabel_three_mul_add_one inv odd).symm

theorem zero {j v : ℕ} (run : 48341+59049*j=4*v+1) (odd : v%2=1) :
    Q P (b9 j) := by
  rw [raw inv (j:=j) (v:=v) (b:=0) (q:=4*v+1) (by simpa using run) (show 3^0*(4*v+1)=4*v+1 by simp)]
  exact (four inv odd).symm

theorem one {j v q h w : ℕ} (scale : 48341+59049*j=2^1*q)
    (eq : 3^1*q=4*v+1) (run : v+1=2^h*w) :
    Q P (b9 j) ↔ (P (3^h*w-1) ↔ P (3*(3^h*w)-1)) := by
  have ee : 3*q=4*v+1 := eq
  have a := odd_label inv (x:=q) (y:=2*v+1) (by clear * - ee;omega) (by clear * - ee;omega)
  have b := odd_label inv (x:=2*v+1) (y:=3*v+2) (by simp) (by ring)
  rw [raw inv scale eq,a,b,
      show 3*v+2=2^h*(3*w)-1 by clear * - run; rw [show 2^h*(3*w)=3*(2^h*w) by ring,←run];omega,
      show v=2^h*w-1 by rw [←run,Nat.add_sub_cancel],shortcutLabel_two_pow_mul_sub_one inv,
      shortcutLabel_two_pow_mul_sub_one inv, show 3^h*(3*w)=3*(3^h*w) by ring]

theorem depth_two {j q u : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^2*q) (eq : q=4*u+1) (odd : u%2=1)
    (hit : N P u ∨ N P (9*u+2)) : Q P (b9 j) := by
  have h : 3^2*q=4*(9*u+2)+1 := by rw [eq];ring
  rcases hit with l|r
  · rw [raw inv scale h,eq,four inv odd]
    exact l.symm
  · exact (two inv paid scale h).mpr r

private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

theorem depth_four {j q : ℕ} (paid : Paid P (b9 j)) (scale : 48341+59049*j=16*q)
    (run : 512 ∣ 243*q+1) : Q P (b9 j) := by
  obtain ⟨h,hh⟩ := run
  have e₀ : 8067 + 8192*(2627*h) = j + 8192*(4601389*j+3766975) := by
    calc
      _ = 8067 + 2627*(16*(512*h)) := by ring
      _ = 8067 + 2627*(243*(16*q)+16) := by rw [←hh]; ring
      _ = _ := by rw [←scale]; ring
  have h₀ : 4601389*j+3766975 ≤ 2627*h := by
    by_contra! he
    have hh' := Nat.mul_le_mul_left 8192 he
    clear * - hh' e₀
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h₀
  rw [ht] at e₀
  have ej : j=8067+8192*t := by clear * - e₀;omega
  subst j
  clear e₀ ht h₀ hh h
  have eq : q=29774789+2^9*59049*t := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<16)
    rw [←scale]
    ring
  have root := raw inv (b:=4) (v:=602939477+3^4*2^7*59049*t) scale (by rw [eq];ring)
  rw [root, eq]
  clear root scale eq q
  have h := paid (1505648404+1528823808*t) (by omega)
    (Or.inr (Or.inl (by omega))) (by unfold b9;omega)
  have l := nf inv 21 1505648404 729 523385 531441 t (by decide +kernel)
  have r := nf inv 21 13550835635 6561 14131394 14348907 t (by decide +kernel)
  rw [show 9*(1505648404+1528823808*t)-1=13550835635+2^21*6561*t by omega,
      show 1505648404+1528823808*t=1505648404+2^21*729*t by omega,l,r] at h
  have rhs := nf inv 9 29774789 59049 523385 531441 t (by decide +kernel)
  rw [rhs, h]
  have join := odd_label inv (x:=602939477+3^4*2^7*59049*t) (y:=2^6*(14131394+14348907*t))
    (by clear * - t; omega) (by ring)
  exact join.trans (shortcutLabel_two_pow_mul inv 6 _)

#print axioms depth_four
#print axioms depth_two
#print axioms one
#print axioms zero
end CollatzConjecture.B09Shallow
