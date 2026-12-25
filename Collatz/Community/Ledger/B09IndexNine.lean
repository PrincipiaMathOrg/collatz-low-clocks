import Collatz.Community.Ledger.B09OddReturn

/-! The whole progression of multiples of nine with four dividing W.
Each row is an identity in the free natural number t. -/
namespace CollatzConjecture.B09IndexNine
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t


private theorem transport (t a k m x y u v : ℕ)
    (data : norm k a m = (x,y) ∧ norm k (9*a-1) (9*m) = (u,v))
    (pos : 0<a) :
    Q P (a+2^k*m*t) ↔ (P (x+y*t) ↔ P (u+v*t)) := by
  unfold Q
  rw [show 9*(a+2^k*m*t)-1=9*a-1+2^k*(9*m)*t by
        rw [Nat.mul_add,show 9*(2^k*m*t)=2^k*(9*m)*t by ring]; omega,
      nf inv k a m x y t data.1,nf inv k (9*a-1) (9*m) u v t data.2]

private theorem link {B : ℕ} (paid : Paid P B) (t a k m x y u v : ℕ)
    (data : norm k a m = (x,y) ∧ norm k (9*a-1) (9*m) = (u,v))
    (pos : 0<a) (bot : Bottom (a+2^k*m*t)) (lt : a+2^k*m*t<B) :
    P (x+y*t) ↔ P (u+v*t) :=
  (transport inv t a k m x y u v data pos).mp (paid _ (by omega) bot lt)

theorem row27 (t : ℕ) (paid : Paid P (b9 (27+144*t))) :
    Q P (b9 (27+144*t)) := by
  unfold b9 at *
  rw [show 241426+294912*(27+144*t)=8204050+2^19*81*t by omega]
  apply (transport inv t 8204050 19 81 308000 1594323 2771995 14348907 (by decide +kernel) (by decide)).mpr
  have h0 := link inv paid t 227890 17 9 102671 531441 308000 1594323
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h1 := link inv paid t 2734804 19 27 34226 177147 102671 531441
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h2 := link inv paid t 32050 11 81 11411 59049 34226 177147
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h3 := link inv paid t 192331 12 243 11411 59049 924236 4782969
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h4 := link inv paid t 2735380 19 27 102698 531441 924236 4782969
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h5 := link inv paid t 1025812 16 81 3806 19683 102698 531441
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h6 := link inv paid t 667 7 27 3806 19683 3800 19683
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h7 := link inv paid t 28459 14 9 3800 19683 3799 19683
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h8 := link inv paid t 341524 16 27 34195 177147 3799 19683
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h9 := link inv paid t 6004 7 243 1268 6561 34195 177147
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h10 := link inv paid t 1823122 20 9 1268 6561 2771995 14348907
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  exact h0.symm.trans (h1.symm.trans (h2.symm.trans (h3.trans (h4.symm.trans (h5.symm.trans (h6.trans (h7.trans (h8.symm.trans (h9.symm.trans (h10))))))))))

theorem row99 (t : ℕ) (paid : Paid P (b9 (99+144*t))) :
    Q P (b9 (99+144*t)) := by
  unfold b9 at *
  rw [show 241426+294912*(99+144*t)=29437714+2^19*81*t by omega]
  apply (transport inv t 29437714 19 81 368387 531441 29839346 43046721 (by decide +kernel) (by decide)).mpr
  have h0 := link inv paid t 3270772 19 9 368387 531441 9946192 14348907
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h1 := link inv paid t 14718475 18 81 3315401 4782969 9946192 14348907
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h2 := link inv paid t 1226539 16 27 122795 177147 3315401 4782969
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h3 := link inv paid t 28747 9 81 1516 2187 122795 177147
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h4 := link inv paid t 6541714 20 9 1516 2187 29839346 43046721
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  exact h0.trans (h1.symm.trans (h2.symm.trans (h3.symm.trans (h4))))

theorem row63 (t : ℕ) (paid : Paid P (b9 (63+144*t))) :
    Q P (b9 (63+144*t)) := by
  unfold b9 at *
  rw [show 241426+294912*(63+144*t)=18820882+2^19*81*t by omega]
  apply (transport inv t 18820882 19 81 2119742 4782969 6359222 14348907 (by decide +kernel) (by decide)).mpr
  have h0 := link inv paid t 15880123 14 2187 2119742 4782969 6359222 14348907
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h1 := link inv paid t 4182418 20 9 2908 6561 6359222 14348907
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h2 := link inv paid t 4182418 20 9 2908 6561 6359222 14348907
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  exact h0.trans (h1.symm.trans (h2))

theorem row135 (t : ℕ) (paid : Paid P (b9 (135+288*t))) :
    Q P (b9 (135+288*t)) := by
  unfold b9 at *
  rw [show 241426+294912*(135+288*t)=40054546+2^20*81*t by omega]
  apply (transport inv t 40054546 20 81 751871 1594323 6766838 14348907 (by decide +kernel) (by decide)).mpr
  have h0 := link inv paid t 3337876 18 27 83542 177147 751871 1594323
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h1 := link inv paid t 5006836 17 81 83542 177147 250625 531441
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h2 := link inv paid t 35604235 23 9 250625 531441 2255627 4782969
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h3 := link inv paid t 35604244 23 9 3095 6561 2255627 4782969
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h4 := link inv paid t 5007412 17 81 3095 6561 751960 1594323
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h5 := link inv paid t 20029618 19 81 751960 1594323 60908669 129140163
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h6 := link inv paid t 7129684 8 59049 83551 177147 60908669 129140163
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h7 := link inv paid t 278164 16 9 83551 177147 27848 59049
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h8 := link inv paid t 17802388 22 9 27848 59049 83543 177147
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h9 := link inv paid t 156466 12 81 9283 19683 83543 177147
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h10 := link inv paid t 8901010 21 9 9283 19683 6766838 14348907
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  exact h0.symm.trans (h1.trans (h2.trans (h3.symm.trans (h4.trans (h5.trans (h6.symm.trans (h7.trans (h8.trans (h9.symm.trans (h10))))))))))

theorem row279 (t : ℕ) (paid : Paid P (b9 (279+288*t))) :
    Q P (b9 (279+288*t)) := by
  unfold b9 at *
  rw [show 241426+294912*(279+288*t)=82521874+2^20*81*t by omega]
  apply (transport inv t 82521874 20 81 4647098 4782969 4647097 4782969 (by decide +kernel) (by decide)).mpr
  have h0 := link inv paid t 2292274 18 9 516347 531441 4647098 4782969
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h1 := link inv paid t 10315252 17 81 516347 531441 172115 177147
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h2 := link inv paid t 80587 10 81 57374 59049 172115 177147
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  have h3 := link inv paid t 18338194 21 9 57374 59049 4647097 4782969
    (by decide +kernel) (by decide) (by unfold Bottom; omega) (by omega)
  exact h0.symm.trans (h1.trans (h2.symm.trans (h3)))

theorem close {j : ℕ} (paid : Paid P (b9 j)) (nine : 9 ∣ j)
    (four : 4 ∣ 48341+59049*j) : Q P (b9 j) := by

  have hj : j%4=3 := by
    have h := Nat.mod_eq_zero_of_dvd four
    rw [Nat.add_mod, Nat.mul_mod] at h
    norm_num at h
    omega
  obtain ⟨t,rfl⟩ : ∃ t, j=27+36*t := ⟨j/36,by omega⟩
  have cases : t=4*(t/4) ∨ t=4*(t/4)+1 ∨ t=4*(t/4)+2 ∨
      t=8*(t/8)+3 ∨ t=8*(t/8)+7 := by omega
  clear hj four nine
  rcases cases with h|h|h|h|h
  · rw [show 27+36*t=27+144*(t/4) by omega] at paid ⊢
    exact row27 inv _ paid
  · rw [show 27+36*t=63+144*(t/4) by omega] at paid ⊢
    exact row63 inv _ paid
  · rw [show 27+36*t=99+144*(t/4) by omega] at paid ⊢
    exact row99 inv _ paid
  · rw [show 27+36*t=135+288*(t/8) by omega] at paid ⊢
    exact row135 inv _ paid
  · rw [show 27+36*t=279+288*(t/8) by omega] at paid ⊢
    exact row279 inv _ paid
#print axioms close
end CollatzConjecture.B09IndexNine
