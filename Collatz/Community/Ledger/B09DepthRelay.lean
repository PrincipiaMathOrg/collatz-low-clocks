import Collatz.Community.Ledger.B09RunRank

namespace CollatzConjecture.B09DepthRelay
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000


variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)
private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

def Link (P : ℕ → Prop) (v : ℕ) := P (v-1) ↔ P (3*v-1)

theorem slide (k v : ℕ) : Link P (3^k*v) ↔ Link P (2^k*v) := by
  unfold Link
  rw [mul_left_comm 3 (2^k),mul_left_comm 3 (3^k),
      shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul_sub_one inv]

theorem neighbors (j : ℕ) : P (9*b9 j-1) ↔ P (9*b9 j+1) := by
  unfold b9
  rw [show 9*(241426+294912*j)-1=2172833+2^15*81*j by omega,
      show 9*(241426+294912*j)+1=2172835+2^15*81*j by omega,
      nf inv 15 2172833 81 48340 59049 j (by decide +kernel),
      nf inv 15 2172835 81 48340 59049 j (by decide +kernel)]

theorem represent (j : ℕ) : Q P (b9 j) ↔ Link P (8*b9 j+1) := by
  have step (x : ℕ) : P (12*x+1) ↔ P (9*x+1) :=
    (odd_label inv (y:=2*(9*x+1)) (by omega) (by omega)).trans (double_label inv _)
  unfold Q Link
  rw [neighbors inv,Nat.add_sub_cancel,show (8:ℕ)=2^3 by decide,shortcutLabel_two_pow_mul inv,
      show 3*(2^3*b9 j+1)-1=2*(12*b9 j+1) by omega,double_label inv,step]

theorem common {H n : ℕ} (paid : Paid P H) (pos : 0<n)
    (fee : 84934656*n < H+44) : Link P (3^18*n) := by
  obtain ⟨t,rfl⟩ : ∃ t,n=t+1 := ⟨n-1,by omega⟩
  have a := paid (84934612+84934656*t) (by omega) (by unfold Bottom;omega) (by omega)
  have b := paid (75497428+75497472*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(84934612+84934656*t)-1=764411507+2^20*729*t by omega,
      show 84934656=2^20*81 by decide,
      nf inv 20 84934612 81 387420488 387420489 t (by decide +kernel),
      nf inv 20 764411507 729 14348900 14348907 t (by decide +kernel)] at a
  rw [show 9*(75497428+75497472*t)-1=679476851+2^23*81*t by omega,
      show 75497472=2^23*9 by decide,
      nf inv 23 75497428 9 1162261466 1162261467 t (by decide +kernel),
      nf inv 23 679476851 81 14348900 14348907 t (by decide +kernel)] at b
  unfold Link
  convert a.trans b.symm using 2 <;> omega

theorem deep {H v : ℕ} (paid : Paid P H) (pos : 0<v)
    (budget : v≤8*H+1) (high : 3^20 ∣ v) : Link P v := by
  obtain ⟨t,eq⟩ := high
  rw [eq,show (3:ℕ)^20*t=3^2*(3^18*t) by ring,slide inv,mul_left_comm (2^2)]
  apply common inv paid <;> omega

theorem close {j : ℕ} (paid : Paid P (b9 j))
    (high : 3^18 ∣ 214601+262144*j) : Q P (b9 j) := by
  rw [represent inv]
  apply deep inv paid (by omega) le_rfl
  obtain ⟨t,e⟩ := high
  exact ⟨t, by unfold b9;omega⟩

theorem family (t : ℕ) (paid : Paid P (b9 (295485268+387420489*t))) :
    Q P (b9 (295485268+387420489*t)) := by
  apply close inv paid
  omega
end CollatzConjecture.B09DepthRelay
