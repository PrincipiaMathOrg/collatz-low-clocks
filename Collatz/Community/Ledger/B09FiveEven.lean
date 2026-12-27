import Collatz.Community.Ledger.B09Reentry
import Collatz.Community.Ledger.B09QuarterRay

/-! At depth 5, h=10 and h=12. Odd outputs reach the common label
    81z-5 from two different earlier rows, with w=18z+5. -/
namespace CollatzConjecture.B09FiveEven
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 340000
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

omit inv in
private theorem index {A B C D j d : ℕ} (J : ℕ) (eq : A*d+D=B*j+C)
    (cop : Nat.Coprime A B) (res : B*J+C ≡ D [MOD A]) (lt : J<A) :
    ∃ n, j=J+A*n := by
  have h : B*j+C ≡ D [MOD A] := by
    rw [←eq,Nat.add_comm (A*d)]
    exact Nat.add_mul_mod_self_left D A d
  have e : B*j ≡ B*J [MOD A] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl C)
    (h.trans res.symm)
  have he : j ≡ J [MOD A] := Nat.ModEq.cancel_left_of_coprime cop e
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt lt] at he
  exact ⟨j/A,by rw [←he]; exact (Nat.mod_add_div j A).symm⟩

omit inv in
private theorem digits {w t c : ℕ} (out : 8*w+5=c*t) (odd : w%2=1)
    (res : c%16=1) : ∃ d, t=16*d+13 := by
  have e := congrArg (fun x : ℕ => x%16) out
  change (8*w+5)%16=(c*t)%16 at e
  rw [Nat.mul_mod c,res,one_mul,Nat.mod_mod] at e
  exact ⟨t/16,by clear * - odd e;omega⟩

private theorem odd10 {j q g t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^5*q) (run : 3^(5+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^10*t)) (out : 8*w+5=81*(9^10*t))
    (odd : w%2=1) : P (w-1) ↔ P 1 := by
  rw [←Nat.mul_assoc] at out
  obtain ⟨d,hd⟩ := digits out odd (by decide)
  norm_num at scale run entry out
  have eq : 1125899906842624*d+914793674309632=387420489*j+317171989 := by
    linarith only [hd,scale,run,entry]
  obtain ⟨n,rfl⟩ := index 536336689437331 eq
    (((show Nat.Coprime 2 3 by decide).pow_left 50).pow_right 18 :
      Nat.Coprime 1125899906842624 387420489) (by decide +kernel) (by decide)
  have ew : w=18*(5791458018575561263+12157665459056928801*n)+5 := by
    linarith only [scale,run,entry,out]
  clear * - paid inv n ew
  unfold b9 at paid
  have p0 := link inv paid n 95010435523755019675 50 177147
    52123122167180051369 109418989131512359209 469108099504620462298 984770902183611232881
    (by decide +kernel) (by decide) (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide)))
    (by clear * - n;omega)
  have p1 := link inv paid n 123551104396278640276 6 4052555153018976267
    5791458018575561263 12157665459056928801 469108099504620462298 984770902183611232881
    (by decide +kernel) (by decide) (Or.inr (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide))))
    (by clear * - n;omega)
  have p2 := link inv paid n 95010435523755019666 50 177147
    1660973939 3486784401 5791458018575561263 12157665459056928801
    (by decide +kernel) (by decide) (Or.inr (Or.inr (test_mod _ _ _ _ _ (by decide) (by decide))))
    (by clear * - n;omega)
  rw [ew,show 18*(5791458018575561263+12157665459056928801*n)+5-1=2*(52123122167180051369+109418989131512359209*n)
      by clear * - n;omega,double_label inv]
  refine p0.trans (p1.symm.trans (p2.symm.trans ?_))
  exact interval inv paid (by positivity) (by clear * - n;omega)

private theorem odd12 {j q g t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^5*q) (run : 3^(5+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^12*t)) (out : 8*w+5=81*(9^12*t))
    (odd : w%2=1) : P (w-1) ↔ P 1 := by
  rw [←Nat.mul_assoc] at out
  obtain ⟨d,hd⟩ := digits out odd (by decide)
  norm_num at scale run entry out
  have eq : 72057594037927936*d+58546795155816448=387420489*j+317171989 := by
    linarith only [hd,scale,run,entry]
  obtain ⟨n,rfl⟩ := index 17072991571188371 eq
    (((show Nat.Coprime 2 3 by decide).pow_left 56).pow_right 18 :
      Nat.Coprime 72057594037927936 387420489) (by decide +kernel) (by decide)
  have ew : w=18*(233327042583225163207+984770902183611232881*n)+5 := by
    linarith only [scale,run,entry,out]
  clear * - paid inv n ew
  unfold b9 at paid
  have p0 := link inv paid n 2422275418653324214267 43 1162261467
    2099943383249026468865 8862938119652501095929 18899490449241238219762 79766443076872509863361
    (by decide +kernel) (by decide) (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide)))
    (by clear * - n;omega)
  have p1 := link inv paid n 4977643575108803481748 6 328256967394537077627
    233327042583225163207 984770902183611232881 18899490449241238219762 79766443076872509863361
    (by decide +kernel) (by decide) (Or.inr (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide))))
    (by clear * - n;omega)
  have p2 := link inv paid n 3024429237861306502546 56 177147
    826142498 3486784401 233327042583225163207 984770902183611232881
    (by decide +kernel) (by decide) (Or.inr (Or.inr (test_mod _ _ _ _ _ (by decide) (by decide))))
    (by clear * - n;omega)
  rw [ew,show 18*(233327042583225163207+984770902183611232881*n)+5-1=2*(2099943383249026468865+8862938119652501095929*n)
      by clear * - n;omega,double_label inv]
  refine p0.trans (p1.symm.trans (p2.symm.trans ?_))
  exact interval inv paid (by positivity) (by clear * - n;omega)

theorem close {j q g h t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^5*q) (run : 3^(5+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (len : h=10 ∨ h=12) : Q P (b9 j) := by
  have large : 9≤h := by clear * - len;omega
  by_cases div : 4 ∣ w
  · exact B09QuarterRay.quarter inv paid scale run entry out (by decide) (by decide) large div
  by_cases odd : w%2=1
  · refine B09QuarterRay.close inv paid scale run entry out (by decide) (by decide) large ?_
    rcases len with rfl|rfl
    · exact odd10 inv paid scale run entry out odd
    · exact odd12 inv paid scale run entry out odd
  have cost : 6*(8^h*t)≤b9 j := by
    unfold b9
    norm_num at scale run
    linarith only [scale,run,entry,Nat.zero_le j]
  have p := B09QuarterRay.upper inv paid out large cost
  rw [B09TritEscape.first_arm inv scale run,B09TritEscape.left inv entry out,
      B09Reentry.arm inv paid scale run entry large (by decide)]
  obtain ⟨m,hm⟩ : ∃ m, w=2+4*m := ⟨w/4,by clear * - div odd;omega⟩
  rw [show 2*w+1=5+2^3*1*m by clear * - hm;omega,
    nf inv 3 5 1 2 3 m (by decide +kernel)] at p
  rw [show w=2+2^2*1*m by clear * - hm;omega,
    nf inv 2 2 1 2 3 m (by decide +kernel)]
  exact p

#print axioms close
end CollatzConjecture.B09FiveEven
