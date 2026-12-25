import Collatz.Community.Ledger.B09OddReturn

/-! Returning to the first nine bits of the expansion forces a smaller representative.
All lengths use the same three earlier comparisons. -/
namespace CollatzConjecture.B09PulseCollapse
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

private theorem loop (h a : ℕ) (ha : 0<a) :
    P (8^h*a-7) ↔ P (9^h*a-7) := by
  induction h generalizing a with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',Nat.mul_assoc,pow_succ,Nat.mul_assoc]
    refine Iff.trans ?_ (ih (9*a) (by omega))
    rw [show 8^h*(9*a)=9*(8^h*a) by ring]
    have pos : 0<8^h*a := by positivity
    obtain ⟨t,ht⟩ : ∃ t, 8^h*a=t+1 := ⟨8^h*a-1,by omega⟩
    rw [ht,show 8*(t+1)-7=1+2^3*1*t by omega,
        nf inv 3 1 1 2 9 t (by decide +kernel),
        show 9*(t+1)-7=2+9*t by omega]

private theorem origin {B u : ℕ} (paid : Paid P B)
    (pos : 0<u) (price : 3623878656*u-44<B) :
    P (516560652*u-7) ↔ P (774840978*u-7) := by
  obtain ⟨t,rfl⟩ : ∃ t, u=t+1 := ⟨u-1,by omega⟩
  have p := paid (3623878612+3623878656*t) (by omega) (by unfold Bottom;omega) (by omega)
  have q := paid (2415919060+2415919104*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(3623878612+3623878656*t)-1=32614907507+2^26*486*t by omega,
      show 3623878612+3623878656*t=3623878612+2^27*27*t by omega,
      nf inv 27 3623878612 27 282429536480 282429536481 t (by decide +kernel),
      nf inv 26 32614907507 486 774840971 774840978 t (by decide +kernel)] at p
  rw [show 9*(2415919060+2415919104*t)-1=21743271539+2^26*324*t by omega,
      show 2415919060+2415919104*t=2415919060+2^28*9*t by omega,
      nf inv 28 2415919060 9 282429536480 282429536481 t (by decide +kernel),
      nf inv 26 21743271539 324 516560645 516560652 t (by decide +kernel)] at q
  rw [show 516560652*(t+1)-7=516560645+516560652*t by omega,
      show 774840978*(t+1)-7=774840971+774840978*t by omega]
  exact q.symm.trans p

theorem gap {B h t : ℕ} (paid : Paid P B) (pos : 0<t)
    (price : 3623878656*(8^h*t)-44<B) :
    P (516560652*(9^h*t)-7) ↔ P (774840978*(9^h*t)-7) := by
  have e := origin inv paid (by positivity) price
  have aux (k : ℕ) (pk : 0<k) : P (k*(8^h*t)-7) ↔ P (k*(9^h*t)-7) := by
    rw [show k*(8^h*t)=8^h*(k*t) by ring,show k*(9^h*t)=9^h*(k*t) by ring]
    exact loop inv _ _ (by positivity)
  rw [←aux 516560652 (by decide),←aux 774840978 (by decide)]
  exact e

private theorem finish {B v w z : ℕ} (paid : Paid P B)
    (eq : 8*w+5=31381059609*v) (res : 9*w+25=512*z)
    (price : 679477248*v-44<B)
    (link : P (516560652*v-7) ↔ P (774840978*v-7)) : P w ↔ P z := by
  have hv : v%4096=773 := by
    have h : 282429536481*v+155=4096*z := by linarith only [eq,res]
    have a : 282429536481*v +155 ≡ 0 [MOD 4096] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨z,h⟩
    have d : 282429536481*v ≡ 282429536481*773 [MOD 4096] :=
      Nat.ModEq.add_right_cancel (Nat.ModEq.refl 155) (a.trans (by decide +kernel))
    have e : v ≡ 773 [MOD 4096] :=
      Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 4096 282429536481) d
    exact e
  obtain ⟨n,rfl⟩ : ∃ n, v=773+4096*n := ⟨v/4096,by clear * - hv;omega⟩
  have hw : w=3032194884719+2^9*31381059609*n := by linarith only [eq]
  have hz : z=53300300708+282429536481*n := by linarith only [res,hw]
  clear eq res hv
  have p := paid (525235912660+2^35*81*n) (by positivity)
    (by clear * - n; unfold Bottom;omega) (by clear * - price;omega)
  clear price
  rw [show 9*(525235912660+2^35*81*n)-1=4727123213939+2^35*729*n by omega,
      nf inv 35 525235912660 81 12951973072037 68630377364883 n (by decide +kernel),
      nf inv 35 4727123213939 729 5922255635 31381059609 n (by decide +kernel)] at p
  rw [show 516560652*(773+4096*n)-7=399301383989+2^14*129140163*n by omega,
      show 774840978*(773+4096*n)-7=598952075987+2^13*387420489*n by omega,
      nf inv 14 399301383989 129140163 5922255635 31381059609 n (by decide +kernel),
      nf inv 13 598952075987 387420489 53300300708 282429536481 n (by decide +kernel)] at link
  rw [hw,hz,
      nf inv 9 3032194884719 31381059609 12951973072037 68630377364883 n (by decide +kernel)]
  exact p.trans link

theorem collapse {B g h t w z : ℕ} (paid : Paid P B)
    (entry : 9*g+25=256*(8^(9+h)*t)) (out : 8*w+5=81*(9^(9+h)*t))
    (res : 9*w+25=512*z) (before : g≤B) (after : 87*w≤500*B) :
    (P w ↔ P z) ∧ 56*z<w := by
  rw [pow_add, Nat.mul_assoc] at entry out

  have pos : 0<t := by
    by_contra! h
    rw [show t=0 by clear * - h;omega,mul_zero,mul_zero] at out
    clear * - out
    omega
  have v : 0<9^h*t := by positivity
  refine ⟨finish inv paid (v:=9^h*t) (by linarith only [out]) res
    (by
      have less : 679477248*(9^h*t)<B+44 := by linarith only [out,after]
      have posB : 0<B := by linarith only [v,out,after]
      clear * - less posB
      omega)
    (gap inv paid pos (by
      have less : 3623878656*(8^h*t)<B+44 := by linarith only [entry,before]
      have posB : 0<B := by linarith only [v,out,after]
      clear * - less posB
      omega)),
      by linarith only [v,out,res]⟩
omit inv in
theorem funding {j b q g h t w : ℕ}
    (scale : 48341+59049*j=2^b*q) (lo : b≤6) (small : 48341+59049*j<2^71)
    (run : 3^(b+1)*q+1=8*g) (entry : 9*g+25=256*(8^(9+h)*t))
    (out : 8*w+5=81*(9^(9+h)*t)) :
    g≤b9 j ∧ 87*w≤500*b9 j := by
  have mult (a n : ℕ) (le : a≤n) :
      3^(a+1)*2^n ≤ 3^(n+1)*2^a := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    calc
      _ = 3^(a+1)*2^a*2^d := by rw [pow_add 2 a d];ring
      _ ≤ 3^(a+1)*2^a*3^d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)
      _ = _ := by rw [show a+d+1=a+1+d by omega,pow_add 3 (a+1) d];ring
  have bound := Nat.mul_le_mul_right q (mult _ _ lo)
  rw [mul_right_comm _ _ q,mul_assoc (3^(6+1)),←scale] at bound
  norm_num at bound
  have ht : 0<t := by
    by_contra! he
    rw [show t=0 by clear * - he;omega,mul_zero,mul_zero] at out
    clear * - out
    omega
  have hh : h≤13 := by
    by_contra! he
    have order : 8^23 ≤ 8^(9+h)*t := by
      simpa using Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0<8) (show 23≤9+h by clear * - he;omega)) ht
    norm_num at order small
    linarith only [bound,run,entry,order,small]
  have mult2 : 9^h*8^13≤9^13*8^h := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hh
    rw [hd,pow_add,pow_add]
    calc
      _ = 9^h*8^h*8^d := by ring
      _ ≤ 9^h*8^h*9^d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)
      _ = _ := by ring
  have link := Nat.mul_le_mul_right t mult2
  rw [mul_right_comm,mul_assoc (9^13)] at link
  rw [pow_add, Nat.mul_assoc] at entry out
  unfold b9
  norm_num at entry out link
  constructor <;> linarith only [bound,run,entry,out,link,Nat.zero_le j]

theorem finite {j b q g h t w z : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (lo : b≤6) (small : 48341+59049*j<2^71)
    (run : 3^(b+1)*q+1=8*g) (entry : 9*g+25=256*(8^(9+h)*t))
    (out : 8*w+5=81*(9^(9+h)*t)) (res : 9*w+25=512*z) :
    (P w ↔ P z) ∧ 56*z<w := by
  obtain ⟨before,after⟩ := funding scale lo small run entry out
  exact collapse inv paid entry out res before after
#print axioms finite

#print axioms collapse
end CollatzConjecture.B09PulseCollapse
