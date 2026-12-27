import Collatz.Community.Ledger.B09Reentry

/-! The first contraction pays a 3v-11 representative. The next signed
expansion transports it to the neighbor of its output. -/
namespace CollatzConjecture.B09MixedNeighbor
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t


private theorem advance (m a : ℕ) (ha : 5≤a) :
    P (8^m*a-5) ↔ P (9^m*a-5) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Nat.mul_assoc,pow_succ,Nat.mul_assoc]
    refine Iff.trans ?_ (ih (9*a) (by omega))
    have hp : 0<8^m*a := by
      have : 0<a := by omega
      positivity
    obtain ⟨x,hx⟩ : ∃ x, 8^m*a=x+1 := ⟨8^m*a-1,by omega⟩
    rw [show 8^m*(9*a)=9*(8^m*a) by ring,hx,
      show 8*(x+1)-5=3+2^3*1*x by omega,
      nf inv 3 3 1 4 9 x (by decide +kernel),
      show 9*(x+1)-5=4+9*x by omega]


omit inv in
private theorem cap {b : ℕ} (hi : b≤15) : 3^(b+1)≤1320*2^b := by
  have grow : 3^(b+1)*2^(15-b)≤3^16 := by
    calc
      _ ≤ 3^(b+1)*3^(15-b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3^16 := by rw [←pow_add,show b+1+(15-b)=16 by omega]
  apply le_of_mul_le_mul_right _ (show 0<2^(15-b) by positivity)
  rw [Nat.mul_assoc 1320,←pow_add,Nat.add_sub_of_le hi]
  exact grow.trans (by decide)

/-- This comparison is available before fixing either expansion length. -/
theorem paid_link {j b q g X : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*X) (lo : 3≤b) (hi : b≤15) :
    P (4*X-5) ↔ P X := by
  have trit : 3^4 ∣ 3^(b+1)*q :=
    dvd_mul_of_dvd_left (pow_dvd_pow 3 (show 4≤b+1 by omega)) q
  obtain ⟨u,hu⟩ := trit
  have rel : 81*u+1=8*g := by rw [hu] at run; exact run
  have e : 2048*X=729*u+209 := by clear * - rel entry; omega
  have res : X ≡ 481 [MOD 729] := by
    apply Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 729 2048 by decide)
    unfold Nat.ModEq
    rw [e,Nat.add_comm (729*u),Nat.add_mul_mod_self_left]
  unfold Nat.ModEq at res
  have hx : X=481+729*(X/729) := by
    have f := Nat.mod_add_div X 729
    rw [res] at f
    exact f.symm
  generalize X/729=n at hx
  have fg := Nat.mul_le_mul_right q (cap hi)
  rw [Nat.mul_assoc 1320,←scale] at fg
  have cost : 379+2^5*18*n<b9 j := by
    unfold b9
    linarith only [fg,run,entry,hx,Nat.zero_le j]
  have p := paid (379+2^5*18*n) (by positivity) (by clear * - n;unfold Bottom;omega) cost
  rw [show 9*(379+2^5*18*n)-1=3410+2^4*324*n by omega,
    nf inv 5 379 18 962 1458 n (by decide +kernel),
    nf inv 4 3410 324 1919 2916 n (by decide +kernel),
    show 962+1458*n=2*X by clear * - hx;omega,double_label inv,
    show 1919+2916*n=4*X-5 by clear * - hx;omega] at p
  exact p.symm

theorem first {j b q g h t w v : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 3≤b) (hi : b≤15) (large : 9≤h) (step : 3*w+1=8*v) :
    P (3*v-11) ↔ P 1 := by
  have ht : 0<t := by
    by_contra! e
    rw [show t=0 by omega,mul_zero] at out
    omega
  have fg := Nat.mul_le_mul_right q (cap hi)
  rw [Nat.mul_assoc 1320,←scale] at fg
  have est := Nat.mul_le_mul_right t (Nat.pow_le_pow_right (show 0<8 by decide) large)
  have low : 2048*t<b9 j := by
    unfold b9
    linarith only [fg,run,entry,est,Nat.zero_le j]
  have paidT := interval inv paid ht low
  have p := paid_link inv paid scale run entry lo hi
  have eq : P (8^h*t) ↔ P 1 := by
    rw [show 8^h*t=2^(3*h)*t by rw [pow_mul];rfl,shortcutLabel_two_pow_mul inv]
    exact paidT
  have u : 5≤4*t := by
    by_contra! a
    have e : t=1 := by omega
    have h9 : 9^h%8=1 := by rw [Nat.pow_mod];simp
    rw [e,mul_one] at out
    clear * - h9 out
    omega
  rw [show 4*(8^h*t)=8^h*(4*t) by ring,advance inv h (4*t) u,
      show 9^h*(4*t)=4*(9^h*t) by ring] at p
  obtain ⟨m,hm⟩ : ∃ m, 9^h*t=29+64*m :=
    ⟨(9^h*t)/64,by clear * - out step;omega⟩
  rw [show 4*(9^h*t)-5=111+2^8*1*m by clear * - hm;omega,
      nf inv 8 111 1 319 729 m (by decide +kernel),
      show 319+729*m=3*v-11 by clear * - out step hm;omega] at p
  exact p.trans eq

/-- A signed expansion of arbitrary second length converts 3v-11 into
the label at the immediate predecessor of its output. -/
theorem second {v k a y : ℕ} (entry : 9*v+25=256*(8^k*a))
    (out : 8*y+5=81*(9^k*a)) : P (3*v-11) ↔ P (y-1) := by
  have ha : 0<a := by
    by_contra! e
    rw [show a=0 by omega,mul_zero] at out
    omega
  have div : 256 ∣ 9*v+25 := ⟨8^k*a,entry⟩
  have h0 : v ≡ 111 [MOD 256] :=
    Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 256 9 by decide)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 25)
        ((Nat.modEq_zero_iff_dvd.mpr div).trans (by decide : 0 ≡ 9*111+25 [MOD 256])))
  unfold Nat.ModEq at h0
  obtain ⟨u,hu⟩ : ∃ u, v=111+256*u := ⟨v/256,by clear * - h0;omega⟩
  have start : 91+216*u=8^(k+1)*(3*a)-5 := by
    rw [pow_succ',show 8*8^k*(3*a)=24*(8^k*a) by ring]
    clear * - entry hu
    omega
  have large : 5≤3*a := by
    by_contra! h
    have e : a=1 := by omega
    have h9 : 9^k%8=1 := by rw [Nat.pow_mod];simp
    rw [e,mul_one] at out
    clear * - h9 out
    omega
  obtain ⟨m,hm⟩ : ∃ m, y=3*m+2 := ⟨y/3,by clear * - out;omega⟩
  have finish : 9^(k+1)*(3*a)-5=2+2^3*1*m := by
    rw [pow_succ',show 9*9^k*(3*a)=27*(9^k*a) by ring]
    clear * - out hm
    omega
  rw [show 3*v-11=322+2^5*24*u by clear * - hu;omega,
    nf inv 5 322 24 91 216 u (by decide +kernel),start,
    advance inv (k+1) (3*a) large,finish,
    nf inv 3 2 1 1 3 m (by decide +kernel),
    show y-1=1+3*m by clear * - hm;omega]

theorem twice {j b q g h t w v k a y : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 3≤b) (hi : b≤15) (large : 9≤h) (step : 3*w+1=8*v)
    (entry' : 9*v+25=256*(8^k*a)) (out' : 8*y+5=81*(9^k*a))
    (again : y%8=5) : Q P (b9 j) := by
  have p := first inv paid scale run entry out lo hi large step
  rw [second inv entry' out'] at p
  have f : P w ↔ P v := by
    obtain ⟨m,hm⟩ : ∃ m, w=5+8*m := ⟨w/8,by clear * - step;omega⟩
    rw [show w=5+2^3*1*m by clear * - hm;omega,
      nf inv 3 5 1 2 3 m (by decide +kernel),
      show v=2+3*m by clear * - step hm;omega]
  rw [B09TritEscape.first_arm inv scale run,B09TritEscape.left inv entry out,f,
      B09TritEscape.left inv entry' out',
      B09Reentry.arm inv paid scale run entry large (by omega)]
  obtain ⟨n,hn⟩ : ∃ n, y=5+8*n := ⟨y/8,by clear * - again;omega⟩
  rw [show y-1=4+2^3*1*n by clear * - hn;omega,nf inv 3 4 1 2 3 n (by decide +kernel)] at p
  rw [show y=5+2^3*1*n by clear * - hn;omega,nf inv 3 5 1 2 3 n (by decide +kernel)]
  exact p

#print axioms paid_link
#print axioms first
#print axioms second
#print axioms twice
end CollatzConjecture.B09MixedNeighbor
