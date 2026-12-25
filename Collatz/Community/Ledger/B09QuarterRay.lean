import Collatz.Community.Ledger.B09ShallowRight
import Collatz.Community.Ledger.B09Unified
import Collatz.Community.Ledger.B09Ray

/-! Extend the C9 QuarterFull fork through b=10 with c=6X-14.
The affine transport, fork and final quarter substitution are adapted from
B09QuarterFull. Both arms use B09Ray.ray, so this standalone proof does
not require the larger interval of n-340e5c2e4c. See n-f3c71f8178.
The last theorem combines this with C8's neighbor at b=8. -/
namespace CollatzConjecture.B09QuarterRay
open AdjacentSmoothTransport B09BottomDescent B09TritEscape
set_option autoImplicit false
set_option maxHeartbeats 600000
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



omit inv in
private theorem residue {X g : ℕ} (entry : 9*g+25=256*X) (ax : 16 ∣ X) :
    Bottom (6*X-14) := by
  have ax3 : X%3=1 := by
    have be := congrArg (fun z : ℕ => z%3) entry
    change (9*g+25)%3=(256*X)%3 at be
    rw [Nat.add_mod,Nat.mul_mod 9,Nat.mul_mod 256] at be
    norm_num at be
    simpa using be.symm
  clear entry
  obtain ⟨y,rfl⟩ := ax
  rw [Nat.mul_mod,show 16%3=1 by decide,one_mul,Nat.mod_mod] at ax3
  obtain ⟨k,hk⟩ : ∃ k, y=1+3*k := ⟨y/3,by omega⟩
  refine Or.inr (Or.inr ?_)
  rw [hk,show 6*(16*(1+3*k))-14=82+288*k by omega,Nat.add_mul_mod_self_left]

private theorem right (n : ℕ) :
    P (9*(6*(2^17*(n+1))-14)-1) ↔ P (2^10*(n+1)-1) := by
  rw [shortcutLabel_two_pow_mul_sub_one inv,
      show 9*(6*(2^17*(n+1))-14)-1=7077761+2^18*27*n by omega,
      nf inv 18 7077761 27 59048 59049 n (by decide +kernel)]
  rw [show 3^10*(n+1)-1=59048+59049*n by omega]

private theorem left (a : ℕ) :
    P (6*(8*(1+a))-14) ↔ P (27*(1+a)-7) := by
  rw [show 6*(8*(1+a))-14=34+2^4*3*a by omega,
      nf inv 4 34 3 20 27 a (by decide +kernel),show 27*(1+a)-7=20+27*a by omega]

private theorem address {B X Y g Z : ℕ} (paid : Paid P B)
    (pos : 0<Y) (cut : X=8*Y) (entry : 9*g+25=256*X)
    (dv : 2^17 ∣ X) (price : 6*X≤B) (splitX : X=128*Z) (ray : P (Z-1) ↔ P 1) :
    P (27*Y-7) ↔ P 1 := by
  have p := paid (6*X-14) (by clear * - pos cut;omega)
    (residue entry (dvd_trans (by decide : 16 ∣ (2:ℕ)^17) dv)) (by clear * - price cut pos;omega)
  have l : P (6*X-14) ↔ P (27*Y-7) := by
    obtain ⟨a,ha⟩ : ∃ a, Y=1+a := ⟨Y-1,by clear * - pos;omega⟩
    rw [cut,ha]
    exact left inv a
  obtain ⟨u,hu⟩ := dv
  obtain ⟨n,hn⟩ : ∃ n, X=2^17*(n+1) := ⟨u-1,by clear * - hu cut pos;omega⟩
  refine l.symm.trans (p.trans ?_)
  rw [hn,right inv]
  have ee : 2^10*(n+1)=Z := by clear * - hn splitX;omega
  rw [ee]
  exact ray

theorem small {B h t w g : ℕ} (paid : Paid P B)
    (out : 8*w+5=81*(9^h*t)) (large : 8≤h) (entry : 9*g+25=256*(8*(8^h*t))) (price : 6*(8*(8^h*t))≤B) :
    P w ↔ P 1 := by
  have ht : 0<t := by by_contra! he; rw [show t=0 by omega,mul_zero,mul_zero] at out;omega
  have res : t%8=5 := by
    have a : 9^h%8=1 := by rw [Nat.pow_mod];simp
    have p := congrArg (fun n : ℕ => n%8) out
    change (8*w+5)%8=(81*(9^h*t))%8 at p
    rw [Nat.mul_mod 81, Nat.mul_mod (9^h),a,one_mul,show 81%8=1 by decide,one_mul] at p
    clear * - p;omega
  obtain ⟨s,hs⟩ : ∃ s, w+1=3*s := ⟨(w+1)/3,by clear * - out;omega⟩
  have e : w=3*s-1 := by omega
  have shift : 8^h*t=2^(3*h)*t := by rw [pow_mul];rfl
  have eq : 8^h*t=16*(2^(3*h-4)*t) := by
    rw [shift,←Nat.mul_assoc,show (16:ℕ)=2^4 by decide,←pow_add,show 4+(3*h-4)=3*h by omega]
  have billed : 162*(2^(3*h-4)*t)≤B := by
    rw [eq] at price
    clear * - price
    omega
  have est : 162*(2^(2*h+4)*t)≤B := by
    have rel : 162*(2^(2*h+4)*t)≤162*(2^(3*h-4)*t) :=
      Nat.mul_le_mul_left 162 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    exact rel.trans billed
  rcases B09Transfer.fork inv (w:=s) (by omega) with f|f
  · rw [e,f]
    have r := loop inv h (27*t) (by positivity)
    rw [show 8^h*(27*t)=27*(8^h*t) by ring,
      show 9^h*(27*t)=27*(9^h*t) by ring,
      show 27*(9^h*t)-7=2^3*(s-1) by clear * - out hs;omega,
      shortcutLabel_two_pow_mul inv] at r
    have dv : 2^17 ∣ 8*(8^h*t) := by
      rw [shift]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _) _
    rw [←r]
    have splitX : 8*(8^h*t)=128*(2^(3*h-4)*t) := by rw [eq,←Nat.mul_assoc]
    have ray := B09Ray.ray inv paid res (L:=3*h-4) (by omega) billed
    exact address inv (X:=8*(8^h*t)) (Y:=8^h*t) (g:=g) paid (by positivity) rfl entry dv price splitX ray
  · refine Iff.trans ?_ (B09Ray.ray inv paid res (L:=2*h+4) (by omega) est)
    rw [e,f,shortcutLabel_two_pow_mul_sub_one inv,
      show 3^(2*h+4)*t=81*(9^h*t) by rw [pow_add,pow_mul];ring,
      ←out,show 8*w+5-1=2^2*(2*w+1) by omega,
      shortcutLabel_two_pow_mul inv]
    exact (odd_label inv (x:=2*w+1) (y:=9*s-1) (by omega) (by omega)).symm


omit inv in
private theorem until_ten {j b q g h t : ℕ} (scale : 48341+59049*j=2^b*q)
    (run : 3^(b+1)*q+1=8*g) (entry : 9*g+25=256*(8^h*t)) (high : b≤10) :
    6*(8^h*t)≤b9 j := by
  have a : 3^(b+1)≤173*2^b := by interval_cases b <;> decide
  have f := Nat.mul_le_mul_right q a
  rw [Nat.mul_assoc 173,←scale] at f
  unfold b9
  clear * - f run entry
  omega

/-- Use at any signed entrance, including a second expansion. -/
theorem quarterAt {B g h t w : ℕ} (paid : Paid P B)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (large : 9≤h) (p : 6*(8^h*t)≤B) (div : 4 ∣ w) : P w ↔ P 1 := by
  obtain ⟨m,rfl⟩ : ∃ m, h=m+1 := ⟨h-1,by omega⟩
  rw [pow_succ',Nat.mul_assoc] at p
  rw [pow_succ', Nat.mul_assoc] at out
  obtain ⟨n,hn⟩ : ∃ n, w=32+36*n := ⟨w/36,by clear * - out div;omega⟩
  have qout : 8*(3+4*n)+5=81*(9^m*t) := by clear * - out hn;omega
  rw [pow_succ',Nat.mul_assoc] at entry
  refine Iff.trans ?_ (small inv (g:=g) paid qout (by omega) entry p)
  rw [hn,show 32+36*n=2^2*(8+9*n) by omega,shortcutLabel_two_pow_mul inv,
      show 3+4*n=3+2^2*1*n by omega,nf inv 2 3 1 8 9 n (by decide +kernel)]

theorem upper {B h t w : ℕ} (paid : Paid P B)
    (out : 8*w+5=81*(9^h*t)) (large : 9≤h)
    (price : 6*(8^h*t)≤B) : P (2*w+1) ↔ P 1 := by
  have res : t%8=5 := by
    have a : 9^h%8=1 := by rw [Nat.pow_mod];simp
    have p := congrArg (fun n : ℕ => n%8) out
    change (8*w+5)%8=(81*(9^h*t))%8 at p
    rw [Nat.mul_mod 81, Nat.mul_mod (9^h),a,one_mul,show 81%8=1 by decide,one_mul] at p
    clear * - p;omega
  have est : 162*(2^(2*h+4)*t)≤B := by
    have rel : 162*(2^(2*h+4)*t)≤162*(2^(3*h-5)*t) :=
      Nat.mul_le_mul_left 162 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    have eq : 8^h*t=32*(2^(3*h-5)*t) := by
      rw [show 8^h=2^(3*h) by rw [pow_mul];rfl,←Nat.mul_assoc,show (32:ℕ)=2^5 by decide,
        ←pow_add,show 5+(3*h-5)=3*h by omega]
    rw [eq] at price
    clear * - price rel
    omega
  have u := B09Ray.ray inv paid res (L:=2*h+4) (by omega) est
  rw [shortcutLabel_two_pow_mul_sub_one inv,
      show 3^(2*h+4)*t=81*(9^h*t) by rw [pow_add,pow_mul];ring,
      ←out,show 8*w+5-1=2^2*(2*w+1) by omega,
      shortcutLabel_two_pow_mul inv] at u
  exact u

private theorem combine {w : ℕ} (tri : w%3=2) (skip : ¬4 ∣ w)
    (near : P (w-1) ↔ P 1) (up : P (2*w+1) ↔ P 1) : P w ↔ P 1 := by
  by_cases odd : w%2=1
  · obtain ⟨s,e⟩ : ∃ s, w=3*s-1 ∧ 0<s := ⟨(w+1)/3,by omega,by omega⟩
    rcases B09Transfer.fork inv e.2 with l|r
    · refine (show P w ↔ P (s-1) by rw [e.1];exact l).trans (Iff.trans ?_ near)
      have eq : shortcutStep (s-1)=shortcutStep (w-1) := by
        simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
      exact (inv _).trans ((iff_of_eq (congrArg P eq)).trans (inv _).symm)
    · refine (show P w ↔ P (9*s-1) by rw [e.1];exact r).trans (Iff.trans ?_ up)
      exact (odd_label inv (x:=2*w+1) (y:=9*s-1) (by omega) (by omega)).symm
  · have eq : 2*shortcutStep (shortcutStep w)=shortcutStep (shortcutStep (2*w+1)) := by
      simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
    exact ((inv _).trans (inv _)).trans ((double_label inv _).symm.trans
      ((iff_of_eq (congrArg P eq)).trans (((inv _).trans (inv _)).symm.trans up)))

/-- In particular take g=v from C8's second expansion in E_h F E_k.
The proof uses only the price of the current expansion, with no depth cap. -/
theorem exitAt {B g h t w : ℕ} (paid : Paid P B)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (large : 9≤h) (price : 6*(8^h*t)≤B) (near : P (w-1) ↔ P 1) : P w ↔ P 1 := by
  by_cases div : 4 ∣ w
  · exact quarterAt inv paid entry out large price div
  exact combine inv (by clear * - out;omega) div near (upper inv paid out large price)

theorem quarter {j b q g h t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (low : 2≤b) (high : b≤10) (large : 9≤h) (div : 4 ∣ w) :
    Q P (b9 j) := by
  have right : P (48341+59049*j) ↔ P 1 := by
    by_cases e : b≤5
    · exact B09ShallowRight.right inv paid scale run entry large low e
    apply B09ArbitraryClock.six_right inv paid
    rw [scale]
    exact dvd_mul_of_dvd_left (show 2^6 ∣ 2^b from pow_dvd_pow 2 (by omega)) _
  rw [B09TritEscape.first_arm inv scale run, B09TritEscape.left inv entry out, right]
  exact quarterAt inv paid entry out large (until_ten scale run entry high) div

theorem close {j b q g h t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (low : 2≤b) (high : b≤10) (large : 9≤h) (near : P (w-1) ↔ P 1) :
    Q P (b9 j) := by
  have right : P (48341+59049*j) ↔ P 1 := by
    by_cases e : b≤5
    · exact B09ShallowRight.right inv paid scale run entry large low e
    apply B09ArbitraryClock.six_right inv paid
    rw [scale]
    exact dvd_mul_of_dvd_left (show 2^6 ∣ 2^b from pow_dvd_pow 2 (by omega)) _
  rw [B09TritEscape.first_arm inv scale run,B09TritEscape.left inv entry out,right]
  exact exitAt inv paid entry out large (until_ten scale run entry high) near

/- C8's depth-eight neighbor d = (8W-4)/3 on the fixed j progression. -/
private theorem loop5 (d a : ℕ) (ha : 0<a) :
    P (8^d*a-5) ↔ P (9^d*a-5) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',Nat.mul_assoc,pow_succ,Nat.mul_assoc]
    refine Iff.trans ?_ (ih (9*a) (by omega))
    rw [show 8^d*(9*a)=9*(8^d*a) by ring]
    have pos : 0<8^d*a := by positivity
    obtain ⟨t,ht⟩ : ∃ t, 8^d*a=t+1 := ⟨8^d*a-1,by omega⟩
    rw [ht,show 8*(t+1)-5=3+8*t by omega,show 9*(t+1)-5=4+9*t by omega]
    exact shortcutLabel_add_mul_of_eq (k:=3) (c:=2) (u:=1) inv
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) t

omit inv in
private theorem congruenceJ {j R : ℕ}
    (eq : 10460353203*j+8563516631=70368744177664*R) :
    ∃ n,j=13909164136627+70368744177664*n ∧ R=2067605033+10460353203*n := by
  have hj : j ≡ 13909164136627 [MOD 70368744177664] := by
    apply Nat.ModEq.cancel_left_of_coprime
      (((show Nat.Coprime 2 3 by decide).pow_left 46).pow_right 21 : Nat.Coprime 70368744177664 10460353203)
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 8563516631)
    rw [eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans (by decide +kernel)
  obtain ⟨n,hn⟩ : ∃ n,j=13909164136627+70368744177664*n :=
    ⟨j/70368744177664,by rw [←show j%70368744177664=13909164136627 from hj]; exact (Nat.mod_add_div _ _).symm⟩
  have hR : R=2067605033+10460353203*n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<70368744177664 by decide)
    rw [←eq,hn];ring
  exact ⟨n,hn,hR⟩

private theorem origin {j R : ℕ} (paid : Paid P (b9 j))
    (eq : 10460353203*j+8563516631=70368744177664*R) :
    P (3^21*R-5) ↔ P 1 := by
  obtain ⟨n,hn,hR⟩ := congruenceJ eq
  have edge := paid (2190192621609962836+2^49*19683*n) (by positivity)
    (Or.inr (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide))))
    (by unfold b9;rw [hn];clear * - n;omega)
  have l := shortcutLabel_add_mul_of_eq (k:=49) (c:=19) (u:=19683)
    (r:=2190192621609962836) (y:=4521852207173) (β:=2^49*19683) (γ:=3^28)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) n
  have r := shortcutLabel_add_mul_of_eq (k:=49) (c:=31) (u:=177147)
    (r:=19711733594489665523) (y:=21627878929480470694) (β:=2^49*177147) (γ:=3^42)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) n
  rw [show 9*(2190192621609962836+2^49*19683*n)-1=19711733594489665523+2^49*177147*n by
        clear * - n;omega,l,r] at edge
  rw [hR,show 3^21*(2067605033+10460353203*n)-5=21627878929480470694+3^42*n by clear * - n;omega]
  exact edge.symm.trans (B09BottomDescent.interval inv paid (by positivity)
    (by unfold b9;rw [hn];clear * - n;omega))


private theorem finalStep {w A : ℕ} (e : 8*w+5=3*A)
    (a : P (A-5) ↔ P 1) : P (w-1) ↔ P 1 := by
  obtain ⟨v,hv⟩ : ∃ v,A-5=2*v := ⟨(A-5)/2,by omega⟩
  rw [hv,double_label inv] at a
  have b := odd_label inv (x:=v) (y:=2*(w-1)) (by omega) (by omega)
  rw [double_label inv] at b
  exact b.symm.trans a

omit inv in
private theorem scaleEq {j q g R : ℕ}
    (scale : 48341+59049*j=256*q) (run : 19683*q+1=8*g)
    (entry : 9*g+25=34359738368*R) :
    10460353203*j+8563516631=70368744177664*R := by
  calc
    _ = 177147*(48341+59049*j)+209*256 := by ring
    _ = 256*(9*(19683*q+1)+200) := by rw [scale];ring
    _ = 2048*(9*g+25) := by rw [run];ring
    _ = _ := by rw [entry];ring

omit inv in
private theorem tpositive {w h t : ℕ} (out : 8*w+5=81*(9^h*t)) : 0<t := by
  cases t with
  | zero => simp only [Nat.mul_zero] at out;omega
  | succ t => exact Nat.succ_pos _

private theorem reach {j d t w : ℕ} (paid : Paid P (b9 j))
    (eq : 10460353203*j+8563516631=70368744177664*(8^d*t))
    (out : 8*w+5=81*(9^9*(9^d*t))) (tp : 0<t) : P (w-1) ↔ P 1 := by
  have a := origin inv paid eq
  have hp : 0<3^21*t := Nat.mul_pos (by decide) tp
  rw [show 3^21*(8^d*t)=8^d*(3^21*t) by ring,loop5 inv d (3^21*t) hp] at a
  exact finalStep inv (by rw [out];ring) a

theorem signed {j q g h t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^8*q) (run : 3^(8+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (large : 9≤h) : Q P (b9 j) := by
  refine close inv paid scale run entry out (by decide) (by decide) large ?_
  have tp := tpositive out
  obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le large
  rw [ed,pow_add,Nat.mul_assoc] at entry out
  rw [←Nat.mul_assoc 256] at entry
  exact reach inv paid (scaleEq (R:=8^d*t) scale run entry) out tp

end CollatzConjecture.B09QuarterRay
