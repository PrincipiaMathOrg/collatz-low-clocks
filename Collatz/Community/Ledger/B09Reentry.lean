import Collatz.Community.Ledger.B09Ray
import Collatz.Community.Ledger.B09ShallowRight
import Collatz.Community.Ledger.B09FirstSigned
import Collatz.Community.Ledger.B09AfterExpansion
import Collatz.Community.Ledger.B09DeepBound

/-! Forced reduction after a short signed expansion. The earlier-row assumption
remains in force. The smaller arguments need not themselves be earlier rows. -/
namespace CollatzConjecture.B09Reentry
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns B09TritEscape B09Carried
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem arm {j b q g t h : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (large : 9≤h) (lo : 2≤b) :
    P (48341+59049*j) ↔ P 1 := by
  by_cases h5 : b≤5
  · exact B09ShallowRight.right inv paid scale run entry large lo h5
  apply B09ArbitraryClock.six_right inv paid
  rw [scale]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 6≤b by omega)) q

omit inv in
private theorem price {j b q h g a d e : ℕ} (scale : 48341+59049*j=2^b*q)
    (run : 3^(b+1)*q+1=8*g) (entry : 9*g+25=256*(8^h*a))
    (split : d+e=2*h+4) (enough : 7*3^b ≤ 2^(h+e)*2^b) :
    162*(2^d*a)≤b9 j := by
  have identity : 2^(h+e)*(2048*(2^d*a))=432*(3^b*q)+3344 := by
    calc
      _ = 128*(256*(8^h*a)) := by
        rw [show 2^(h+e)*(2048*(2^d*a))=2048*(2^(h+(d+e))*a) by rw [pow_add,pow_add,pow_add]; ring,
            split,show (8:ℕ)^h=2^h*2^h*2^h by rw [←mul_pow,←mul_pow];norm_num,
            pow_add,pow_add,pow_mul'];ring
      _ = 432*(3^b*q)+3344 := by
        rw [←entry];rw [pow_succ,show 3^b*3*q=3*(3^b*q) by ring] at run;omega
  have aux : 7*(3^b*q) ≤ 2^(h+e)*(48341+59049*j) := by
    rw [scale,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right q enough
  have big : 7 ≤ 2^(h+e) := by
    have mul := (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) b)).trans enough
    exact le_of_mul_le_mul_right mul (by positivity)
  have exactH : 345*(48341+59049*j)+2650<70*b9 j := by unfold b9;omega
  have hpos : 0<2^(h+e) := by positivity
  have high := Nat.mul_lt_mul_of_pos_left exactH hpos
  rw [show 2^(h+e)*(345*(48341+59049*j)+2650)=345*(2^(h+e)*(48341+59049*j))+2650*2^(h+e) by ring,
    show 2^(h+e)*(70*b9 j)=70*(2^(h+e)*b9 j) by ring] at high
  apply le_of_mul_le_mul_left _ hpos
  have est : 2048*(2^(h+e)*(162*(2^d*a)))=162*(432*(3^b*q)+3344) := by
    rw [← identity]; ring
  clear * - high est aux big
  omega

omit inv in
private theorem digit {h w t : ℕ} (out : 8*w+5=81*(9^h*t)) : t%8=5 := by
  have a : 9^h%8=1 := by rw [Nat.pow_mod];simp
  have p := congrArg (fun n : ℕ => n%8) out
  change (8*w+5)%8=(81*(9^h*t))%8 at p
  rw [Nat.mul_mod 81, Nat.mul_mod (9^h),a,one_mul,show 81%8=1 by decide,one_mul] at p
  omega

omit inv in
private theorem enough {b h e l : ℕ} (large : 9≤h) (hi : b≤l)
    (init : 7*3^l ≤ 2^(9+e)*2^l) : 7*3^b ≤ 2^(h+e)*2^b := by
  apply le_of_mul_le_mul_right _ (show 0<2^(l-b) by positivity)
  rw [Nat.mul_assoc (2^(h+e)), ←pow_add,Nat.add_sub_of_le hi]
  calc
    _ ≤ 7*3^b*3^(l-b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 7*3^l := by rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hi]
    _ ≤ _ := init.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem transport {j b q h g t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 2≤b) (large : 9≤h) (room : 7*3^b ≤ 2^(h+3)*2^b)
    {n : ℕ} (chain : 8^n ∣ 5*w-1) :
    ∃ v u, v+1=3*u ∧ 8^n*(5*v-1)=3^n*(5*w-1) ∧
      (P u ↔ P 1) ∧ (Q P (b9 j) ↔ (P v ↔ P u)) := by
  have ht : 8*w+5=3^(2*h+1+1+2)*t := by
    rw [out,pow_add,pow_add,pow_add,pow_mul];ring
  obtain ⟨s,hs⟩ : ∃ s, w+1=3*s := ⟨(w+1)/3,by clear * - out;omega⟩
  obtain ⟨v,u,hu,eq,l,r⟩ := carry inv n hs chain
  have one : P u ↔ P 1 := by
    rw [←r,←seed inv ht hs,half inv (e:=1) (d:=2*h+1) ht]
    exact B09Ray.ray inv paid (digit out) (by omega) (price (e:=3) scale run entry (by omega) room)
  refine ⟨v,u,hu,eq,one,?_⟩
  rw [first_arm inv scale run,left inv entry out,l,arm inv paid scale run entry large lo,one]

theorem cheap {j b q h g a w k u : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*a)) (out : 8*w+5=81*(9^h*a))
    (lo : 2≤b) (large : 9≤h) (room : 7*3^b ≤ 2^(h+1)*2^b)
    (suffix : w+1=2^k*u) (res : 3^k*u%4=3) : Q P (b9 j) := by
  have ht : 8*w+5=3^(2*h+3+1)*a := by
    rw [out,pow_add,pow_add,pow_mul];ring
  rw [first_arm inv scale run,left inv entry out,hit inv ht suffix res,half inv (e:=0) (d:=2*h+3) ht]
  exact (B09Ray.ray inv paid (digit out) (by omega) (price (e:=1) scale run entry (by omega) room)).trans
    (arm inv paid scale run entry large lo).symm

theorem quarter_exit {j b q h g t w k x z : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 2≤b) (large : 9≤h) (room : 7*3^b ≤ 2^(h+3)*2^b)
    (div : w=4*z) (suffix : z+1=2^k*x) (res : 3^k*x%4=3) : Q P (b9 j) := by
  have ht : 8*w+5=3^(2*h+1+1+2)*t := by
    rw [out,pow_add,pow_add,pow_add,pow_mul];ring
  rw [first_arm inv scale run,left inv entry out,hit_quarter inv ht div suffix res,
      half inv (e:=1) (d:=2*h+1) ht]
  exact (B09Ray.ray inv paid (digit out) (by omega) (price (e:=3) scale run entry (by omega) room)).trans
    (arm inv paid scale run entry large lo).symm

theorem six_bits {j b q h g t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 1≤b) (hi : b≤12) (large : 9≤h) (rep : 64 ∣ 9*w+25) :
    Q P (b9 j) := by
  by_cases hb : b=1
  · subst b
    exact B09FirstSigned.close inv paid scale run ⟨_,entry⟩
  apply cheap inv paid scale run entry out (by omega) large
    (enough large hi (by decide)) (k:=4) (u:=(w+1)/16)
  · clear * - rep;omega
  · clear * - rep;omega

theorem smaller_pair {j b q h g t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 2≤b) (hi : b≤15) (large : 9≤h) (size : 48341+59049*j<2^71)
    {n : ℕ} (chain : 8^n ∣ 5*w-1) :
    ∃ v z, 8^n*(5*v-1)=3^n*(5*w-1) ∧ 0<z ∧ 500*z<463*g ∧
      ((6*z=v+1 ∧ (Q P (b9 j) ↔ Q P z)) ∨
       (2*z=v ∧ (Q P (b9 j) ↔ A P z))) := by
  obtain ⟨v,u,rel,e,_,eq⟩ := B09Reentry.transport inv paid scale run entry out lo large
    (enough large hi (by decide)) chain
  have hh := Nat.mul_le_mul_right (5*w-1) (Nat.pow_le_pow_left (show 3≤8 by decide) n)
  rw [←e] at hh
  have aux := le_of_mul_le_mul_left hh (show 0<8^n by positivity)
  obtain ⟨_,_,lt⟩ := B09AfterExpansion.after (by omega) size scale run large entry out
  rcases reduce inv rel with ⟨z,p,f,hz⟩|⟨z,p,f,hz⟩
  · exact ⟨v,z,e,p,by clear * - lt aux f p;omega,Or.inl ⟨f,eq.trans hz⟩⟩
  · exact ⟨v,z,e,p,by clear * - lt aux f p;omega,Or.inr ⟨f,eq.trans hz⟩⟩

theorem all_depths {j b q h g t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (large : 9≤h) (size : 48341+59049*j<2^71) :
    Q P (b9 j) ∨ ∃ z, 0<z ∧ 500*z<463*g ∧
      ((6*z=w+1 ∧ (Q P (b9 j) ↔ Q P z)) ∨
       (2*z=w ∧ (Q P (b9 j) ↔ A P z)) ∨
       (3*z+1=2*w ∧ 1000*z<868*g ∧ (Q P (b9 j) ↔ (P z ↔ P 1)))) := by
  by_cases bz : b=0
  · subst b
    simp only [pow_zero,one_mul] at scale
    norm_num at run
    exact Or.inl (B09Shallow.zero inv (v:=q/4) (by omega) (by omega))
  by_cases hb : b=1
  · subst b
    exact Or.inl (B09FirstSigned.close inv paid scale run ⟨_,entry⟩)
  right
  have low : 2≤b := by omega
  by_cases hi : b≤15
  · obtain ⟨v,z,e,p,l,d⟩ := smaller_pair inv paid scale run entry out low hi large size
      (n:=0) (by simp)
    simp only [pow_zero,one_mul] at e
    have eq : v=w := by clear * - e out;omega
    subst v
    exact ⟨z,p,l,d.imp_right Or.inl⟩
  obtain ⟨z,p,f,l,lab⟩ := B09DeepBound.predecessor inv (by omega) size scale run large entry out
  refine ⟨z,p,by clear * - l;omega,Or.inr (Or.inr ⟨f,l,?_⟩)⟩
  rw [first_arm inv scale run,left inv entry out,arm inv paid scale run entry large low,lab]

#print axioms six_bits
#print axioms all_depths
end CollatzConjecture.B09Reentry

/-! A size-based exit at any later signed prefix. -/
namespace CollatzConjecture.B09Terminal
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



theorem erase {B v : ℕ} (paid : Paid P B) (prefix27 : 2^27 ∣ 9*v+25)
    (cost : 46*v≤B) : P v ↔ P 1 := by
  obtain ⟨a,ha⟩ := prefix27
  obtain ⟨n,hv,he⟩ : ∃ n, v=29826159+2^27*n ∧ a=2+9*n := by
    have : 9*v+25=134217728*a := ha
    have h : a%9=2 := by
      have m := congrArg (fun x : ℕ => x%9) this
      change (9*v+25)%9=(134217728*a)%9 at m
      rw [Nat.mul_mod 134217728,show 134217728%9=8 by decide] at m
      clear * - m; omega
    have decomp : a=2+9*(a/9) := by simpa only [h] using (Nat.mod_add_div a 9).symm
    exact ⟨a/9,by linarith only [decomp,this],decomp⟩
  clear ha
  rw [hv] at cost
  have pos : 0<a := by clear * - he;omega
  have price : 162*(2^22*a)≤B := by linarith only [he,cost,Nat.zero_le n]
  have p := paid (1207959508+2^26*81*n) (by positivity) (by clear * - n;unfold Bottom;omega) (by linarith only [cost,Nat.zero_le n])
  rw [show 9*(1207959508+2^26*81*n)-1=10871635571+2^26*729*n by clear * - n;omega,
    nf inv 26 1207959508 81 62762119217 282429536481 n (by decide +kernel),
    nf inv 26 10871635571 729 258280319 1162261467 n (by decide +kernel)] at p
  refine Iff.trans ?_ (interval inv paid (n:=2^18*a-1) (by clear * - pos;omega) (by clear * - price pos;omega))
  have base : P v ↔ P (2^22*a-1) := by
    rw [hv,show 29826159+2^27*n=29826159+2^27*1*n by omega,
      nf inv 27 29826159 1 258280319 1162261467 n (by decide +kernel),
      shortcutLabel_two_pow_mul_sub_one inv,show 3^22*a-1=62762119217+282429536481*n by clear * - he;omega]
    exact p.symm
  rw [base]
  clear * - paid inv pos price
  rw [show 2^22*a-1=2^19*(8*a)-1 by omega,
    B09Ray.step inv paid (t:=8*a) (by omega) (by omega),
    show 2^18*(8*a)-1=2^21*a-1 by omega]
  rw [show 2^21*a-1=2^19*(4*a)-1 by omega,
    B09Ray.step inv paid (t:=4*a) (by omega) (by omega),
    show 2^18*(4*a)-1=2^20*a-1 by omega]
  rw [show 2^20*a-1=2^19*(2*a)-1 by omega,
    B09Ray.step inv paid (t:=2*a) (by omega) (by omega),
    show 2^18*(2*a)-1=2^19*a-1 by omega]
  rw [show 2^19*a-1=2^19*(1*a)-1 by omega,
    B09Ray.step inv paid (t:=1*a) (by omega) (by omega),
    show 2^18*(1*a)-1=2^18*a-1 by omega]

#print axioms erase

theorem later {j b q h g t w v : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 2≤b) (large : 9≤h) (related : P w ↔ P v)
    (prefix27 : 2^27 ∣ 9*v+25) (cost : 46*v≤b9 j) : Q P (b9 j) := by
  rw [B09TritEscape.first_arm inv scale run,B09TritEscape.left inv entry out,
      related,erase inv paid prefix27 cost]
  exact (B09Reentry.arm inv paid scale run entry large lo).symm

theorem after_any_word {j b q h g t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 2≤b) (large : 9≤h) (n : ℕ)
    (prefix27 : 2^27 ∣ 9*(shortcutStep^[n] w)+25)
    (cost : 46*(shortcutStep^[n] w)≤b9 j) : Q P (b9 j) := by
  have lab (k : ℕ) : P w ↔ P (shortcutStep^[k] w) := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (inv _)
  exact later inv paid scale run entry out lo large (lab n) prefix27 cost

#print axioms after_any_word
end CollatzConjecture.B09Terminal
