import Collatz.Community.Ledger.B09DepthThreeAll
import Collatz.Community.Ledger.B09RankFloor

/-! Depth four of the B09 signed return. Two earlier addresses carry
the 32X-7 arm to 2X, uniformly over the entire ternary progression.
Use B09DepthThreeAll.odd_link and the existing fork and quarter exits. -/
namespace CollatzConjecture.B09FourSigned
open AdjacentSmoothTransport B09BottomDescent B09TritEscape
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 430000
set_option exponentiation.threshold 8192

/-- Only fourteen ternary digits of X are needed. -/
theorem progression {j q X : ℕ} (scale : 48341+59049*j=16*q)
    (e : 2048*X=2187*q+209) :
    ∃ n, X=2481268+4782969*n := by
  have f : 32768*X=2187*48341+3344+4782969*(27*j) := by
    rw [show 32768*X=16*(2048*X) by ring,e,
      show 16*(2187*q+209)=2187*(16*q)+3344 by ring,←scale]; ring
  have r : X+4782969*(311*X)=2481268+4782969*(1003433+45395*27*j) := by
    rw [show X+4782969*(311*X)=45395*(32768*X) by ring,f];ring
  have m := congrArg (fun v : ℕ => v%4782969) r
  change (X+4782969*(311*X))%4782969=(2481268+4782969*(1003433+45395*27*j))%4782969 at m
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at m
  have d := Nat.mod_add_div X 4782969
  rw [m] at d
  exact ⟨X/4782969,d.symm⟩

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private def imagePair (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem liftPair (k a m x y n : ℕ) (h : imagePair k a m=(x,y)) :
    P (a+2^k*m*n) ↔ P (x+y*n) := by
  rw [←show (imagePair k a m).1=x by rw [h],←show (imagePair k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl n

/-- Each earlier address is 91 mod 144. The first visits 32X-7
at 18 steps, its partner visits the second address at 5, and
the last partner visits 2X at 17. -/
theorem contact {H X n : ℕ} (paid : Paid P H)
    (hx : X=2481268+4782969*n) (room : 40*X≤H) :
    P (32*X-7) ↔ P X := by
  have a := paid (39165931+75497472*n) (by positivity)
    (by unfold Bottom;left;omega) (by omega)
  have d := paid (99138763+191102976*n) (by positivity)
    (by unfold Bottom;left;omega) (by omega)
  rw [show 9*(39165931+75497472*n)-1=352493378+2^5*21233664*n by omega,
      show 39165931+75497472*n=39165931+2^18*288*n by ring,
      liftPair inv 18 39165931 288 79400569 153055008 n (by decide +kernel),
      liftPair inv 5 352493378 21233664 99138763 191102976 n (by decide +kernel)] at a
  rw [show 9*(99138763+191102976*n)-1=892248866+2^17*13122*n by omega,
      liftPair inv 17 892248866 13122 4962536 9565938 n (by decide +kernel),
      show 4962536+9565938*n=2*X by omega,double_label inv] at d
  rw [show 32*X-7=79400569+153055008*n by omega]
  exact a.trans d

/-- C itself agrees with its source on a whole trit progression
after arbitrarily many turns, even outside the signed-return hypothesis. -/
theorem rotateC {h t n H : ℕ} (paid : Paid P H)
    (shape : 8^h*t=2481268+4782969*n) (room : 40*(8^h*t)≤H)
    (res : (9^h*t)%16=13) :
    P (27*(8^h*t)-7) ↔ P (8^h*t) := by
  obtain ⟨w,out,odd⟩ : ∃ w, 8*w+5=81*(9^h*t) ∧ w%2=1 :=
    ⟨(81*(9^h*t))/8,by clear * - res;omega⟩
  exact (B09DepthThreeAll.odd_link inv out odd).trans (contact inv paid shape room)

/-- Reuse the address studied for quarters in B09WideQuarter, but
stop at step 17, where a U comparison already costs less than C.
One fewer bit of divisibility is needed for this transfer. -/
theorem highC {x H : ℕ} (paid : Paid P H)
    (hx : 0<x) (res : x%3=2) (power : 8192 ∣ x) (room : 48*x≤H) :
    ∃ a, 118≤a ∧ 98*a<253*x ∧ 37*a+333<253*x ∧
      (P (27*x-7) ↔ P (3*a-11)) := by
  obtain ⟨n,hn⟩ : ∃ n, x=8192*(n+1) := ⟨x/8192-1,by omega⟩
  have p := paid (48*x-14) (by omega) (by unfold Bottom;right;right;omega) (by omega)
  rw [show 9*(48*x-14)-1=3538817+2^17*27*n by clear * - hn;omega,
      show 48*x-14=393202+2^4*24576*n by clear * - hn;omega,
      liftPair inv 4 393202 24576 221177 221184 n (by decide +kernel),
      liftPair inv 17 3538817 27 59047 59049 n (by decide +kernel)] at p
  refine ⟨19683*(n+1)+3,by omega,by clear * - hn;omega,by clear * - hn;omega,?_⟩
  rw [show 27*x-7=221177+221184*n by clear * - hn;omega,
      show 3*(19683*(n+1)+3)-11=59047+59049*n by omega]
  exact p

theorem earlierC {j x : ℕ} (paid : Paid P (b9 j))
    (hx : 0<x) (res : x%3=2) (power : 8192 ∣ x)
    (cap : 9*(253*x)≤196*((48341+59049*j)+16))
    (ih : B09Grammar.Earlier P (253*x)) : P (27*x-7) ↔ P 1 := by
  obtain ⟨a,pa,h,k,e⟩ := highC inv paid hx res power (by unfold b9;clear * - cap;omega)
  have f := ih (B09Grammar.Node.node3minus11 a) (by omega) (by omega) h
  exact e.trans (f.symm.trans (B09RankFloor.floor inv ih (by omega) k))

theorem close {j q h t g w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^4*q) (run : 3^5*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (large : 9≤h) : Q P (b9 j) := by
  by_cases four : 4 ∣ w
  · exact B09QuarterFull.quarter inv paid (b:=4) scale run entry out (by decide) (by decide) large four
  have tp : 0<t := by
    by_contra! z
    rw [show t=0 by clear * - z;omega,mul_zero,mul_zero] at out
    clear * - out;omega
  have eq : 2048*(8^h*t)=2187*q+209 := by clear * - entry run;omega
  have room : 64*(8^h*t) < b9 j := by unfold b9;linarith only [eq,scale,Nat.zero_le j]
  have fu : 512*(4^h*t) ≤ 8^h*t := by
    rw [show (8:ℕ)=2*4 by decide,mul_pow,Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) large)
  have ray : P (2^(2*h+4)*t-1) ↔ P 1 := by
    rw [show 2^(2*h+4)*t=16*(4^h*t) by rw [pow_add,pow_mul];ring]
    have a : 0<4^h*t := by positivity
    exact interval inv paid (by clear * - a;omega) (by clear * - fu room;omega)
  rw [first_arm inv (b:=4) scale run]
  have arm := B09ShallowRight.right inv paid (b:=4) scale run entry large (by decide) (by decide)
  refine Iff.trans ?_ arm.symm
  by_cases odd : w%2=1
  · rcases B09Unwind.fork inv entry out with l|r
    · obtain ⟨n,hx⟩ := progression scale eq
      have hit := contact inv paid hx (by clear * - room;omega)
      have f := odd_label inv (x:=18*(8^h*t)-5) (y:=27*(8^h*t)-7)
        (by clear * - entry;omega) (by clear * - entry;omega)
      rw [l,f,B09DepthThreeAll.odd_link inv out odd,hit,
        show 8^h*t=2^(3*h)*t by rw [pow_mul];rfl,shortcutLabel_two_pow_mul inv]
      have a : t≤4^h*t := Nat.le_mul_of_pos_left _ (by positivity)
      exact interval inv paid tp (by clear * - fu room a;omega)
    · exact r.trans ray
  have e : 8*w+5 = 3^(2*h+4)*t := by rw [out,pow_add,pow_mul];ring
  have hit := B09TritEscape.hit inv e (k:=0) (u:=w+1) (by simp) (by clear * - odd four;omega)
  exact (left inv entry out).trans (hit.trans ray)

#print axioms progression
#print axioms contact
#print axioms rotateC
#print axioms highC
#print axioms earlierC
#print axioms close
end CollatzConjecture.B09FourSigned
