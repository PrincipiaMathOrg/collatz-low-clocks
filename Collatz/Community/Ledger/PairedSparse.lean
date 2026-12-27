import Collatz.Community.Ledger.PairedGapTransfer
import Collatz.Ledger.ShortcutOddCountMoment

/-!
# One odd preimage shortens a uniform meeting with the negative-five ray

Using one intermediate odd preimage allows the cost of a single dyadic
lift modulo 3^42 to be split between two much shorter exponents.
The resulting universal bound is still far too high to prove H or J.
-/
namespace CollatzConjecture.PairedShortLift
open PairedOrbitCover
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

private theorem period (a : ℕ) :
    ∃ z : ℕ, 2^(2*3^a) = 1+3^(a+1)*z ∧ z%3=1 := by
  induction a with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ a ih =>
    obtain ⟨z,h,o⟩ := ih
    refine ⟨z + 3*(3^a*z*z + 3^a*3^a*z*z*z),?_,by omega⟩
    rw [pow_succ,←mul_assoc,pow_mul,h,pow_succ,pow_succ]
    ring

private theorem advance {k a x u : ℕ} (eq : 2^k*x = 65521+3^(a+1)*u) :
    ∃ v, 2^(k+2*3^a)*x = 65521+3^(a+1)*v ∧ v%3=(u+1)%3 := by
  obtain ⟨z,g,o⟩ := period a
  refine ⟨u+2^k*x*z,?_,?_⟩
  · rw [pow_add,g,Nat.mul_add (3^(a+1)),←Nat.add_assoc,←eq]
    ring
  have h : (2^k*x)%3=1 := by rw [pow_succ',Nat.mul_assoc] at eq; omega
  rw [Nat.add_mod,Nat.mul_mod,h,o,one_mul]
  omega

private theorem initial (y : ℕ) (h : y%3=2) (a : ℕ) :
    ∃ k u, 0 < k ∧ 2^k*(65536*y) = 65521+3^(a+1)*u := by
  induction a with
  | zero => exact ⟨1,(2*(65536*y)-65521)/3,by decide,by omega⟩
  | succ a ih =>
    obtain ⟨k,u,p,h⟩ := ih
    have done {k u : ℕ} (g : 2^k*(65536*y)=65521+3^(a+1)*u) (b : u%3=0) (o : 0<k) :
        ∃ k u, 0 < k ∧ 2^k*(65536*y) = 65521+3^(a+1+1)*u := by
      obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero b
      exact ⟨k,m,o,by rw [pow_succ 3 (a+1),Nat.mul_assoc]; exact g⟩
    by_cases z : u%3=0
    · exact done h z p
    obtain ⟨v,g,b⟩ := advance h
    by_cases z' : v%3=0
    · exact done g z' (by omega)
    obtain ⟨w,j,c⟩ := advance g
    exact done j (by omega) (by omega)

/-- Compression of the high digits. 15*3773 = 3^21 mod 65521. -/
private theorem pair (A : ℕ) :
    ∃ u t w : ℕ, u ≤ 159663 ∧ t ≤ 65520 ∧
      65521*u+3^21*w = 65521*A+15*t := by
  let w := 65521*A / 10460353203
  let t := (3773*w)%65521
  have mw := Nat.div_add_mod (65521*A) 10460353203
  have rw := Nat.mod_lt (65521*A) (by decide : 0 < 10460353203)
  have mt := Nat.div_add_mod (3773*w) 65521
  have rt := Nat.mod_lt (3773*w) (by decide : 0 < 65521)
  have id : 10460353203*w = 65521*(159648*w) + 15*(3773*w) := by ring
  have bd : 159648*w + 15*(3773*w/65521) ≤ A := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 65521)
    unfold w at *
    omega
  refine ⟨A-(159648*w + 15*(3773*w/65521)),t,w,?_,by unfold t; omega,?_⟩
  · unfold w at *
    omega
  rw [show 3^21 = 10460353203 by decide]
  unfold t w at *
  omega

private theorem linear {W z : ℕ} (g : W=1+3^22*z) (r : ℕ) :
    ∃ v, W^r = 1+3^22*z*r+3^43*v := by
  induction r with
  | zero => exact ⟨0,by simp⟩
  | succ r ih =>
    obtain ⟨v,e⟩ := ih
    refine ⟨v*W+3*z*z*r,?_⟩
    rw [pow_succ,e,g]
    ring

private theorem shifted {W z A Y q u t w : ℕ} (g : W=1+3^22*z)
    (a : Y*W^A=65521+3^43*q)
    (l : 65521*u+3^21*w = 65521*A+15*t) :
    (Y*W^(u+t)+15)*W^A % 3^43 = (65536*W^t)*W^A % 3^43 := by
  have k : 65521*(u+t)+15*A+3^21*w = 65536*(t+A) := by omega
  obtain ⟨b,hb⟩ := linear g (u+t)
  obtain ⟨c,hc⟩ := linear g A
  obtain ⟨d,hd⟩ := linear g (t+A)
  let X := 65536+3^22*z*(65521*(u+t)+15*A)
  have x : (Y*W^(u+t)+15)*W^A =
      X + 3^43*(65521*b+15*c+q*W^(u+t)) := by
    rw [Nat.add_mul,Nat.mul_right_comm Y _ (W^A),a,hb,hc]
    unfold X
    ring
  have y : 65536*W^t*W^A = X+3^43*(65536*d+z*w) := by
    rw [Nat.mul_assoc,←pow_add,hd]
    calc
      _ = 65536+3^22*z*(65536*(t+A))+3^43*(65536*d) := by ring
      _ = _ := by rw [←k]; unfold X; ring
  rw [x,y,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]

private theorem remove {w x y : ℕ}
    (c : Nat.Coprime (3^43) w) (e : (x+y)*w % 3^43 = y*w % 3^43) :
    3^43 ∣ x := by
  apply c.dvd_of_dvd_mul_right
  rw [Nat.add_mul] at e
  have a := Nat.div_add_mod (x*w+y*w) (3^43)
  have b := Nat.div_add_mod (y*w) (3^43)
  rw [e, Nat.add_comm] at a
  have g : x*w + 3^43*(y*w/3^43) = 3^43*((x*w+y*w)/3^43) := by omega
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (3^43) (y*w/3^43))).mpr
  rw [g]
  exact Nat.dvd_mul_right _ _

private theorem compress {y e z : ℕ} (h : y%3=2)
    (pe : 2^e=1+3^22*z) (pos : 0 < e) :
    ∃ a b, 0 < a ∧ a+b ≤ 225184*e+16 ∧ 3^43 ∣ 2^b*(2^a*y-1)+15 := by
  obtain ⟨k,q,p,f⟩ := initial y h 42
  let A := (k-1)/e
  let r := (k-1)%e+1
  have g : 0 < r := Nat.succ_pos _
  have l : r ≤ e := Nat.mod_lt _ pos
  have m : k=r+e*A := by
    have d := Nat.div_add_mod (k-1) e
    unfold r A
    omega
  have n : (2^r*y*65536)*(2^e)^A = 65521+3^43*q := by
    rw [m,pow_add,pow_mul] at f
    rw [← f]
    ring
  obtain ⟨u,t,w,o,z',b⟩ := pair A
  have b₁ := Nat.mul_le_mul_left e o
  have b₂ := Nat.mul_le_mul_left e z'
  let a := r+e*u
  let j := 16+e*t
  have ap : 0 < a := g.trans_le (Nat.le_add_right _ _)
  refine ⟨a,j,ap,by unfold a j; omega,?_⟩
  have odd := Nat.Coprime.pow 43 (e*A) (by decide : Nat.Coprime 3 2)
  rw [pow_mul] at odd
  apply remove (y:=2^j) odd
  have o₀ : 1 ≤ 2^a*y := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  rw [Nat.add_right_comm _ 15,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel o₀]
  have c : 2^j*(2^a*y) = 2^r*y*65536*(2^e)^(u+t) := by
    unfold j a
    rw [pow_add 2 16,pow_add 2 r,pow_mul,pow_mul,pow_add,show 2^16=65536 by decide]
    ring
  rw [c,show 2^j=65536*(2^e)^t by unfold j; rw [pow_add,pow_mul]; rfl]
  exact shifted pe n b

/-- A uniform two-exponent code. The first exponent gives the odd
    preimage, the second places it in the ternary target. -/
private theorem clocks_aux {y e : ℕ} (h : y%3=2) (pos : 0 < e)
    (bnd : 225184*e+16 ≤ 4711008351328720)
    (exp : ∃ z, 2^e=1+3^22*z ∧ z%3=1) :
    ∃ a b w p : ℕ, 0 < a ∧ a+b ≤ 4711008351328720 ∧ w%2=1 ∧
      3*w+1=2^a*y ∧ 2^b*w+5=3^42*p := by
  obtain ⟨z,t,_⟩ := exp
  obtain ⟨a,b,pa,bound,d⟩ := compress h t pos
  have low : 1 ≤ 2^a*y := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have div : 3 ∣ 2^a*y-1 := by
    apply (Nat.Coprime.pow_right b (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (by decide : 3 ∣ 15)).mpr
    exact (show 3 ∣ 3^43 by decide).trans d
  obtain ⟨w,e⟩ := div
  have r : 3*w+1=2^a*y := by rw [←e,Nat.sub_add_cancel low]
  have o : w%2=1 := by
    have q : 2 ∣ 2^a*y :=
      (Nat.pow_dvd_pow 2 (by omega : 1 ≤ a)).trans (Nat.dvd_mul_right _ _)
    omega
  rw [e,Nat.mul_left_comm,show 15=3*5 by decide,← Nat.mul_add, pow_succ' 3 42] at d
  obtain ⟨p,l⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) d
  exact ⟨a,b,w,p,pa,bound.trans bnd,o,r,l⟩

theorem two_clocks {y : ℕ} (h : y%3=2) :
    ∃ a b w p : ℕ, 0 < a ∧ a+b ≤ 4711008351328720 ∧ w%2=1 ∧
      3*w+1=2^a*y ∧ 2^b*w+5=3^42*p :=
  clocks_aux (e:=2*3^21) h (by decide) (by decide) (period 21)
#print axioms two_clocks

variable {x y : ℕ} {P : ℕ → Prop}
private theorem labels (h : ∀ P, Stable P → (P x ↔ P y)) : Same x y := by
  have i : Stable (fun z => Same z y) := by
    intro z
    constructor
    · rintro ⟨a,b,e⟩
      exact ⟨a,b+1,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',
        e,Function.iterate_succ_apply']⟩
    rintro ⟨a,b,e⟩
    exact ⟨a+1,b,by rw [Function.iterate_succ_apply,e]⟩
  exact (h _ i).mpr ⟨0,0,rfl⟩

private theorem turns (i : Stable P) {a b c d f g : ℕ} (p : 0 < x)
    (l : c ≤ a) (r : d ≤ b)
    (u : 2^f ∣ a) (v : 2^g ∣ b)
    (h : shortcutStep^[f] (a-c) = shortcutStep^[g] (b-d))
    (s : shortcutSlope f (a-c) * (a/2^f) = shortcutSlope g (b-d) * (b/2^g)) :
    P (a*x-c) ↔ P (b*x-d) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  apply invariantLabel_of_meet i (i:=f) (j:=g)
  rw [Nat.mul_succ, Nat.mul_succ,
    show a*w+a-c = a-c+a*w by omega, show b*w+b-d = b-d+b*w by omega,
    shortcutIterate_add_mul_of_dvd u, shortcutIterate_add_mul_of_dvd v,h,s]

private theorem laps (i : Stable P) (p : 0 < x) (j : ℕ) :
    P (8^j*x-5) ↔ P (9^j*x-5) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have z : 0 < 8^j*x := Nat.mul_pos (pow_pos (by decide) _) p
    have a : P (8*(8^j*x)-5) ↔ P (9*(8^j*x)-5) :=
      turns i (f:=3) (g:=0) z (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel)
    rw [pow_succ',Nat.mul_assoc,a,mul_left_comm 9,ih (by omega),pow_succ, Nat.mul_assoc]

private theorem binary (i : Stable P) (k x : ℕ) : P (2^k*x) ↔ P x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc]
    apply Iff.trans (i _) _
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega), Nat.mul_div_cancel_left _ (by decide)]
    exact ih

private theorem split2 (h : ℕ) (p : 0 < h) :
    ∃ b u : ℕ, h = 2^b*u ∧ u%2=1 := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases o : h%2=0
    · obtain ⟨a,v,e,f⟩ := ih (h/2) (by omega) (by omega)
      exact ⟨a+1,v,by rw [pow_succ', Nat.mul_assoc,← e]; omega,f⟩
    exact ⟨0,h,by simp,by omega⟩

private theorem oddStep (i : Stable P) (o : x%2=1) :
    P x ↔ P ((3*x+1)/2) := by
  have q := i x
  rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)] at q
  exact q

private theorem meeting {a b w p : ℕ} (pos : 0 < p)
    (ow : w%2=1) (l : 3*w+1=2^a*y) (r : 2^b*w+5=3^42*p) (pa : 0 < a)
    (i : Stable P) : P y ↔ P (B p) := by
  have n : (3*w+1)/2=2^(a-1)*y := by
    rw [l,show a=(a-1)+1 by omega,pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    simp
  have z := oddStep i ow
  rw [n,binary i] at z
  unfold B
  rw [show 2^63 = 8^21 by decide,laps i pos,show 9^21=3^42 by decide,
    ←r,Nat.add_sub_cancel,binary i]
  exact z.symm

/-- Every positive start shares a component with a positive B index
    at a finite explicit price. F is the binary exponent in the bound. -/
theorem uniform {n F : ℕ} (pn : 0<n) (big : 4711008351328720 ≤ F) :
    ∃ p, 0 < p ∧ Same n (B p) ∧ 3^43*p ≤ 2^F*(2*n)+15 := by
  obtain ⟨k,x,e,o⟩ := split2 n pn
  let y := (3*x+1)/2
  have ys : y%3=2 := by unfold y; omega
  have yn : y ≤ 2*n := by
    have m : 1 ≤ 2^k := Nat.two_pow_pos _
    have l := Nat.mul_le_mul_right x m
    unfold y
    omega
  obtain ⟨a,b,w,p,pa,c,ow,l,r⟩ := two_clocks ys
  have pp : 0 < p := Nat.pos_of_mul_pos_left (show 0 < 3^42*p by omega)
  refine ⟨p,pp,labels ?_,?_⟩
  · intro P i
    rw [e,binary i,oddStep i o]
    exact meeting pp ow l r pa i
  have eq : 3^43*p+2^b=2^(a+b)*y+15 := by
    rw [pow_succ' 3 42,Nat.mul_assoc,←r,pow_add,Nat.mul_comm (2^a),Nat.mul_assoc,←l]
    ring
  have q := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (c.trans big)) yn
  exact (Nat.le_add_right _ (2^b)).trans (eq.le.trans (Nat.add_le_add_right q 15))

theorem buy {n x q F : ℕ} (meet : Same n x) (pos : 0<x)
    (large : 4711008351328720 ≤ F) (cheap : 2^F*(2*x)+15 < 3^43*q) :
    Hit n q := by
  obtain ⟨p,a,b,c⟩ := uniform pos large
  refine .inr ⟨p,a, Nat.lt_of_mul_lt_mul_left (c.trans_lt cheap),labels ?_⟩
  intro P i
  exact (invariantLabel_of_meet i meet.choose_spec.choose_spec).trans
    (invariantLabel_of_meet i b.choose_spec.choose_spec)

#print axioms uniform
#print axioms buy
end CollatzConjecture.PairedShortLift

/-!
# Power bound for failures of the simultaneous S46 orbit conditions
We pay the uniform B price after one low-odd-count block, and count the
remaining starts using the exact generating moment at 12/7.
-/
namespace CollatzConjecture.PairedSparse
open Finset PairedOrbitCover PairedGapTransfer
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 30000

private theorem mass_const :
    (1+(12:ℝ)/7)^11660 ≤ 2^11077 * (12/7)^7356 := by
  have i : (19:ℕ)^11660 ≤ 2^11077*12^7356*7^4304 := by decide +kernel
  have h : (19:ℝ)^11660 ≤ 2^11077 * 12^7356 * 7^4304 := by exact_mod_cast i
  rw [show (1:ℝ)+12/7=19/7 by norm_num,div_pow,div_pow,←mul_div_assoc,
    show (7:ℝ)^11660 = 7^7356*7^4304 by rw [←pow_add]]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((7:ℝ)^7356),
    ←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

def rare (s : ℕ) := (range (2^(11660*s)*2^67)).filter
  (fun n => 7356*s < shortcutOddCount (11660*s) n)

theorem rare_size (s : ℕ) : (rare s).card ≤ 2^(11077*s+67) := by
  let a : ℝ := 12/7
  have ha : 1 ≤ a := by norm_num [a]
  have ha0 : 0 < a := by linarith
  have hp : 0 < a^(7356*s) := pow_pos ha0 _
  suffices ((rare s).card : ℝ) ≤ 2^(11077*s+67) by exact_mod_cast this
  apply le_of_mul_le_mul_right _ hp
  calc
    ((rare s).card : ℝ)*a^(7356*s) = ∑ _n ∈ rare s, a^(7356*s) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ rare s, a^shortcutOddCount (11660*s) n :=
      sum_le_sum fun _ hn => pow_le_pow_right₀ ha (mem_filter.mp hn).2.le
    _ ≤ ∑ n ∈ range (2^(11660*s)*2^67), a^shortcutOddCount (11660*s) n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by
        have : 0 < a := by linarith
        positivity
    _ = 2^67*((1+a)^11660)^s := by
      rw [sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
    _ ≤ 2^67*(2^11077*a^7356)^s :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) mass_const _) (by positivity)
    _ = _ := by rw [pow_add,pow_mul,pow_mul,mul_pow]; ring

#print axioms rare_size

private theorem envelope (k x : ℕ) :
    2^k*shortcutStep^[k] x ≤ 3^shortcutOddCount k x*(x+2^k) := by
  induction k generalizing x with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply,shortcutOddCount,pow_add]
    apply (Nat.mul_le_mul_left _ (ih _)).trans
    rw [Nat.mul_left_comm,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have := Nat.two_pow_pos k
    unfold shortcutStep
    split <;> simp only [pow_zero,pow_one] <;> omega

private theorem small {s x : ℕ} (sz : x < 2^(11660*s)*2^67)
    (low : shortcutOddCount (11660*s) x ≤ 7356*s) :
    shortcutStep^[11660*s] x ≤ 2^(11659*s+68) := by
  have h : 3^shortcutOddCount (11660*s) x ≤ 2^(11659*s) := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 3) low).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (11660*s))
  apply (envelope _ _).trans
  rw [pow_add, Nat.mul_left_comm (2^(11660*s))]
  apply Nat.mul_le_mul h
  omega

theorem paid_block {x q s F : ℕ} (pos : 0 < x) (sz : x < 2^(11660*s)*2^67)
    (low : shortcutOddCount (11660*s) x ≤ 7356*s)
    (big : 4711008351328720 ≤ F) (price : 2^(11659*s+F+70) ≤ q) :
    Hit x q := by
  have meet : Same x (shortcutStep^[11660*s] x) := ⟨_,0,rfl⟩
  apply PairedShortLift.buy meet (shortcutIterate_pos pos _) big
  have e : 2^F*(2*shortcutStep^[11660*s] x) ≤ 2^(11659*s+F+69) := by
    apply (Nat.mul_le_mul_left (2^F) (Nat.mul_le_mul_left 2 (small sz low))).trans
    rw [←pow_succ',←pow_add,show F+(11659*s+68+1)=11659*s+F+69 by omega]
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 11659*s+F+69 by omega)
  rw [show 11659*s+F+70=11659*s+F+69+1 by omega,pow_succ] at price
  omega

#print axioms paid_block

def Good (n : ℕ) : Prop :=
  Hit n (n/2^40+1) ∧ Hit (C n) (threshold n)

noncomputable def bad (X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter fun n => 0 < n ∧ ¬Good n

private theorem bad_iff {n X : ℕ} :
    n ∈ bad X ↔ n<X ∧ 0<n ∧ ¬Good n := by
  classical
  simp [bad]

private theorem shell {s F n : ℕ}
    (big : 4711008351328720 ≤ F) (huge : F+11770 ≤ s)
    (size : 2^(11660*(s-1)) ≤ n) (miss : n ∈ bad (2^(11660*s))) :
    n ∈ rare s ∨ C n ∈ rare s := by
  obtain ⟨small,pos,fail⟩ := bad_iff.mp miss
  have h : 2^(11659*s+F+70) * 2^40 ≤ n := by
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans size
  have p : 2^(11659*s+F+70) ≤ n/2^40 := (Nat.le_div_iff_mul_le (by decide)).mpr h
  have pn : 2^(11659*s+F+70) ≤ threshold n := by
    have m := Nat.mul_le_mul_right n (band n).1
    unfold threshold
    rw [Nat.mul_assoc]
    omega
  have w : C n < 2^(11660*s)*2^67 := by unfold C; omega
  have b : n < 2^(11660*s)*2^67 := by omega
  by_contra! both
  have low {x : ℕ} (u : x < 2^(11660*s)*2^67) (g : x ∉ rare s) :
      shortcutOddCount (11660*s) x ≤ 7356*s :=
    le_of_not_gt fun l => g (mem_filter.mpr ⟨mem_range.mpr u,l⟩)
  exact fail ⟨paid_block pos b (low b both.1) big (by omega),
    paid_block (by unfold C; omega) w (low w both.2) big pn⟩

private theorem shell_size {s F : ℕ}
    (big : 4711008351328720 ≤ F) (huge : F+11770 ≤ s) :
    (bad (2^(11660*s))).card ≤
    (bad (2^(11660*(s-1)))).card + 2^(11077*s+68) := by
  let Z := (rare s).image fun x => (x+17)/2^67
  have h : bad (2^(11660*s)) ⊆ bad (2^(11660*(s-1))) ∪ (rare s ∪ Z) := by
    intro n miss
    obtain ⟨_,p,w⟩ := bad_iff.mp miss
    apply mem_union.mpr
    by_cases a : n < 2^(11660*(s-1))
    · exact .inl (bad_iff.mpr ⟨a,p,w⟩)
    apply Or.inr
    apply mem_union.mpr
    rcases shell big huge (by omega) miss with k|k
    · exact .inl k
    exact .inr (mem_image.mpr ⟨C n,k,by unfold C; omega⟩)
  apply (card_le_card h).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  have u : Z.card ≤ (rare s).card := card_image_le
  have := rare_size s
  rw [show 11077*s+68=11077*s+67+1 by omega,pow_succ]
  omega

/-- Explicit 19/20 estimate at all block endpoints. The additive term is
    very large and independent of the endpoint. -/
theorem simultaneous {F : ℕ} (big : 4711008351328720 ≤ F) (s : ℕ) :
    (bad (2^(11660*s))).card ≤ 2^(11660*(F+11770)) + 2^(11077*s+69) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h : F+11770 ≤ s
    · have o := ih (s-1) (by omega)
      have y : 2^(11077*(s-1)+69) ≤ 2^(11077*s+68) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have a := shell_size big h
      rw [show 11077*s+69 = 11077*s+68+1 by omega,pow_succ]
      omega
    have t : (bad (2^(11660*s))).card ≤ 2^(11660*s) :=
      (card_le_card (show bad (2^(11660*s)) ⊆ range _ from
        fun _ z => mem_range.mpr (bad_iff.mp z).1)).trans_eq (card_range _)
    exact t.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans
      (Nat.le_add_right _ _))

#print axioms simultaneous

/-- For every cutoff X, simultaneous failures have size at most a fixed
    additive term plus 2^11146 times X^(19/20). No real rounding. -/
theorem all_cutoffs {F : ℕ} (big : 4711008351328720 ≤ F) (X : ℕ) :
    ∃ r : ℕ, (bad X).card ≤ 2^(11660*(F+11770)) + r ∧
      r^20 ≤ 2^222920 * X^19 := by
  by_cases start : X ≤ 1
  · refine ⟨0,?_,by rw [Nat.zero_pow (by decide : 0 < 20)]; exact Nat.zero_le _⟩
    have h : (bad X).card ≤ X :=
      (card_le_card (show bad X ⊆ range X from
        fun _ z => mem_range.mpr (bad_iff.mp z).1)).trans_eq (card_range _)
    exact (h.trans start).trans (by rw [Nat.add_zero]; exact Nat.two_pow_pos _)
  have ex : ∃ k : ℕ, X ≤ 2^(11660*k) :=
    ⟨X,(Nat.lt_two_pow_self (n:=X)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  let s := Nat.find ex
  have top : X ≤ 2^(11660*s) := Nat.find_spec ex
  have z : 0<s := by
    by_contra! no
    rw [show s=0 by omega,mul_zero,pow_zero] at top
    contradiction
  have low : 2^(11660*(s-1)) ≤ X :=
    le_of_not_ge (Nat.find_min ex (m:=s-1) (by change s-1<s; omega))
  refine ⟨2^(11077*s+69),?_,?_⟩
  · apply le_trans _ (simultaneous big s)
    apply card_le_card
    intro n a
    obtain ⟨w,b,c⟩ := bad_iff.mp a
    exact bad_iff.mpr ⟨w.trans_le top,b,c⟩
  calc
    _ = (2:ℕ)^222920 * (2^(11660*(s-1)))^19 := by
      rw [←pow_mul,←pow_mul,←pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)

#print axioms all_cutoffs
end CollatzConjecture.PairedSparse
