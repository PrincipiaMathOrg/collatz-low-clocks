import Collatz.Community.Ledger.PairedRightTrit

/-!
# Exact integer strip at an arbitrary visitor to the negative-five cycle

A visitor with at least as many odd steps as the primary has a canonical
place to read its primary index. Cut off the excess odd steps. At that
instant a dyadic right shift gives the index by rounding up. The five
possible low bins are independent of both clocks.
-/
namespace CollatzConjecture.PairedPriceFloor
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
set_option maxHeartbeats 4200000
set_option maxRecDepth 40000

private def neg (b : ℕ) := if b%2=0 then b/2 else (3*b-1)/2
private def gain (b : ℕ) := if b%2=0 then 1 else 8
private def ok (b : ℕ) : Prop := 5≤b
private instance : DecidablePred ok := fun b => by unfold ok; infer_instance
private theorem back {b : ℕ} (h : ok (neg b)) : ok b := by
  unfold ok neg at *
  split at h <;> omega

private def W (b : ℕ) : ℕ := if 16≤b then b^2 else if b=7 then 50 else b^2
private theorem small : ∀ b : Fin 16, b.val^2 ≤ W b.val ∧
    (ok (neg b.val) → gain b.val*W b.val ≤ 4*W (neg b.val)) := by
  decide +kernel

private theorem low (b : ℕ) : b^2 ≤ W b := by
  by_cases h : 16≤b
  · rw [W,ite_eq_left h]
  exact (small ⟨b,by omega⟩).1

private theorem step {b : ℕ} (h : ok (neg b)) :
    gain b*W b ≤ 4*W (neg b) := by
  by_cases p : 16≤b
  · apply le_trans _ (Nat.mul_le_mul_left 4 (low (neg b)))
    rw [W,ite_eq_left p]
    unfold neg gain
    split
    · rw [one_mul]
      conv => lhs; rw [show b=2*(b/2) by omega,mul_pow]
      omega
    have s : 10*b ≤ 7*((3*b-1)/2) := by omega
    have t := Nat.pow_le_pow_left s 2
    rw [mul_pow,mul_pow] at t
    omega
  exact (small ⟨b,by omega⟩).2 h

private theorem root : ok 5 ∧ W 5 ≤ 5^2 := by decide +kernel

private theorem rev {k x d : ℕ} (h : T^[k] x+5=shortcutSlope k x*d) :
    ∃ b : ℕ, ok b ∧ x+b=2^k*d ∧ 8^(shortcutOddCount k x)*W b ≤ 4^k*W 5 := by
  induction k generalizing x d with
  | zero =>
    rw [shortcutSlope,one_mul,Function.iterate_zero_apply] at h
    exact ⟨5,root.1,by simpa using h,by simp [shortcutOddCount]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply,shortcutSlope,Nat.mul_assoc,Nat.mul_left_comm] at h
    obtain ⟨b,o,z,y⟩ := ih h
    have r : ∃ v, x+v=2^(k+1)*d ∧ neg v=b ∧ gain v=8^(if Even x then 0 else 1) := by
      rw [pow_succ',Nat.mul_assoc]
      rw [Nat.mul_left_comm,shortcutStep] at z
      split at z
      · rename_i e
        refine ⟨2*b,?_,?_,?_⟩
        · rw [one_mul] at z
          rw [Nat.even_iff] at e
          omega
        · unfold neg
          split <;> omega
        · rw [ite_eq_left e]
          unfold gain
          split <;> omega
      rename_i e
      rw [ite_eq_right e]
      rw [Nat.even_iff] at e
      refine ⟨(2*b+1)/3,by omega,?_,?_⟩
      · unfold neg
        split <;> omega
      · unfold gain
        split <;> omega
    obtain ⟨v,xv,ev,gv⟩ := r
    have f : ok (neg v) := ev.symm ▸ o
    refine ⟨v,back f,xv,?_⟩
    rw [shortcutOddCount,pow_add,←gv,Nat.mul_assoc,pow_succ' 4,Nat.mul_assoc 4]
    have u := step f
    rw [ev] at u
    apply (Nat.mul_le_mul_left _ u).trans
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ y

theorem laps (m w : ℕ) (p : 0<w) :
    O (3*m) (2^(3*m)*w-5)=2*m ∧ T^[3*m] (2^(3*m)*w-5)=9^m*w-5 := by
  induction m generalizing w with
  | zero => simp [shortcutOddCount]
  | succ m ih =>
    have turn (z : ℕ) (o : 0<z) :
        O 3 (2^3*z-5)=2 ∧ T^[3] (2^3*z-5)=9*z-5 := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
      rw [show 2^3*(u+1)-5=3+2^3*u by omega,shortcutOddCount_add_pow,
        shortcutIterate_add_pow,show T^[3] 3=4 by decide +kernel,
        show shortcutSlope 3 3=9 by decide +kernel,show O 3 3=2 by decide +kernel]
      omega
    obtain ⟨a,b⟩ := turn _ (Nat.mul_pos (Nat.two_pow_pos (3*m)) p)
    obtain ⟨c,d⟩ := ih (9*w) (by omega)
    constructor
    · rw [Nat.mul_succ,Nat.add_comm (3*m),shortcutOddCount_iterate_add,pow_add,
        Nat.mul_assoc,a,b,Nat.mul_left_comm 9,c]
      omega
    · rw [Nat.mul_succ,Function.iterate_add_apply,pow_add,mul_comm (2^(3*m)) (2^3),
          Nat.mul_assoc,b,Nat.mul_left_comm 9,d,pow_succ,Nat.mul_assoc]

/-- After the excess odd steps the visitor's clock still has at least
the length of the primary. Dividing the intermediate iterate by 2^d
gives an integer within five below the exact primary scale. -/
theorem strip {m k x w : ℕ} (meet : T^[k] x+5=9^m*w) (count : O k x=2*m) :
    ∃ d b : ℕ, k=3*m+d ∧ 5≤b ∧ b≤5*2^d ∧ x+b=2^d*(2^(3*m)*w) := by
  rw [show (9:ℕ)^m = shortcutSlope k x by
    rw [shortcutSlope_eq_three_pow,count,pow_mul];rfl] at meet
  obtain ⟨b,o,f,g⟩ := rev meet
  have h := (Nat.mul_le_mul_left _ (low b)).trans (g.trans (Nat.mul_le_mul_left _ root.2))
  change 5≤b at o
  rw [count,show (8:ℕ)^(2*m) = 4^(3*m) by rw [pow_mul,pow_mul];rfl] at h
  have b2 := Nat.pow_le_pow_left o 2
  have r := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ b2).trans h)
    (by decide : 0 < (5:ℕ)^2)
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le ((Nat.pow_le_pow_iff_right
    (by decide : 1 < (4:ℕ))).mp r)
  refine ⟨d,b,e,o,?_,?_⟩
  · rw [e,pow_add (4:ℕ),mul_assoc] at h
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [mul_pow,mul_comm,← pow_mul,mul_comm d 2,pow_mul]
    exact Nat.le_of_mul_le_mul_left h (pow_pos (by decide) _)
  · rw [f,e,add_comm,pow_add,mul_assoc]

theorem no_excess {m k x w : ℕ} (big : 5≤2^(3*m)*w)
    (meet : T^[k] x+5=9^m*w) (count : O k x≤2*m) : 2^(3*m)*w ≤ x+5 := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le count
  have e : (9:ℕ)^m = shortcutSlope k x * 3^t := by
    rw [shortcutSlope_eq_three_pow,← pow_add,← ht,show (9:ℕ)=3^2 by decide,pow_mul]
  rw [e,mul_assoc] at meet
  obtain ⟨b,ob,f,g⟩ := rev meet
  change 5≤b at ob
  rw [← mul_assoc] at f
  have scaled : 2^(3*m)*w*b ≤ 5*(x+b) := by
    rw [f,mul_right_comm _ w b,←mul_assoc 5]
    have c : (8:ℕ)^(2*m) = (2^(3*m))^2 := by
      rw [show (8:ℕ)=2^3 by decide,← pow_mul,← pow_mul,show 3*(2*m)=3*m*2 by omega]
    apply Nat.mul_le_mul_right
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,← c,ht,pow_add,mul_pow,mul_pow (2^k) (3^t)]
    calc
      _ = 8^t * (8^(O k x) * b^2) := by ring
      _ ≤ 9^t * (4^k * 5^2) := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide) _) ((Nat.mul_le_mul_left _ (low b)).trans
          (g.trans (Nat.mul_le_mul_left _ root.2)))
      _ = _ := by
        rw [show (9:ℕ)=3^2 by decide,show (4:ℕ)=2^2 by decide,
          ←pow_mul,←pow_mul,mul_comm 2 t,mul_comm 2 k,pow_mul,pow_mul]
        ring
  have e := Nat.mul_le_mul_left (2^(3*m)*w-5) ob
  rw [Nat.sub_mul,Nat.sub_mul] at e
  omega

theorem odd_growth (k x : ℕ) :
    2^(O k x)*(T^[k] x+1) ≤ 3^(O k x)*(x+1) := by
  induction k generalizing x with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply,shortcutOddCount,pow_add,pow_add,mul_assoc,mul_assoc,mul_left_comm]
    apply (Nat.mul_le_mul_left _ (ih (T x))).trans
    rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    unfold shortcutStep
    split <;> omega

theorem cut_strip {m i j x w : ℕ} (big : 5≤2^(3*m)*w) (lim : i≤3*m)
    (meet : T^[j] x=T^[i] (2^(3*m)*w-5)) (small : x+5 < 2^(3*m)*w) :
    ∃ k d b : ℕ, 0<k ∧ j=i+k+d ∧ O j x=O i (2^(3*m)*w-5)+O k x ∧ 0<O k x ∧
      5≤b ∧ b≤5*2^d ∧ T^[k] x+b=2^d*(2^(3*m)*w) := by
  have p : 0<w := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at big;omega)
  have l : 5≤9^m*w := big.trans (Nat.mul_le_mul_right w (by
    rw [pow_mul];exact Nat.pow_le_pow_left (by decide) m))
  obtain ⟨s,eq⟩ := Nat.exists_eq_add_of_le lim
  obtain ⟨a,c⟩ := laps m w p
  have full : T^[j+s] x+5=9^m*w := by
    rw [add_comm j s,Function.iterate_add_apply,meet,← Function.iterate_add_apply,
      add_comm s i,←eq,c]; omega
  have r : 2*m<O (j+s) x := lt_of_not_ge (fun g => small.not_ge (no_excess big full g))
  obtain ⟨k,n,kn,o,u⟩ := PairedRightTrit.cut r
  have split : O (j+s) x=O k x+2*m := by rw [←kn,shortcutOddCount_iterate_add,u]
  rw [←kn,add_comm k n,Function.iterate_add_apply] at full
  obtain ⟨d,b,h,hb,ub,e⟩ := strip full u
  have pos : 0 < O k x := by omega
  rw [shortcutOddCount_iterate_add,meet] at split
  rw [eq,shortcutOddCount_iterate_add,←eq] at a
  exact ⟨k,d,b,o,by omega,by omega,pos,hb,ub,e⟩

theorem quote {m i j x w e : ℕ} (big : 5≤2^(3*m)*w) (lim : i≤3*m)
    (meet : T^[j] x=T^[i] (2^(3*m)*w-5))
    (cap : O j x≤O i (2^(3*m)*w-5)+e ∨ j≤ i + e) :
    2^e*(2^(3*m)*w-4) ≤ 3^e*(x+1) := by
  by_cases sm : x+5 < 2^(3*m)*w
  · obtain ⟨k,d,b,_,kj,count,_,_,u,h⟩ := cut_strip big lim meet sm
    have kbound (a y : ℕ) : O a y ≤ a := by
      induction a generalizing y with
      | zero => simp [shortcutOddCount]
      | succ a ih =>
        have := ih (T y)
        rw [shortcutOddCount]
        split <;> omega
    have r : O k x≤e := by have := kbound k x;omega
    have z := Nat.mul_le_mul_right (2^(3*m)*w-5) (show 1 ≤ 2^d from Nat.two_pow_pos d)
    rw [one_mul,Nat.mul_sub,Nat.mul_comm _ 5] at z
    have low : 2^(3*m)*w-4≤T^[k] x+1 := by omega
    obtain ⟨q,eq⟩ := Nat.exists_eq_add_of_le r
    rw [eq,pow_add,pow_add,mul_comm _ (2^q),mul_comm _ (3^q),mul_assoc,mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) q)
      ((Nat.mul_le_mul_left _ low).trans (odd_growth k x))
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) e) (by omega)

open PairedOrbitCover (Hit B C)
open PairedGapTransfer (threshold factor band)

/-- A B meeting through all complete turns, with arbitrary clocks and
a bound on EITHER surplus, suffices for H at its original price. -/
theorem H {x p m w i j : ℕ} (o : 0<p) (scale : 2^63*p=2^(3*m)*w)
    (lim : i≤3*m) (meet : T^[j] x=T^[i] (B p))
    (cap : O j x≤O i (B p)+39 ∨ j≤ i + 39) :
    Hit x (x/2^40+1) := by
  refine .inr ⟨p,o,?_,j,i,meet⟩
  unfold B at meet cap
  rw [scale] at meet cap
  have a := quote (by omega) lim meet cap
  rw [←scale] at a
  omega

/-- The strict right price, including the lowest factor 257.
The integer cut is 27 and improves with the factor. -/
theorem J_rate {v p m w i j f : ℕ} (vo : 0<v) (o : 0<p) (scale : 2^63*p=2^(3*m)*w)
    (lim : i≤3*m) (meet : T^[j] (C v)=T^[i] (B p))
    (cap : O j (C v)≤O i (B p)+f ∨ j≤ i + f)
    (rate : 3^f ≤ 2^f*(288*factor v)) :
    Hit (C v) (threshold v) := by
  refine .inr ⟨p,o,?_,j,i,meet⟩
  unfold B at meet cap
  rw [scale] at meet cap
  have a := quote (by omega) lim meet cap
  rw [←scale] at a
  have y := a.trans (Nat.mul_le_mul_right _ rate)
  rw [mul_assoc (2^f)] at y
  have b := Nat.le_of_mul_le_mul_left y (Nat.two_pow_pos f)
  have low : C v+1+16 = 2^67*v := by unfold C;omega
  have h := Nat.mul_pos (show 0<288*factor v by have := band v;omega) (by decide : 0<16)
  have t : 288*factor v*(C v+1)+288*factor v*16 = 2^63*threshold v := by
    rw [←mul_add,low]
    unfold threshold
    ring
  have := band v
  omega

theorem J {v p m w i j : ℕ} (vo : 0<v) (o : 0<p) (scale : 2^63*p=2^(3*m)*w)
    (lim : i≤3*m) (meet : T^[j] (C v)=T^[i] (B p))
    (cap : O j (C v)≤O i (B p)+27 ∨ j≤ i + 27) :
    Hit (C v) (threshold v) :=
  J_rate vo o scale lim meet cap (by have := band v;omega)

#print axioms strip
#print axioms cut_strip
#print axioms quote
#print axioms H
#print axioms J_rate
#print axioms J
end CollatzConjecture.PairedPriceFloor

/-!
# Extending an ordinary hit of one to all sufficiently distant binary digits

Every verified center at clock h gives a whole progression of H or J
contacts. The visitor always arrives at clock 260 and its endpoint
is strictly smaller than one 256th of the visitor index.
-/
namespace CollatzConjecture.PairedBinaryPrefix
open PairedOrbitCover (A B C Same Hit)
open PairedGapTransfer (threshold wide)
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000

variable {x h v u : ℕ}

theorem visitor (z : ℕ) :
    shortcutStep^[260] (B (279+2^197*z)) = 1+3^119*z := by
  rw [show B (279+2^197*z) = B 279 + 2^260*z by unfold B; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[260] (B 279) = 1 by decide +kernel,
      show shortcutSlope 260 (B 279) = 3^119 by decide +kernel]

theorem visitor_small (z : ℕ) :
    2^48 * shortcutStep^[260] (B (279+2^197*z)) < 2^40 * (279+2^197*z) := by
  rw [visitor]
  omega

/-- The odd count of the verified prefix enters only through its slope. -/
theorem translate (stop : shortcutStep^[h] x = 1) (u : ℕ) :
    shortcutStep^[h+238] (x+2^(h+238)*u) =
      shortcutStep^[260] (B (279+2^197*(shortcutSlope h x*u))) := by
  rw [visitor, Nat.add_comm h 238, Function.iterate_add_apply,
      pow_add, Nat.mul_comm (2^238) (2^h), Nat.mul_assoc,
      shortcutIterate_add_pow, stop, Nat.mul_left_comm (shortcutSlope h x) (2^238),
      shortcutIterate_add_pow, show shortcutStep^[238] 1 = 1 by decide +kernel,
      show shortcutSlope 238 1 = 3^119 by decide +kernel]

private theorem size {d : ℕ} (lo : d ≤ x) (stop : shortcutStep^[h] x = 1) (u : ℕ) :
    d*(shortcutSlope h x*u) ≤ 2^h*u := by
  have b := shortcutSlope_mul_le_shortcutIterate h x
  rw [stop, Nat.mul_one, Nat.mul_comm (shortcutSlope h x)] at b
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right u ((Nat.mul_le_mul_right _ lo).trans b)

theorem price_H (pos : 0 < x) (stop : shortcutStep^[h] x = 1) (pu : 0 < u) :
    2^40 * (279+2^197*(shortcutSlope h x*u)) ≤ 2^(h+238)*u := by
  have b := size (show 1 ≤ x from pos) stop u
  have a := Nat.mul_pos (Nat.two_pow_pos h) pu
  rw [pow_add, Nat.mul_comm (2^h) (2^238), Nat.mul_assoc]
  omega

theorem price_J (pos : 0 < v) (stop : shortcutStep^[h] (C v) = 1) (pu : 0 < u) :
    279+2^197*(shortcutSlope h (C v)*u) < 2^(h+171)*u := by
  have b := size (show 2^66 ≤ C v by unfold C; omega) stop u
  have a := Nat.mul_pos (Nat.two_pow_pos h) pu
  rw [pow_add, Nat.mul_comm (2^h) (2^171), Nat.mul_assoc]
  omega

private theorem strip (a y : ℕ) : shortcutStep^[a] (2^a*y) = y := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Nat.mul_assoc, Function.iterate_succ_apply, shortcutStep,
        ite_eq_left (by rw [Nat.even_iff]; omega), Nat.mul_div_cancel_left _ (by decide), ih]

/-- Every dyadic lift inherits the same H payment. -/
theorem H (pos : 0 < x) (stop : shortcutStep^[h] x = 1) (u a : ℕ) :
    Hit (2^a*(x+2^(h+238)*u)) (2^a*(x+2^(h+238)*u)/2^40+1) := by
  by_cases z : u = 0
  · refine .inl ⟨h+a,0,?_⟩
    rw [Function.iterate_add_apply, strip, z, Nat.mul_zero, Nat.add_zero, stop]
    rfl
  have cost := price_H pos stop (show 0 < u by omega)
  have b := Nat.mul_le_mul_right (x+2^(h+238)*u) (show 1 ≤ 2^a from Nat.two_pow_pos a)
  refine .inr ⟨279+2^197*(shortcutSlope h x*u), by omega, by omega, h+238+a, 260, ?_⟩
  rw [Function.iterate_add_apply, strip, translate stop]

/-- A positive lift pays strictly less than the new index itself. -/
theorem J (pos : 0 < v) (stop : shortcutStep^[h] (C v) = 1) (u : ℕ) :
    Hit (C (v+2^(h+171)*u)) (threshold (v+2^(h+171)*u)) := by
  by_cases z : u = 0
  · rw [z, Nat.mul_zero, Nat.add_zero]
    exact .inl ⟨h,0,stop⟩
  have cost := price_J pos stop (show 0 < u by omega)
  have b := wide (v+2^(h+171)*u) (by omega)
  refine .inr ⟨279+2^197*(shortcutSlope h (C v)*u), by omega, by omega, h+238, 260, ?_⟩
  rw [show C (v+2^(h+171)*u) = C v+2^(h+238)*u by
        unfold C
        rw [show h+238 = 67+(h+171) by omega, pow_add (2:ℕ) 67 (h+171), Nat.mul_assoc (2^67) (2^(h+171)) u]
        omega, translate stop]

#print axioms visitor_small
#print axioms translate
#print axioms price_H
#print axioms price_J
#print axioms H
#print axioms J
end CollatzConjecture.PairedBinaryPrefix
