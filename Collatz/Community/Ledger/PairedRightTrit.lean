import Collatz.Community.Ledger.PairedJointOrder


/-!
# Inverse bound at the negative seventeen cycle

The potential tracks seven powers of the complement. The ordinary
eleven-step cycle has seven odd stages, so its seven odd penalties
of 2048 exactly balance the eleven per-step allowances of 128.
-/
namespace CollatzConjecture.PairedRightTrit
local notation "T" => shortcutStep
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

private def neg (b : ℕ) := if b%2=0 then b/2 else (3*b-1)/2
private def gain (b : ℕ) := if b%2=0 then 1 else 2048
private def ok (b : ℕ) : Prop := 17≤b ∧ b≠19 ∧ b≠22 ∧ b≠28
private instance : DecidablePred ok := fun b => by unfold ok; infer_instance

private theorem back {b : ℕ} (h : ok (neg b)) : ok b := by
  unfold ok neg at *
  split at h <;> omega

/-- Only 22 exceptional small integers vary from the seventh power. -/
private def W (b : ℕ) : ℕ :=
  if 137≤b then b^7 else
  if b=17 then 450272136 else
  if b=20 then 1307544151 else
  if b=23 then 3602177082 else
  if b=25 then 7204354176 else
  if b=26 then 8042412110 else
  if b=31 then 28817416656 else
  if b=32 then 34499752618 else
  if b=34 then 57634833408 else
  if b=37 then 115269666816 else
  if b=40 then 167365651248 else
  if b=41 then 230539333632 else
  if b=43 then 275998020944 else
  if b=46 then 461078666496 else
  if b=49 then 681895087632 else
  if b=52 then 1029428750000 else
  if b=55 then 1844314669056 else
  if b=61 then 3688629338112 else
  if b=64 then 4415968335104 else
  if b=68 then 7377258676224 else
  if b=82 then 29509034704896 else
  if b=91 then 59018069409792 else
  if b=136 then 944289110556672 else
  b^7

private theorem small : ∀ b : Fin 137, b.val^7 ≤ W b.val ∧
    (ok (neg b.val) → gain b.val*W b.val ≤ 128*W (neg b.val)) := by
  decide +kernel

private theorem low (b : ℕ) : b^7 ≤ W b := by
  by_cases h : 137≤b
  · rw [W,ite_eq_left h]
  exact (small ⟨b,by omega⟩).1

private theorem step {b : ℕ} (h : ok (neg b)) :
    gain b*W b ≤ 128*W (neg b) := by
  by_cases p : 137≤b
  · apply le_trans _ (Nat.mul_le_mul_left 128 (low (neg b)))
    rw [W,ite_eq_left p]
    unfold neg gain
    split
    · rw [one_mul]
      conv => lhs; rw [show b=2*(b/2) by omega,mul_pow]
      omega
    have s : 55*b ≤ 37*((3*b-1)/2) := by omega
    have t := Nat.pow_le_pow_left s 7
    rw [mul_pow,mul_pow] at t
    omega
  exact (small ⟨b,by omega⟩).2 h

private theorem root : ok 17 ∧ W 17 ≤ 18^7 := by decide +kernel

private theorem rev {k x d : ℕ} (h : T^[k] x+17=shortcutSlope k x*d) :
    ∃ b : ℕ, ok b ∧ x+b=2^k*d ∧ 2048^(shortcutOddCount k x)*W b ≤ 128^k*W 17 := by
  induction k generalizing x d with
  | zero =>
    rw [shortcutSlope,one_mul,Function.iterate_zero_apply] at h
    exact ⟨17,root.1,by simpa using h,by simp [shortcutOddCount]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply,shortcutSlope,Nat.mul_assoc,Nat.mul_left_comm] at h
    obtain ⟨b,o,z,y⟩ := ih h
    have r : ∃ v, x+v=2^(k+1)*d ∧ neg v=b ∧ gain v=2048^(if Even x then 0 else 1) := by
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
    rw [shortcutOddCount,pow_add,←gv,Nat.mul_assoc,pow_succ' 128,Nat.mul_assoc 128]
    have u := step f
    rw [ev] at u
    apply (Nat.mul_le_mul_left _ u).trans
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ y

/-- An arbitrary number of complete cycles, with r unspent odd stages. -/
theorem sharp_le {m l y w r : ℕ} (t : T^[11*m+l] y+17=2187^m*w)
    (s : shortcutSlope (11*m+l) y * 3^r = 2187^m) :
    ∃ b, 17≤b ∧ y+b=2^(11*m+l)*(3^r*w) ∧ b ≤ 18*2^l*3^r := by
  rw [←s,Nat.mul_assoc] at t
  obtain ⟨b,hb,p,u⟩ := rev t
  refine ⟨b,hb.1,p,?_⟩
  rw [shortcutSlope_eq_three_pow,←pow_add,show 2187=(3:ℕ)^7 by decide,←pow_mul] at s
  have eq : shortcutOddCount (11*m+l) y+r=7*m := by
    rcases lt_trichotomy (shortcutOddCount (11*m+l) y+r) (7*m) with a|a|a
    · exact ((Nat.pow_lt_pow_right (by decide : 1 < (3:ℕ)) a).ne s).elim
    · exact a
    exact ((Nat.pow_lt_pow_right (by decide : 1 < (3:ℕ)) a).ne s.symm).elim
  have id : (128:ℕ)^(11*m) = 2048^(7*m) := by rw [pow_mul,pow_mul]; rfl
  have a : 2048^(7*m)*b^7 ≤ 2048^(7*m)*(18*2^l*3^r)^7 := by
    calc
      _ = 2048^r*(2048^(shortcutOddCount (11*m+l) y)*b^7) := by
        rw [←eq,pow_add]; ring
      _ ≤ (3^7)^r*(128^(11*m+l)*18^7) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) r)
        exact (Nat.mul_le_mul_left _ (low b)).trans (u.trans (Nat.mul_le_mul_left _ root.2))
      _ = _ := by
        rw [pow_add 128,id,show (128:ℕ)^l=(2^l)^7 by rw [←pow_mul,Nat.mul_comm,pow_mul]; rfl,
          show ((3:ℕ)^7)^r=(3^r)^7 by rw [←pow_mul,Nat.mul_comm,pow_mul],mul_pow,mul_pow]
        ring
  have c := Nat.le_of_mul_le_mul_left a (pow_pos (by decide) _)
  exact le_of_not_gt fun no => (Nat.pow_lt_pow_left no (by decide : 7≠0)).not_ge c

theorem strong_le {m l y w r : ℕ} (t : T^[11*m+l] y+17=2187^m*w)
    (s : shortcutSlope (11*m+l) y * 3^r = 2187^m) :
    ∃ b, 17≤b ∧ y+b=2^(11*m+l)*(3^r*w) ∧ b ≤ 32*2^l*3^r := by
  obtain ⟨b,h,p,u⟩ := sharp_le t s
  exact ⟨b,h,p,u.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))⟩

theorem strong {m l y w : ℕ} (t : T^[11*m+l] y+17=2187^m*w)
    (s : shortcutSlope (11*m+l) y=2187^m) :
    ∃ b, 17≤b ∧ y+b=2^(11*m+l)*w ∧ b≤32*2^l := by
  simpa using strong_le (r:=0) t (by simpa using s)

#print axioms sharp_le
#print axioms strong_le
#print axioms strong
end CollatzConjecture.PairedRightTrit


namespace CollatzConjecture.PairedRightTrit
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

private theorem visitor_boundary (k y m : ℕ) (h : y<2^k*m) :
    T^[k] y < 3^(O k y)*m := by
  induction k generalizing y m with
  | zero => simpa [shortcutOddCount] using h
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc] at h
    rw [Function.iterate_succ_apply,shortcutOddCount,pow_add,Nat.mul_assoc]
    apply ih
    unfold shortcutStep
    split <;> simp only [pow_zero,pow_one,one_mul] <;>
      first | rw [Nat.mul_left_comm _ 3]; omega | omega

/-- Subtract a translated block at the meeting without changing the
    parity word. The residual start is positive when the target is. -/
theorem «prefix» {k x z u : ℕ} (e : T^[k] x = z + 3^(O k x)*u) (p : 0<z) :
    ∃ b, 0<b ∧ x=b+2^k*u ∧ T^[k] b=z ∧ 3^(O k x)*b≤2^k*z := by
  have g : 2^k*u≤x := by
    by_contra! s
    have := visitor_boundary k x u s
    omega
  obtain ⟨b,r⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm] at r
  have a : 3^(O k x) = shortcutSlope k b := by
    rw [←shortcutSlope_eq_three_pow,r,shortcutSlope_add_pow]
  have t : T^[k] b=z := by
    rw [a,r,shortcutIterate_add_pow] at e
    exact Nat.add_right_cancel e
  refine ⟨b,?_,r,t,?_⟩
  · by_contra! h
    have v : T^[k] 0=0 := by
      clear t a e g r
      induction k with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',ih,shortcutStep_zero]
    rw [show b=0 by omega,v] at t
    omega
  rw [a,←t]
  exact shortcutSlope_mul_le_shortcutIterate _ _

/-- Cut before a suffix with exactly m odd steps. Strict excess in
    the whole visitor guarantees a nonempty prefix even at m = 0. -/
theorem cut {m j x : ℕ} (d : m < O j x) :
    ∃ k l, k+l=j ∧ 0<k ∧ O l (T^[k] x)=m := by
  induction j generalizing x with
  | zero => simp [shortcutOddCount] at d
  | succ j ih =>
    rw [shortcutOddCount] at d
    by_cases h : m < O j (T x)
    · obtain ⟨k,l,e,p,w⟩ := ih h
      exact ⟨k+1,l,by omega,by omega,by rw [Function.iterate_succ_apply,w]⟩
    have w : O j (T x)=m := by split at d <;> omega
    exact ⟨1,j,by omega,by decide,w⟩

#print axioms «prefix»
#print axioms cut
end CollatzConjecture.PairedRightTrit


/-!
# Delayed direct J purchases with arbitrary prescribed input trits

Use m+8 full turns about -17 and a final run of m+12 halvings.
The extra cofactor satisfies two independent equations, one preserving
the prescribed trits and one making the endpoint a B start.
-/
namespace CollatzConjecture.PairedRightTrit
open PairedOrbitCover PairedGapTransfer
local notation "T" => shortcutStep
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
private theorem linear2 (c h b : ℕ) : ∃ t w : ℕ, c+3^h*t=2^b*w := by
  induction b with
  | zero => exact ⟨0,c,by simp⟩
  | succ b ih =>
    obtain ⟨t,w,e⟩ := ih
    obtain ⟨k,dk⟩ := (show Odd 3 from ⟨1,rfl⟩).pow (n:=h)
    by_cases d : w%2=0
    · exact ⟨t,w/2,by rw [e,pow_succ,Nat.mul_assoc,show 2*(w/2)=w by omega]⟩
    refine ⟨t+2^b,(w+3^h)/2,?_⟩
    rw [Nat.mul_add,←Nat.add_assoc,e,pow_succ,Nat.mul_assoc,
      show 2*((w+3^h)/2)=w+3^h by omega]
    ring

private theorem halves (k n : ℕ) : T^[k] (2^k*n)=n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply,shortcutStep,
        ite_eq_left (by rw [Nat.even_iff]; omega),Nat.mul_div_cancel_left _ (by decide),ih]

private theorem cofactor (u D N c : ℕ) :
    ∃ w p : ℕ, N<w ∧ 2^(11*u)*w % 3^D = c % 3^D ∧
      2187^u*w + (5*2^(u+4)-17) = 2^(u+4+63)*p := by
  obtain ⟨t,z,e⟩ := linear2 c D (11*u)
  let v := z+3^D*(N+1)
  have nv : N<v := by
    have := Nat.le_mul_of_pos_left (N+1) (show 0<3^D by positivity)
    unfold v; omega
  obtain ⟨x,p,d⟩ := linear2 (2187^u*v+(5*2^(u+4)-17)) (7*u+D) (u+4+63)
  refine ⟨v+3^D*x,p,by omega,?_,?_⟩
  · have h : 2^(11*u)*(v+3^D*x)=c+3^D*(t+2^(11*u)*(N+1+x)) := by
      unfold v
      rw [Nat.mul_add, Nat.mul_add,←e]
      ring
    rw [h,Nat.add_mul_mod_self_left]
  rw [pow_add 3 (7*u),pow_mul,show (3:ℕ)^7=2187 by decide] at d
  rw [←d]
  ring

private theorem endpoint {u w p v : ℕ} (big : 0<w)
    (index : 2^67*v=2^(11*u)*w)
    (e : 2187^u*w + (5*2^(u+4)-17) = 2^(u+4+63)*p) :
    0<p ∧ p≤v ∧ T^[u+4+11*u] (C v)=B p := by
  have q : 0<p := by
    by_contra! h
    have := Nat.mul_pos (show 0<2187^u by positivity) big
    rw [show p=0 by omega,mul_zero] at e
    omega
  have z : 17 ≤ 5*2^(u+4) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤u+4 by omega)
    omega
  have small : p≤v := by
    have k : 2187^u*w ≤ 2^(u+4+63)*v := by
      have s := Nat.pow_le_pow_left (show 2187 ≤ 2^12 by decide) u
      rw [←pow_mul] at s
      rw [show u+4+63=u+67 by omega,pow_add,Nat.mul_assoc,index,←Nat.mul_assoc,←pow_add,
        show u+11*u=12*u by omega]
      exact Nat.mul_le_mul_right _ s
    have low : 5*2^(u+4)<2^(u+4+63) := by
      rw [pow_add 2 (u+4),Nat.mul_comm 5]
      exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos _)
    apply Nat.lt_succ_iff.mp
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(u+4+63))
    rw [Nat.mul_succ]
    omega
  refine ⟨q,small,?_⟩
  have y : 2187^u*w-17=2^(u+4)*B p := by
    rw [pow_add 2 (u+4),Nat.mul_assoc] at e
    rw [B,Nat.mul_sub,Nat.mul_comm _ 5]
    omega
  rw [Function.iterate_add_apply,C,index,PairedSignedLift.laps _ _ big,y,halves]

theorem arbitrary (m D N c : ℕ) :
    ∃ v p z : ℕ, N<v ∧ 0<z ∧ v=2^(11*m)*z ∧ 2048∣v ∧
      2^67*v % 3^D = c % 3^D ∧ 0<p ∧ p≤v ∧ T^[12*m+100] (C v)=B p := by
  obtain ⟨w,p,n,t,h⟩ := cofactor (m+8) D N c
  let v := 2^(11*m)*(2^21*w)
  have e : 2^67*v=2^(11*(m+8))*w := by
    unfold v
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,←pow_add]
    congr 2
    omega
  have z : 0<w := by omega
  obtain ⟨a,b,d⟩ := endpoint z e h
  refine ⟨v,p,2^21*w,?_,by positivity,rfl,?_,by rwa [e],a,b,?_⟩
  · exact n.trans_le ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 21)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 2048 ∣ 2^21) _) _
  rw [show 12*m+100=m+8+4+11*(m+8) by omega]
  exact d

theorem paid (m D N : ℕ) :
    ∃ v p z r : ℕ, N<v ∧ 0<z ∧ v=2^(11*m)*z ∧ 2048∣v ∧
      2^67*v % 3^D = 64 % 3^D ∧ 0<p ∧ p<threshold v ∧ 11*m<r ∧ T^[r] (C v)=B p := by
  obtain ⟨v,p,z,n,o,e,f,t,a,b,c⟩ := arbitrary m D N 64
  exact ⟨v,p,z,12*m+100,n,o,e,f,t,a,b.trans_lt (wide v (by omega)),by omega,c⟩

#print axioms arbitrary
#print axioms paid
end CollatzConjecture.PairedRightTrit


/-! # The price exclusion for arbitrary powers of three

Choose the outgoing C scale N congruent to 64 at trit depth D.
On stripping any extra odds, the small positive representative
of the inverse prefix is too small to carry a B or C address.
-/
namespace CollatzConjecture.PairedRightTrit
open Function PairedOrbitCover PairedGapTransfer
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
local notation "O" => shortcutOddCount
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
variable {b m l k r j i t D N v x w y z : ℕ}

def Target (x v : ℕ) :=
    x<2^40*threshold v ∨
    (∃ p, 0<p ∧ p<threshold v ∧ x=B p) ∨
    (∃ u, 0<u ∧ threshold u<threshold v ∧ x=C u)

private theorem prices (v0 : 0<v) (low : 2048∣v) (h : Target x v) :
    x≤2^17*(2^67*v) ∧
    (x<C v ∨ ∃ p, 0<p ∧ p≤2^61*v ∧ x=B p) ∧
    (100*x<2^67*v ∨ (2^63∣x+5) ∨ (2^63∣x+17)) := by
  have a : factor v=257 := by unfold factor; split_ifs <;> omega
  have e : threshold v=1184256*v := by rw [threshold,a]
  rcases h with b|⟨p,o,f,c⟩|⟨u,o,f,c⟩
  · exact ⟨by omega,.inl (by unfold C; omega),.inl (by omega)⟩
  · unfold B at c
    exact ⟨by omega,.inr ⟨p,o,by omega,c⟩,.inr (.inl (by omega))⟩
  have d := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 4608 (band u).1)
  unfold threshold at f e
  unfold C at c
  exact ⟨by omega,.inl (by unfold C; omega),.inr (.inr (by omega))⟩

/-- At excess odd count r, the right trits give a small positive
ordinary remainder. The extra clock l charges a dyadic shift. -/
theorem residual (turn : N=2^(11*m)*w) (a : N=3^r*z+64)
    (e : T^[j] x+17=2187^m*w) (o : O j x=7*m+r) (p : 0<r) :
    ∃ l b, j=11*m+l ∧ 0<l ∧ 0<b ∧ x=b+2^l*z ∧ 3^r*b<2^l*64 := by
  obtain ⟨t,k,g,d,f⟩ := cut (x:=x) (m:=7*m) (j:=j) (by omega)
  have h : T^[k] (T^[t] x)+17=2187^m*w := by rw [←iterate_add_apply,Nat.add_comm k t,g,e]
  have s : S k (T^[t] x)=2187^m := by
    rw [shortcutSlope_eq_three_pow,f,pow_mul]; rfl
  obtain ⟨l,u,b,_,_,_⟩ := PairedSignedLift.extra h s
  subst k
  obtain ⟨b,pb,vb,bb⟩ := strong h s
  rw [pow_add,Nat.mul_comm (2^(11*m)),Nat.mul_assoc,←turn,a,Nat.mul_add] at vb
  rw [←g,shortcutOddCount_iterate_add,f] at o
  have ot : O t x=r := by omega
  have g' : T^[t] x= (2^l*64-b)+3^(O t x)*(2^l*z) := by
    rw [ot,Nat.mul_left_comm (3^r)]
    omega
  have := Nat.two_pow_pos l
  obtain ⟨c,c₀,eq,_,up⟩ := «prefix» g' (by omega)
  rw [ot] at up
  refine ⟨t+l,c,by omega,by omega,c₀,by rw [pow_add,Nat.mul_assoc,eq],?_⟩
  rw [pow_add,Nat.mul_assoc]
  exact lt_of_le_of_lt up (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _))

private theorem congr {a : ℕ} (eq : 2^67*v=3^D*z+64) (b : a≤D) :
    ∃ u, 2^67*v=3^a*u+64 ∧ 64∣u := by
  obtain ⟨q,t⟩ := Nat.pow_dvd_pow 3 b
  rw [t,Nat.mul_assoc] at eq
  refine ⟨q*z,eq,?_⟩
  apply (Nat.Coprime.pow_right a (show Nat.Coprime 64 3 by decide)).dvd_of_dvd_mul_left
  omega

private theorem aligned (pv : 0<v) (o : 2048∣v) (h : Target x v)
    (a : x=2^l*z+b) (u : 64∣z) (s : 2^67*v=3^r*z+64)
    (p : 0<b) (q : 3^r*b<2^l*64) (rr : 0<r) : False := by
  obtain ⟨hi,_,m⟩ := prices pv o h
  have pos : 0<z := by
    by_contra! no
    rw [show z=0 by omega,Nat.mul_zero] at s
    omega
  have cut : b*(3^r*z)<x*64 := by
    calc
      _ = 3^r*b*z := by ring
      _ < 2^l*64*z := Nat.mul_lt_mul_of_pos_right q pos
      _ = 2^l*z*64 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have lo := Nat.mul_le_mul_right (3^r*z) (show 1≤b by omega)
  have pow : 3≤3^r := Nat.pow_le_pow_right (by decide : 0<3) rr
  have up := Nat.mul_le_mul_right b pow
  have cap : b<2^25 := by
    by_contra! lt
    have := Nat.mul_le_mul_right (3^r*z) lt
    omega
  rcases m with t|t|t
  · omega
  · have : 2^(min 63 (l+6))∣b+5 := by
      have d : 2^(l+6)∣2^l*z := by rw [pow_add]; exact Nat.mul_dvd_mul (dvd_refl _) u
      have e := (Nat.pow_dvd_pow 2 (min_le_left 63 (l+6))).trans t
      rw [a,Nat.add_assoc] at e
      exact (Nat.dvd_add_iff_right ((Nat.pow_dvd_pow 2 (min_le_right 63 (l+6))).trans d)).mpr e
    have g := Nat.le_of_dvd (by omega : 0<b+5) this
    rcases le_total 63 (l+6) with f|f
    · rw [min_eq_left f] at g; omega
    rw [min_eq_right f,pow_add] at g
    have := Nat.two_pow_pos l
    omega
  have : 2^(min 63 (l+6))∣b+17 := by
    have d : 2^(l+6)∣2^l*z := by rw [pow_add]; exact Nat.mul_dvd_mul (dvd_refl _) u
    have e := (Nat.pow_dvd_pow 2 (min_le_left 63 (l+6))).trans t
    rw [a,Nat.add_assoc] at e
    exact (Nat.dvd_add_iff_right ((Nat.pow_dvd_pow 2 (min_le_right 63 (l+6))).trans d)).mpr e
  have g := Nat.le_of_dvd (by omega : 0<b+17) this
  rcases le_total 63 (l+6) with f|f
  · rw [min_eq_left f] at g; omega
  rw [min_eq_right f,pow_add] at g
  have := Nat.two_pow_pos l
  omega

theorem excess (pv : 0<v) (low : 2048∣v) (turn : 2^67*v=2^(11*m)*w)
    (div : 2^63∣w) (trit : 2^67*v=3^D*z+64) (tar : Target x v) (e : T^[j] x+17=2187^m*w) :
    7*m+D < O j x := by
  by_contra! b
  obtain ⟨hi,old,_⟩ := prices pv low tar
  by_cases small : j≤11*m
  · rcases old with less|⟨p,p₀,price,rfl⟩
    · have := PairedSignedLift.first small e
      unfold C at less
      omega
    exact PairedSignedLift.no_B small div (by omega) p₀ (by unfold B; omega) e
  by_cases little : O j x≤7*m
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 11*m≤j by omega)
    obtain ⟨r,f⟩ := Nat.exists_eq_add_of_le little
    have s : S (11*m+l) x*3^r=2187^m := by
      rw [shortcutSlope_eq_three_pow,←pow_add,←f,pow_mul]; rfl
    obtain ⟨c,cp,z₀,z₁⟩ := sharp_le e s
    rw [show 2^(11*m+l)*(3^r*w)=(2^l*3^r)*(2^(11*m)*w) by rw [pow_add];ring,
      ←turn] at z₀
    rw [Nat.mul_assoc] at z₁
    have t : 2≤2^l*3^r :=
      (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤l by omega)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    have L := Nat.mul_le_mul_right (2^67*v) t
    have A := Nat.mul_le_mul_left (2^l*3^r) (show 2^67≤2^67*v by omega)
    have M : 2^l*3^r ≤ 2^18 := by
      by_contra! big
      have H := Nat.mul_le_mul_right (2^67*v) big
      rw [Nat.succ_mul] at H
      omega
    rcases old with less|⟨p,p₀,price,rfl⟩
    · unfold C at less; omega
    have dvd : 2^67 ∣ B p+c := z₀.symm ▸ (dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _)
    unfold B at dvd
    omega
  obtain ⟨r,f⟩ := Nat.exists_eq_add_of_le (show 7*m≤O j x by omega)
  have pr : 0<r := by omega
  obtain ⟨u,g,cap⟩ := congr trit (show r≤D by omega)
  obtain ⟨l,c,_,_,p,rw₀,o⟩ := residual turn g e f pr
  exact aligned pv low tar (by rw [rw₀,Nat.add_comm]) cap g p o pr

#print axioms residual
#print axioms excess
end CollatzConjecture.PairedRightTrit


namespace CollatzConjecture.PairedRightTrit
open Function
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
local notation "O" => shortcutOddCount
set_option maxHeartbeats 3000000

/-- Charge only the first k inputs. The following l steps retain
    the accumulated distortion, with no size restriction on them. -/
theorem portion {k l y M : ℕ} (h : ∀ r, r<k → T^[r] y%2=1 → 3*T^[r] y≤M) :
    S (k+l) y*y*(M+O k y) ≤ 2^(k+l)*T^[k+l] y*M := by
  induction k generalizing y with
  | zero =>
    rw [shortcutOddCount,Nat.add_zero,Nat.zero_add]
    exact Nat.mul_le_mul_right _ (shortcutSlope_mul_le_shortcutIterate l y)
  | succ k ih =>
    have next := ih (y:=T y) (fun r u => by
      rw [←iterate_succ_apply]
      exact h (r+1) (by omega))
    have first : (if Even y then 1 else 3)*y*(M+O (k+1) y) ≤
        2*T y*(M+O k (T y)) := by
      rw [shortcutOddCount_succ_mod]
      split
      · rename_i e
        have a := Nat.even_iff.mp e
        rw [a,Nat.add_zero,one_mul,shortcutStep_of_mod_two_eq_zero a,
          show 2*(y/2)=y by omega]
      rename_i e
      have a : y%2=1 := Nat.not_even_iff.mp e
      have b : 3*y≤M := h 0 (Nat.zero_lt_succ _) a
      have c := two_mul_shortcutStep_of_mod_two_eq_one a
      rw [c,a,Nat.add_mul,Nat.one_mul,←Nat.add_assoc M,Nat.mul_add _ _ 1,Nat.mul_one]
      omega
    rw [Nat.succ_add,shortcutSlope,iterate_succ_apply,pow_succ']
    calc
      _ = S (k+l) (T y)*((if Even y then 1 else 3)*y*(M+O (k+1) y)) := by ring
      _ ≤ S (k+l) (T y)*(2*T y*(M+O k (T y))) := Nat.mul_le_mul_left _ first
      _ = 2*(S (k+l) (T y)*T y*(M+O k (T y))) := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 next

private theorem counted_turn (z : ℕ) (o : 0<z) :
    O 11 (2^11*z-17)=7 ∧ T^[11] (2^11*z-17)=2187*z-17 := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
  rw [show 2^11*(w+1)-17=2031+2^11*w by omega,shortcutOddCount_add_pow,
    shortcutIterate_add_pow,show T^[11] 2031=2170 by decide +kernel,
    show S 11 2031=2187 by decide +kernel,show O 11 2031=7 by decide +kernel]
  omega

theorem lap_count (m z : ℕ) (o : 0<z) :
    O (11*m) (2^(11*m)*z-17)=7*m := by
  induction m generalizing z with
  | zero => simp [shortcutOddCount]
  | succ m ih =>
    obtain ⟨a,b⟩ := counted_turn _ (Nat.mul_pos (Nat.two_pow_pos (11*m)) o)
    rw [Nat.mul_succ,Nat.add_comm (11*m),shortcutOddCount_iterate_add,pow_add,
      Nat.mul_assoc,a,b,Nat.mul_left_comm 2187,ih _ (by omega)]
    omega

#print axioms portion
#print axioms lap_count
end CollatzConjecture.PairedRightTrit

namespace CollatzConjecture.PairedRightTrit
open Function PairedOrbitCover PairedGapTransfer
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
local notation "S" => shortcutSlope
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
variable {m l j f i k x y v z w D N q : ℕ}

theorem discount (turn : N=2^(11*m)*w) (a : N=3^D*z+64) (p : 0<D) (n : 64<N)
    (e : T^[l] y+17=2187^m*w) (o : O l y=7*m+D) :
    2^l*T^[l] y*(N-64) < S l y*y*N := by
  obtain ⟨r,b,h,_,_,u,_⟩ := residual turn a e o p
  calc
    _ < 2^l*(2187^m*w)*(N-64) := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) (by omega)
    _ = S l y*(2^r*z)*N := by
      rw [shortcutSlope_eq_three_pow,o,pow_add,pow_mul,
        show N-64=3^D*z by omega,h,pow_add,turn,show 3^7=(2187:ℕ) by decide]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

private theorem high (turn : N=2^(11*m)*w) (a : N=3^D*z+64) (p : 0<D) (n : 128≤N)
    (e : T^[f+q] y+17=2187^m*w) (o : O (f+q) y=7*m+D)
    (front : D≤O f y) :
    ∃ r, r<f ∧ (T^[r] y)%2=1 ∧ D*(N-64)<192*T^[r] y := by
  have u := discount turn a p (by omega) e o
  let M := D*(N-64)/64
  have ge := Nat.mul_le_mul_right (N-64) front
  have t := Nat.mul_le_mul_right (N-64) (show 1≤D from p)
  have a₀ : 0<M := by unfold M; omega
  have b : N*M≤(M+O f y)*(N-64) := by
    rw [Nat.add_mul,Nat.mul_sub, Nat.mul_comm M N]
    unfold M at *
    omega
  by_contra! no
  have c := portion (y:=y) (M:=M) (k:=f) (l:=q) (by
    intro r h odd
    have := no r h odd
    unfold M
    omega)
  apply (Nat.mul_lt_mul_of_pos_right u a₀).not_ge
  calc
    _ = S (f+q) y*y*(N*M) := by ring
    _ ≤ S (f+q) y*y*((M+O f y)*(N-64)) := Nat.mul_le_mul_left _ b
    _ = S (f+q) y*y*(M+O f y)*(N-64) := by ring
    _ ≤ _ := by convert Nat.mul_le_mul_right (N-64) c using 1; ring

/-- Every visitor in the original three J tests spends over D odd
inputs and passes above an explicit height strictly before meeting.
Only the primary clock has a bound. -/
theorem barrier (pv : 0<v) (low : 2048∣v) (b : v=2^(11*m)*w)
    (trit : 2^67*v%3^D=64%3^D) (d : 4≤D) (f : i≤11*m)
    (tar : Target x v) (e : T^[j] x=T^[i] (C v)) :
    D+O i (C v)<O j x ∧
    ∃ k, 0<k ∧ k<j ∧ (T^[k] x)%2=1 ∧ D*(2^67*v-64)<192*T^[k] x := by
  have turn : 2^67*v=2^(11*m)*(2^67*w) := by rw [b]; ring
  have tre : 2^67*v%3^D=64 := by
    rw [trit,Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le (show 64<3^4 by decide) (Nat.pow_le_pow_right (by decide) d)
  obtain ⟨z,a⟩ : ∃ z, 2^67*v=3^D*z+64 :=
    ⟨2^67*v/3^D,by rw [←tre,Nat.div_add_mod]⟩
  obtain ⟨q,h⟩ := Nat.exists_eq_add_of_le f
  have pw : 0<2^67*w := by
    have : 0<w := Nat.pos_of_mul_pos_left (b ▸ pv : 0<2^(11*m)*w)
    positivity
  have endpoint := PairedSignedLift.laps m (2^67*w) pw
  have odd := lap_count m (2^67*w) pw
  rw [←turn] at endpoint odd
  have meet : T^[j+q] x+17=2187^m*(2^67*w) := by
    rw [Nat.add_comm j,iterate_add_apply,e,←iterate_add_apply,Nat.add_comm q i,←h,C,
      endpoint,Nat.sub_add_cancel]
    exact (show 17≤2^67*w by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have bound := excess pv low turn (by exact ⟨16*w,by ring⟩) a tar meet
  change O (11*m) (C v)=7*m at odd
  rw [h,shortcutOddCount_iterate_add,←e] at odd
  have u := bound
  rw [shortcutOddCount_iterate_add] at u
  refine ⟨by omega,?_⟩
  obtain ⟨k,l,t,p,o⟩ := cut bound
  have b₀ := shortcutOddCount_iterate_add k l x
  rw [t,o,shortcutOddCount_iterate_add] at b₀
  have less : k<j := by
    by_contra! le
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [shortcutOddCount_iterate_add] at b₀
    omega
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le less.le
  have count := shortcutOddCount_iterate_add k s x
  rw [←hs] at count
  rw [show l=s+q by omega] at o
  have g : T^[s+q] (T^[k] x)+17=2187^m*(2^67*w) := by
    rw [←iterate_add_apply,show s+q+k=j+q by omega,meet]
  obtain ⟨r,r₀,r₁,r₂⟩ := high turn a (by omega) (by omega) g o (by omega)
  exact ⟨r+k,by omega,by omega,by rw [iterate_add_apply]; exact r₁,
    by rw [iterate_add_apply]; exact r₂⟩

#print axioms discount
#print axioms barrier
end CollatzConjecture.PairedRightTrit

namespace CollatzConjecture.PairedRightTrit
open Function PairedOrbitCover PairedGapTransfer
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

/-- Arbitrarily large ordinary indices at minimum tariff, with no clock
cap on the visiting arm. All three earlier tests obey the same bounds,
yet the right-hand purchase occurs at the exact displayed clock. -/
theorem successes (m D N : ℕ) (d : 4≤D) :
    ∃ v p, N<v ∧ 2048∣v ∧ ¬3∣v ∧ factor v=257 ∧
      2^67*v%3^D=64%3^D ∧ 0<p ∧ p≤v ∧ p<threshold v ∧
      T^[12*m+100] (C v)=B p ∧ Hit (C v) (threshold v) ∧
      ∀ i j x, i≤11*m → Target x v → T^[j] x=T^[i] (C v) →
        D+O i (C v)<O j x ∧
        ∃ k, 0<k ∧ k<j ∧ (T^[k] x)%2=1 ∧ D*(2^67*v-64)<192*T^[k] x := by
  obtain ⟨v,p,z,n,o,e,f,t,a,b,c⟩ := arbitrary m D N 64
  have pv : 0<v := by omega
  have price : p<threshold v := b.trans_lt (wide v pv)
  have unit : ¬3∣v := by
    intro div
    have h : 3 ∣ 2^67*v%3^D := by
      apply Nat.dvd_mod_iff (show 3∣3^D from dvd_pow_self _ (by omega)) |>.mpr
      exact dvd_mul_of_dvd_right div _
    rw [t,Nat.mod_eq_of_lt (lt_of_lt_of_le (show 64<3^4 by decide)
      (Nat.pow_le_pow_right (by decide) d))] at h
    omega
  exact ⟨v,p,n,f,unit,by unfold factor; split_ifs; omega,t,a,b,price,c,
    .inr ⟨p,a,price,12*m+100,0,c⟩,fun _ _ _ le => barrier pv f e t d le⟩

#print axioms successes
end CollatzConjecture.PairedRightTrit
