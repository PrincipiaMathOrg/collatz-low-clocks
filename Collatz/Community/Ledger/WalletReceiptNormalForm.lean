import Collatz.Community.Ledger.WalletIntegerPriceHoles
namespace CollatzConjecture.WalletReceiptParallel
open WalletPhysicalSlopeGap (corner shift trits)
open private bounded from Collatz.Community.Ledger.WalletRoundedRough
local notation "T" => shortcutStep
def coeff (side : Bool) (j a : ℕ) := 2^j*3^(a+trits side)

private theorem scale {n j H : ℕ} (ni : n ≤ H) (x : j ≤ 3^H) : 2^n*j ≤ 6^H := by
  rw [show 6^H=2^H*3^H by rw [←mul_pow];rfl]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ni) x

theorem coeff_cap {j a H : ℕ} (side : Bool) (hj : j ≤ H) (ha : a ≤ H) : coeff side j a ≤ 9*6^H := by
  have cap:=scale hj (Nat.pow_le_pow_right (by decide : 0<3) ha)
  have two : 3^(trits side) ≤ 9 := by cases side <;> decide
  unfold coeff;rw [pow_add,←Nat.mul_assoc,Nat.mul_comm 9]
  exact Nat.mul_le_mul cap two

theorem relation {B D i j H : ℕ} (both : Bool) (other : Bool) (bp : 0<B) (dp : 0<D)
    (ic : i ≤ H) (jc : j ≤ H) (hit : T^[i] (corner both B)=T^[j] (corner other D)) :
    ∃a ≤ i,∃b ≤ j,∃e ≤ 2*6^H,∃f ≤ 2*6^H,coeff both j a*B+e=coeff other i b*D+f := by
  obtain ⟨a,e,ai,one,ec⟩:=bounded (corner both B) i
  obtain ⟨b,f,bj,two,fc⟩:=bounded (corner other D) j
  have eq : 2^j*(3^a*(corner both B)+e)=2^i*(3^b*(corner other D)+f) := by rw [←one,←two,hit];ring
  have back (u : Bool) (x : ℕ) (pos : 0<x) : corner u x+shift u=3^(trits u)*x := by
    cases u <;> simp [corner,shift,trits] <;> omega
  have offset (u : Bool) {k s : ℕ} (kl : k ≤ H) (sl : s ≤ H) : 2^k*3^s*shift u ≤ 6^H := by
    have cap:=scale kl (Nat.pow_le_pow_right (by decide : 0<3) sl)
    cases u <;> simp_all [shift]
  have el:=scale jc (ec.trans (Nat.pow_le_pow_right (by decide) ic))
  have fr:=scale ic (fc.trans (Nat.pow_le_pow_right (by decide) jc))
  have u:=offset other ic (bj.trans jc)
  have v:=offset both jc (ai.trans ic)
  refine ⟨a,ai,b,bj,2^j*e+2^i*3^b*shift other,by omega,2^i*f+2^j*3^a*shift both,by omega,?_⟩
  unfold coeff;rw [pow_add,pow_add];calc
    _=2^j*(3^a*(corner both B)+e)+2^j*3^a*shift both+2^i*3^b*shift other := by
      have rew:=back both B bp;nlinarith only [congrArg (fun z=>2^j*3^a*z) rew]
    _=2^i*(3^b*((corner other D)+shift other)+f)+2^j*3^a*shift both := by rw [eq];ring
    _=_ := by rw [back other D dp];ring

private theorem sep {a c x e f cap : ℕ} (ne : a≠c) (eq : a*x+e=c*x+f)
    (el : e ≤ cap) (fl : f ≤ cap) : x ≤ cap := by
  rcases lt_or_gt_of_ne ne with h|h
  · have z:=Nat.mul_le_mul_right x (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at z;omega
  · have z:=Nat.mul_le_mul_right x (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at z;omega

theorem linear {A C P Q E F U V X Y W : ℕ} (h1 : A*X+E=C*Y+F) (h2 : P*X+U=Q*Y+V)
    (ac : C ≤ 9*W) (qc : Q ≤ 9*W) (ec : E ≤ 2*W) (fc : F ≤ 2*W) (uc : U ≤ 2*W) (vc : V ≤ 2*W)
    (ne : A*Q≠P*C) : X ≤ 36*W^2 := by
  have eq : (A*Q)*X+(Q*E+C*V)=(P*C)*X+(C*U+Q*F) := by
    calc _ = Q*(A*X+E)+C*V := by ring
         _ = C*(Q*Y+V)+Q*F := by rw [h1];ring
         _ = _ := by rw [←h2];ring
  have c (a b e f : ℕ) (al : a ≤ 9*W) (bl : b ≤ 9*W) (el : e ≤ 2*W) (fl : f ≤ 2*W) : a*e+b*f ≤ 36*W^2 := by
    exact (Nat.add_le_add (Nat.mul_le_mul al el) (Nat.mul_le_mul bl fl)).trans_eq (by ring)
  exact sep ne eq (c _ _ _ _ qc ac ec vc) (c _ _ _ _ ac qc uc fc)

theorem parallel {B D i j k l H : ℕ} (cross : Bool) (bp : 0<B) (dp : 0<D)
    (ic : i ≤ H) (jc : j ≤ H) (kc : k ≤ H) (lc : l ≤ H) (big : 36*(6^H)^2 < max B D)
    (lower : T^[i] (corner false B)=T^[j] (corner cross D))
    (upper : T^[k] (corner true B)=T^[l] (corner (!cross) D)) :
    ∃a ≤ i,∃b ≤ j,∃u ≤ k,∃v ≤ l,coeff false j a*coeff (!cross) k v=coeff true l u*coeff cross i b := by
  obtain ⟨a,ai,b,bj,e,ec,f,fc,h1⟩:=relation false cross bp dp ic jc lower
  obtain ⟨u,uk,v,vl,g,gc,w,wc,h2⟩:=relation true (!cross) bp dp kc lc upper
  refine ⟨a,ai,b,bj,u,uk,v,vl,?_⟩
  by_contra ne
  have cc:=coeff_cap cross ic (bj.trans jc)
  have cq:=coeff_cap (!cross) kc (vl.trans lc)
  have ca:=coeff_cap false jc (ai.trans ic)
  have cp:=coeff_cap true lc (uk.trans kc)
  have one:=linear h1 h2 cc cq ec fc gc wc ne
  have ne' : coeff cross i b*coeff true l u≠coeff (!cross) k v*coeff false j a := by
    simpa only [Nat.mul_comm] using Ne.symm ne
  have two:=linear h1.symm h2.symm ca cp fc ec wc gc ne'
  exact (not_lt_of_ge (max_le one two)) big

#print axioms relation
#print axioms linear
#print axioms parallel
end CollatzConjecture.WalletReceiptParallel

namespace CollatzConjecture.WalletReceiptClockPair
open WalletPhysicalSlopeGap (corner trits)
open WalletReceiptParallel (parallel coeff)
local notation "T" => shortcutStep
private theorem val (k s : ℕ) : (2^k*3^s).factorization 2=k := by
  have odd : Odd (3^s:ℕ) := (by decide:Odd (3:ℕ)).pow
  rw [Nat.factorization_mul (by positivity) odd.pos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd odd.not_two_dvd_nat]
  simp [Nat.factorization_pow,Nat.Prime.factorization_self Nat.prime_two]

theorem balance {B D i j k l H : ℕ} (cross : Bool) (bp : 0<B) (dp : 0<D)
    (ic : i  ≤  H) (jc : j  ≤  H) (kc : k  ≤  H) (lc : l  ≤  H) (big : 36*(6^H)^2 < max B D)
    (lower : T^[i] (corner false B)=T^[j] (corner cross D))
    (upper : T^[k] (corner true B)=T^[l] (corner (!cross) D)) : i+l=j+k := by
  obtain ⟨a,_,b,_,u,_,v,_,eq⟩:=parallel cross bp dp ic jc kc lc big lower upper
  have form (f g : Bool) (m n a s : ℕ) : coeff f m a*coeff g n s=2^(m+n)*3^(a+trits f+(s+trits g)) := by
    unfold coeff;rw [pow_add 2,pow_add 3 (a+trits f)];ring
  rw [form,form] at eq
  have h:=congrArg (fun z:ℕ=>z.factorization 2) eq
  rw [val,val] at h
  omega

theorem common {B D i j k l H : ℕ} (cross : Bool) (bp : 0<B) (dp : 0<D)
    (ic : i  ≤  H) (jc : j  ≤  H) (kc : k  ≤  H) (lc : l  ≤  H) (big : 36*(6^H)^2 < max B D)
    (lower : T^[i] (corner false B)=T^[j] (corner cross D))
    (upper : T^[k] (corner true B)=T^[l] (corner (!cross) D)) :
    T^[max i k] (corner false B)=T^[max j l] (corner cross D) ∧
    T^[max i k] (corner true B)=T^[max j l] (corner (!cross) D) := by
  have b:=balance cross bp dp ic jc kc lc big lower upper
  by_cases le : i ≤ k
  · have jl : j ≤ l := by omega
    rw [max_eq_right le,max_eq_right jl]
    refine ⟨?_,upper⟩
    have a:=congrArg (T^[k-i]) lower
    change T^[k-i] (T^[i] _)=T^[k-i] (T^[j] _) at a
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,
      show k-i+i=k by omega,show k-i+j=l by omega] at a
    exact a
  · have ki:k ≤ i:=by omega
    have lj:l ≤ j:=by omega
    rw [max_eq_left ki,max_eq_left lj]
    refine ⟨lower,?_⟩
    have a:=congrArg (T^[i-k]) upper
    change T^[i-k] (T^[k] _)=T^[i-k] (T^[l] _) at a
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,
      show i-k+k=i by omega,show i-k+l=j by omega] at a
    exact a
#print axioms balance
#print axioms common
end CollatzConjecture.WalletReceiptClockPair
