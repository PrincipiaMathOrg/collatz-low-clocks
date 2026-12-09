import Collatz.Community.Ledger.ThreeRiseSoundness
import Mathlib.NumberTheory.Multiplicity

/-!
An uncapped logarithmic two-rise bound for first fall one and next odd
cofactor one. Standard order/LTE and the original Run definitions retain
their attribution. This is a universal integer-trajectory subfamily theorem,
not the proposed full uniform theorem, a cycle bound, or a novelty claim.
-/
namespace CollatzConjecture.NextCofactorOneRiseBound
open ThreeRiseArithmetic
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

private theorem three_order_lower {a k t : ℕ} (ha : 1≤a) (hk : 0<k)
    (hp : 3^a*t+1=2^k) : 2*3^(a-1)≤k := by
  have hmod : (2:ℕ)^k%3=1 := by
    rw [←hp, Nat.add_mod, Nat.mul_mod,
      Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega : a≠0))]
    norm_num
  have hEven : Even k := by
    rcases Nat.even_or_odd k with he | ho
    · exact he
    · obtain ⟨j,hj⟩ := ho
      have hj' : k=2*j+1 := by omega
      rw [hj',pow_add,pow_mul] at hmod
      norm_num [Nat.mul_mod,Nat.pow_mod] at hmod
  obtain ⟨s,hs⟩ := hEven
  have hks : k=2*s := by omega
  have hsp : 0<s := by omega
  have hfour : 3^a*t+1=(4:ℕ)^s := by
    rw [hp,hks,pow_mul]
    norm_num
  have h4p : 1<(4:ℕ)^s := by
    calc
      1<(4:ℕ)^1 := by norm_num
      _≤4^s := Nat.pow_le_pow_right (by decide : 0<(4:ℕ)) (by omega)
  have hd : (3:ℕ)^a∣4^s-1 := ⟨t,by omega⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hLTE : multiplicity 3 ((4:ℕ)^s-1)=1+multiplicity 3 s := by
    have h3 : multiplicity 3 (3:ℕ)=1 := Nat.multiplicity_self (by decide)
    simpa only [one_pow,h3] using
      (Nat.multiplicity_pow_sub_pow (p:=3) (x:=4) (y:=1) (n:=s)
        (by decide : Odd (3:ℕ)) (by decide : (1:ℕ)<4)
        (by decide : (3:ℕ)∣4-1) (by decide : ¬(3:ℕ)∣4)
        (by omega : s≠0))
  have hav : a ≤ multiplicity 3 ((4:ℕ)^s-1) :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : (3:ℕ)≠1) (by omega)).mp hd
  have hsd : (3:ℕ)^(a-1)∣s :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : (3:ℕ)≠1)
      (by omega : s≠0)).mpr (by omega)
  have hsl : (3:ℕ)^(a-1) ≤ s := Nat.le_of_dvd hsp hsd
  omega

private theorem order_linear_lower {a : ℕ} (ha : 3≤a) :
    4*a≤2*3^(a-1) := by
  obtain ⟨j,rfl⟩ : ∃j,a=3+j := ⟨a-3,by omega⟩
  induction j with
  | zero => norm_num
  | succ j ih =>
    have he : 3+(j+1)-1=(3+j-1)+1 := by omega
    rw [he,pow_succ]
    omega

private theorem three_plus_one_le_four_pow (a : ℕ) (ha : 1≤a) :
    3^a+1≤(4:ℕ)^a := by
  obtain ⟨j,rfl⟩ : ∃j,a=1+j := ⟨a-1,by omega⟩
  induction j with
  | zero => norm_num
  | succ j ih =>
    have he : 1+(j+1)=(1+j)+1 := by omega
    rw [he]
    rw [pow_succ,pow_succ]
    have hp : 0<(3:ℕ)^(1+j) := by positivity
    omega

/-- The multiplicative-order constraint bounds the first-rise power by the
source height, with no upper cap on that height or either cofactor. -/
theorem first_power_bound {N a b x y : ℕ} (hN : 2≤N)
    (r : Run a 1 x y) (hy : y+1=2^b) (hb : 1≤b)
    (hsource : x+1≤2^N) : 3^a+1≤2*N := by
  obtain ⟨t,ht,_,hx,hr⟩ := run_quotient r
  have ha := r.apos
  have hp : 3^a*t+1=(2:ℕ)^(b+1) := by
    rw [pow_succ]
    norm_num at hr
    omega
  have horder := three_order_lower ha (by omega : 0<b+1) hp
  have hsum : b+1≤N+a := by
    have hpow : (2:ℕ)^(b+1)≤2^(N+a) := by
      calc
        _=3^a*t+1 := hp.symm
        _≤(3^a+1)*t := by nlinarith
        _≤4^a*t := Nat.mul_le_mul_right t (three_plus_one_le_four_pow a ha)
        _=2^a*(x+1) := by rw [hx,show (4:ℕ)^a=2^a*2^a by rw [←mul_pow];norm_num];ring
        _≤2^a*2^N := Nat.mul_le_mul_left _ hsource
        _=2^(N+a) := by rw [pow_add];ring
    by_contra! hn
    have := Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) hn
    omega
  have hbound : 3^a≤2*N := by
    by_cases ha1 : a=1
    · subst a
      norm_num
      omega
    by_cases ha2 : a=2
    · subst a
      norm_num at horder hr hx hp ⊢
      have h64 : 64≤(2:ℕ)^(b+1) := by
        calc
          64=(2:ℕ)^6 := by norm_num
          _≤2^(b+1) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega)
      have ht7 : 7≤t := by omega
      have h28 : 28≤(2:ℕ)^N := by nlinarith [hsource]
      have hN5 : 5≤N := by
        by_contra! hn
        have hu : (2:ℕ)^N≤2^4 := by gcongr;omega
        norm_num at hu
        omega
      omega
    · have ha3 : 3≤a := by omega
      have hlin := order_linear_lower ha3
      have h3a : 3*a≤N := by omega
      have he : (3:ℕ)^a=3*3^(a-1) := by
        calc
          3^a=3^((a-1)+1) := by congr 1;omega
          _=3*3^(a-1) := by rw [pow_succ];ring
      omega
  have hodd : (3:ℕ)^a%2=1 := by simp [Nat.pow_mod]
  omega

/-- Exact integer form of the logarithmic bound. The next Run's odd cofactor
is one; the initial odd cofactor is unrestricted. -/
theorem power_score_bound {N a b f x y z : ℕ} (hN : 2≤N)
    (r₁ : Run a 1 x y) (r₂ : Run b f y z)
    (hy : y+1=2^b) (hsource : x+1≤2^N) :
    2^(a+b)≤N*2^N := by
  have hpower := first_power_bound hN r₁ hy r₂.apos hsource
  obtain ⟨t,ht,_,hx,hr⟩ := run_quotient r₁
  have hscore : 2*(2:ℕ)^(a+b)=3^a*(x+1)+2^a := by
    rw [pow_add,hx]
    norm_num at hr
    nlinarith [congrArg (fun q : ℕ => 2^a*q) hy]
  have ht1 : 2^a≤x+1 := by rw [hx];nlinarith
  nlinarith [Nat.mul_le_mul_right (x+1) hpower,
    Nat.mul_le_mul_left N hsource]

/-- Uniform all-height logarithmic branch bound, without any finite census. -/
theorem score_bound {N a b f x y z : ℕ} (hN : 2≤N)
    (r₁ : Run a 1 x y) (r₂ : Run b f y z)
    (hy : y+1=2^b) (hsource : x+1≤2^N) :
    a+b≤N+Nat.log2 N := by
  have hp := power_score_bound hN r₁ r₂ hy hsource
  by_contra! hn
  have hl : N<(2:ℕ)^(Nat.log2 N+1) := Nat.lt_log2_self
  have hpow : (2:ℕ)^(N+(Nat.log2 N+1))≤2^(a+b) :=
    Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega)
  rw [pow_add] at hpow
  have hlt := Nat.mul_lt_mul_of_pos_left hl (show 0<(2:ℕ)^N by positivity)
  nlinarith

/-- The source-height-one exception is exactly the trivial fixed Run pair. -/
theorem height_one_score {a b f x y z : ℕ}
    (r₁ : Run a 1 x y) (r₂ : Run b f y z)
    (hy : y+1=2^b) (hsource : x+1≤2^1) : a+b=2 := by
  have ha := run_source_bound r₁ hsource
  have ha1 : a=1 := by have := r₁.apos;omega
  subst a
  obtain ⟨t,ht,_,hx,hr⟩ := run_quotient r₁
  norm_num at hx hr hsource
  have ht1 : t=1 := by omega
  subst t
  have hy1 : y=1 := by omega
  have hb : b≤1 := run_source_bound r₂ (by simp [hy1])
  have hb1 : b=1 := by have := r₂.apos;omega
  omega

#print axioms first_power_bound
#print axioms power_score_bound
#print axioms score_bound
#print axioms height_one_score
end CollatzConjecture.NextCofactorOneRiseBound
