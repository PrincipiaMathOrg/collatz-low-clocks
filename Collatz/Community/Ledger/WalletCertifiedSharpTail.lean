import Collatz.Community.Ledger.WalletPairClockOrder
import Collatz.Community.Ledger.WalletGainClockLaw
namespace CollatzConjecture.WalletPairResidence
open PairedWalk (lo hi)
def delay : ℕ→ℤ→ℕ
  | 0,_=>1
  | v+1,c=>if c%2=0 then 1+delay v (c/2) else 0
theorem cap (v:ℕ) (c:ℤ) : delay v c≤v+1 :=by
  induction v generalizing c with
  | zero=>simp [delay]
  | succ v ih=>simp only [delay];split <;> have:=ih (c/2) <;> omega
theorem odd {v:ℕ} {c:ℤ} (positive:0<v) (od:c%2=1) : delay v c=0 :=by
  cases v with
  | zero=>omega
  | succ v=>simp [delay,show c%2≠0 by omega]
theorem fork (v:ℕ) (x a:ℤ) (od:a%2=1) :
    delay (v+1) x+delay (v+1) (3*x-2^v*a)=2*delay v x :=by
  induction v generalizing x with
  | zero=>
    by_cases ev:x%2=0
    · simp [delay,ev,show (3*x-1*a)%2≠0 by omega,show (3*x-a)%2≠0 by omega]
    · simp [delay,ev,show (3*x-a)%2=0 by omega]
  | succ v ih=>
    rw [pow_succ' (2:ℤ) v,mul_assoc]
    by_cases ev:x%2=0
    · have par:(3*x-2*(2^v*a))%2=0:=by omega
      have next:(3*x-2*(2^v*a))/2=3*(x/2)-2^v*a:=by omega
      have hh:=ih (x/2)
      simp only [delay,ev,par,ite_true,next]
      simp only [delay] at hh
      omega
    · have par:(3*x-2*(2^v*a))%2≠0:=by omega
      simp only [delay,ev,par,ite_false]
theorem holding {j v:ℕ} (a c:ℤ) (shape:(3:ℤ)^j-1=2^(v+1)*a)
    (od:a%2=1) (even:c%2=0) :
    delay (v+1) (lo (j,c)).2+delay (v+1) (hi (j,c)).2+2=2*delay (v+1) c :=by
  have h:=fork v (c/2) a od
  have exp:(3:ℤ)^j-1=2*(2^v*a):=by rw [shape,pow_succ',mul_assoc]
  have eq:(3*c+1-3^j)/2=3*(c/2)-2^v*a:=by omega
  simp only [lo,hi,even,ite_true,eq]
  conv_rhs=>rw [delay,if_pos even]
  omega
theorem plateau (v:ℕ) (u:ℤ) : delay v (2^v*u)=v+1 :=by
  induction v with
  | zero=>simp [delay]
  | succ v ih=>
    rw [pow_succ',mul_assoc,delay]
    simp [ih];omega
theorem lower (r v:ℕ) (u:ℤ) (od:u%2=1) (under:r<v) : delay v (2^r*u)=r :=by
  induction r generalizing v with
  | zero=>simpa using odd (by omega:0<v) od
  | succ r ih=>
    cases v with
    | zero=>omega
    | succ v=>
      rw [pow_succ',mul_assoc,delay]
      simp [ih v (by omega)]
      omega
end CollatzConjecture.WalletPairResidence
namespace CollatzConjecture.WalletResidenceFees
open Nat
noncomputable def v (k:ℕ):ℕ:=multiplicity 2 (3^k-1)
noncomputable def fee (k:ℕ):ℕ:=v k+1
theorem valued {j:ℕ} (jp:0<j) : ∃ r a,v j=r+1 ∧ (3:ℤ)^j-1=2^(r+1)*a ∧ a%2=1 :=by
  have large:=Nat.one_lt_pow (a:=3) (n:=j) (by omega) (by decide)
  have even:Even ((3:ℕ)^j-1):=by
    have o:Odd ((3:ℕ)^j):=(by decide:Odd (3:ℕ)).pow
    obtain ⟨t,ht⟩:=o;exact ⟨t,by omega⟩
  have pos:1≤v j:=(multiplicity_dvd_iff_le (by omega)).mp (by simpa using even.two_dvd)
  have cap:2^(v j)∣(3:ℕ)^j-1:=pow_multiplicity_dvd _ _
  have miss:¬2^(v j+1)∣(3:ℕ)^j-1:=pow_succ_multiplicity_not_dvd (by omega)
  obtain ⟨a,eq⟩:=cap
  have nd:¬2∣a:=by
    rintro ⟨t,h⟩;apply miss;refine ⟨t,?_⟩;rw [eq,h,pow_succ];ring
  have vv:v j=(v j-1)+1:=by omega
  refine ⟨v j-1,(a:ℤ),vv,?_,by omega⟩
  rw [←vv]
  have e:=congrArg (fun x:ℕ=>(x:ℤ)) eq
  simpa only [Nat.cast_sub large.le,Nat.cast_mul,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using e
theorem sum_upto (n:ℕ) : ∑ j∈Finset.range n,fee (j+1)≤2*n+n/2+multiplicity 2 n.factorial :=by
  induction n with
  | zero=>simp
  | succ n ih=>
    obtain ⟨w,wl,miss⟩:=WalletPairGradeTime.force (j:=n+1) (by omega)
    have nz:1<(3:ℕ)^(n+1):=Nat.one_lt_pow (by omega) (by decide)
    have zz:¬(2:ℕ)^(w+1)∣3^(n+1)-1:=by
      intro dv;apply miss
      simpa only [Nat.cast_sub nz.le,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using Int.ofNat_dvd.mpr dv
    have bound:v (n+1)≤w:=by
      unfold v
      have no:=mt (multiplicity_dvd_iff_le (p:=2) (show 3^(n+1)-1≠0 by omega)).mpr zz
      omega
    rw [Finset.sum_range_succ,Nat.factorial_succ,Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero _)]
    unfold fee at *;split at wl <;> omega
theorem sum_fee (n:ℕ) : (∑ j∈Finset.range n,fee (j+1))≤4*n :=by
  have:=sum_upto n;have:=multiplicity_factorial_le 2 n;omega
end CollatzConjecture.WalletResidenceFees
namespace CollatzConjecture.WalletGreenKernel
def green (w:ℕ→ℕ) (J k:ℕ):ℕ:=∑ t∈Finset.range J,2*min k (t+1)*w (t+1)
theorem cap (w:ℕ→ℕ) (J k:ℕ) : green w J k≤2*k*(∑ t∈Finset.range J,w (t+1)) :=by
  unfold green
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun t _=>Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_le_left _ _)))
theorem second (w:ℕ→ℕ) (J j:ℕ) (mem:j<J) :
    green w J (j+2)+green w J j+2*w (j+1)=2*green w J (j+1) :=by
  have local_eq (t:ℕ):
      2*min (j+2) (t+1)*w (t+1)+2*min j (t+1)*w (t+1)+(if t=j then 2*w (t+1) else 0)
      =2*(2*min (j+1) (t+1)*w (t+1)):=by
    rcases lt_trichotomy t j with hi|he|hl
    · simp only [if_neg (by omega:t≠j),min_eq_right (by omega:t+1≤j+2),min_eq_right (by omega:t+1≤j),
        min_eq_right (by omega:t+1≤j+1)];ring
    · subst t;simp only [ite_true,min_eq_right (by omega:j+1≤j+2),min_eq_left (by omega:j≤j+1),min_self];ring
    · simp only [if_neg (by omega:t≠j),min_eq_left (by omega:j+2≤t+1),min_eq_left (by omega:j≤t+1),
        min_eq_left (by omega:j+1≤t+1)];ring
  have eq:=Finset.sum_congr (s₁:=Finset.range J) rfl (fun t _=>local_eq t)
  simpa [green,Finset.sum_add_distrib,←Finset.mul_sum,Finset.mem_range.mpr mem] using eq
end CollatzConjecture.WalletGreenKernel
namespace CollatzConjecture.WalletFirstGradePotential
open WalletResidenceFees (v fee sum_fee)
open WalletPairResidence (delay)
open WalletGreenKernel (green)
open PairedWalk (State lo hi)
noncomputable section
def rate (j:ℕ):ℕ:=1+fee (j-1)+fee (j+1)
def weight (J:ℕ) (s:State):ℕ:=green rate J s.1+delay (v s.1) s.2
theorem fee0:fee 0=1:=by simp [WalletResidenceFees.fee,WalletResidenceFees.v]
theorem fee_bound {j:ℕ} (jp:0<j) : fee j≤4*j :=by
  have one:=Finset.single_le_sum (f:=fun t=>fee (t+1)) (fun i _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega:j-1<j))
  rw [show j-1+1=j by omega] at one
  exact one.trans (sum_fee j)
theorem rate_sum (J:ℕ) : (∑ t∈Finset.range J,rate (t+1))≤9*J+5 :=by
  have upper: (∑ t∈Finset.range J,fee (t+1+1))≤4*(J+1):=by
    have b:=sum_fee (J+1)
    rw [Finset.sum_range_succ'] at b;omega
  have lower: (∑ t∈Finset.range J,fee t)≤1+4*J:=by
    have w:=Finset.sum_range_succ' (fun t=>fee t) J
    rw [Finset.sum_range_succ,fee0] at w
    have bound:=sum_fee J
    omega
  simp only [rate,Nat.add_one_sub_one,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  omega
theorem weight_cap (J k:ℕ) (c:ℤ) (jp:0<k) : weight J (k,c)≤(18*J+14)*k :=by
  have a:=WalletGreenKernel.cap rate J k
  have b:=Nat.mul_le_mul_left (2*k) (rate_sum J)
  have f:=fee_bound jp
  have u:=WalletPairResidence.cap (v k) c
  unfold fee at f
  unfold weight;dsimp
  nlinarith
theorem loss (J:ℕ) (s:State) (jp:0<s.1) (mem:s.1<J) :
    weight J (lo s)+weight J (hi s)+2≤2*weight J s :=by
  obtain ⟨j,c⟩:=s
  cases j with
  | zero=>simp at jp
  | succ j=>
    obtain ⟨r,a,vr,shape,od⟩:=WalletResidenceFees.valued (j:=j+1) (by omega)
    by_cases ev:c%2=0
    · have h:=WalletPairResidence.holding a c shape od ev
      simp only [weight,lo,hi,ev,ite_true,vr] at *
      omega
    · have eq:=WalletGreenKernel.second rate J j (by dsimp at mem;omega)
      have t:=WalletPairResidence.odd (v:=v (j+1)) (c:=c) (by omega) (by omega)
      have l:=WalletPairResidence.cap (v (j+2)) ((3*c+1)/2)
      have u:=WalletPairResidence.cap (v j) ((c-3^j)/2)
      simp only [weight,lo,hi,ev,ite_false,Nat.succ_ne_zero,Nat.add_one_sub_one,t,add_zero,Nat.succ_eq_add_one]
      simp only [rate,Nat.add_one_sub_one,WalletResidenceFees.fee] at eq
      simp only [show j+1+1=j+2 by omega] at *
      omega
end
end CollatzConjecture.WalletFirstGradePotential
namespace CollatzConjecture.WalletFirstGradeTail
open PairedWalk (State lo hi)
open WalletFirstGradePotential (weight)
noncomputable section
def positive : ℕ→State→ℝ
  | 0,s=>if s.1=0 then 0 else 1
  | n+1,s=>if s.1=0 then 0 else (positive n (lo s)+positive n (hi s))/2
theorem bounds (n:ℕ) (s:State) : 0≤positive n s ∧ positive n s≤1 :=by
  induction n generalizing s with
  | zero=>simp [positive];split <;> norm_num
  | succ n ih=>
    rw [positive]
    split
    · norm_num
    · have:=ih (lo s);have:=ih (hi s);constructor <;> linarith
theorem grades {s:State} (nz:s.1≠0) : (lo s).1+(hi s).1=2*s.1 :=by
  obtain ⟨k,c⟩:=s;cases k with
  | zero=>simp at nz
  | succ k=>by_cases even:c%2=0 <;> simp [lo,hi,even] <;> omega
theorem stop (J n:ℕ) (s:State) :
    (J:ℝ)*n*positive n s≤n*(s.1:ℝ)+J*(weight J s:ℝ) :=by
  induction n generalizing s with
  | zero=>simp;positivity
  | succ n ih=>
    by_cases z:s.1=0
    · rw [positive,if_pos z,z];simp;positivity
    by_cases above:J ≤ s.1
    · have b:positive (n+1) s≤1 :=(bounds _ _).2
      have x:=(mul_le_mul_of_nonneg_left b (show (0:ℝ)≤J*(n+1:ℕ) by positivity))
      have y:=Nat.mul_le_mul_left (n+1) above
      have yy:((n+1:ℕ):ℝ)*J≤((n+1:ℕ):ℝ)*s.1:=by exact_mod_cast y
      nlinarith [show (0:ℝ)≤J*(weight J s:ℝ) by positivity]
    · have ll:=ih (lo s);have rr:=ih (hi s)
      have dd:=WalletFirstGradePotential.loss J s (Nat.pos_of_ne_zero z) (by omega)
      have dd':(weight J (lo s):ℝ)+weight J (hi s)+2≤2*(weight J s:ℝ):=by exact_mod_cast dd
      have dp:=mul_le_mul_of_nonneg_left dd' (show (0:ℝ)≤J by positivity)
      have gr:((lo s).1:ℝ)+(hi s).1=2*(s.1:ℝ):=by exact_mod_cast grades z
      have gg:=congrArg (fun x:ℝ=>(n:ℝ)*x) gr
      have bc:=bounds (n+1) s
      rw [positive,if_neg z] at bc ⊢
      have bp:=mul_le_mul_of_nonneg_left bc.2 (show (0:ℝ)≤J by positivity)
      push_cast
      linarith [show (0:ℝ) ≤ s.1 by positivity]
theorem uniform (J n k:ℕ) (c:ℤ) (kp:0<k) :
    (J:ℝ)*n*positive n (k,c)≤k*(n+J*(18*J+14):ℕ) :=by
  have h:=stop J n (k,c)
  have a:=WalletFirstGradePotential.weight_cap J k c kp
  have aa:(weight J (k,c):ℝ)≤(18*J+14:ℕ)*(k:ℝ):=by exact_mod_cast a
  have b:=mul_le_mul_of_nonneg_left aa (show (0:ℝ)≤J by positivity)
  dsimp only at h
  push_cast at *
  nlinarith
end
end CollatzConjecture.WalletFirstGradeTail
namespace CollatzConjecture.WalletCubicRadius
open PairedWalk (State g rad avg lo hi)
noncomputable section
def den (k:ℕ):ℝ:=((k:ℝ)+1000)^3
def dr (s:State):ℝ:=rad s/den s.1
theorem den_pos (k:ℕ) : 0<den k:=by unfold den;positivity
theorem den_mono {k j:ℕ} (h:k≤j): den k≤den j:=by unfold den;gcongr
theorem radius (s:State) : avg 1 dr s ≤ ((99/100)*rad s+2)/den s.1 :=by
  let a:ℝ:=(1001/1000)^3
  have ratio (t:State) (h:s.1≤t.1+1) : den s.1 ≤ a*den t.1:=by
    unfold den a;rw [←mul_pow]
    have le:(s.1:ℝ) ≤ (t.1:ℝ)+1:=by exact_mod_cast h
    apply pow_le_pow_left₀ (by positivity) _ 3
    linarith [show (0:ℝ) ≤ t.1 by positivity]
  let b:=a/den s.1
  have h: avg 1 dr s≤avg 1 (fun t=>b*rad t+0*rad t) s:=by
    apply PairedWalk.local_mono
    intro t ht
    simp only [dr,b,zero_mul,add_zero]
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (den_pos _) (den_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left (ratio t ht) (PairedWalk.rad_nn t)]
  rw [PairedWalk.affine,zero_mul,add_zero] at h
  apply h.trans
  simp only [b,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (den_pos _).le
  have r:=PairedWalk.radius_one s
  change avg 1 rad s ≤ 29/30*rad s+1 at r
  dsimp [a];linarith [PairedWalk.rad_nn s]
end
end CollatzConjecture.WalletCubicRadius
namespace CollatzConjecture.WalletCubicDrift
open PairedWalk (State avg lo hi H D rad)
open WalletCubicRadius (den dr den_pos)
open WalletResidenceFees (v fee)
open WalletPairResidence (delay)
noncomputable section
def charge (s:State):ℝ:=(delay (v s.1) s.2:ℝ)/den s.1
def base (s:State):ℝ:=100*D s+3*charge s+dr s
theorem delay_cap (j:ℕ) (c:ℤ) : delay (v j) c≤4*(j+1) :=by
  have f:=WalletPairResidence.cap (v j) c
  by_cases z:j=0
  · subst j;have h:=WalletFirstGradePotential.fee0;unfold fee at h;omega
  · have h:=WalletFirstGradePotential.fee_bound (Nat.pos_of_ne_zero z);unfold fee at h;omega
theorem neighbor {k j:ℕ} (pos:0<k) (near:k≤j+1) (c:ℤ) : charge (j,c)≤4/((k:ℝ)*(k+1)) :=by
  have p:(0:ℝ)<k:=by exact_mod_cast pos
  rw [charge,div_le_div_iff₀ (den_pos _) (by positivity)]
  have h: (delay (v j) c:ℝ)≤4*((j:ℝ)+1):=by exact_mod_cast delay_cap j c
  have n:(k:ℝ)≤j+1:=by exact_mod_cast near
  unfold den;dsimp
  calc
    _≤(4*((j:ℝ)+1000))*(((j:ℝ)+1000)*((j:ℝ)+1000)):=by
      have h1:(delay (v j) c:ℝ)≤4*((j:ℝ)+1000):=by linarith
      have h2:(k:ℝ)≤(j:ℝ)+1000:=by linarith
      have h3:(k:ℝ)+1≤(j:ℝ)+1000:=by linarith
      exact mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity)) (by positivity) (by positivity)
    _=_:=by ring
theorem den_lower {k:ℕ} (pos:0<k) : 1/den k≤1/((k:ℝ)*(k+1)) :=by
  have p:(0:ℝ)<k:=by exact_mod_cast pos
  apply one_div_le_one_div_of_le (by positivity)
  unfold den
  nlinarith [sq_nonneg (k:ℝ),show 0≤(k:ℝ)^3 by positivity]
theorem charge_nn (s:State) : 0≤charge s:=div_nonneg (by positivity) (den_pos _).le
theorem base_nn (s:State) : 0≤base s:=by
  unfold base D dr
  have:=PairedWalk.H_nn s.1;have:=charge_nn s
  have:=div_nonneg (PairedWalk.rad_nn s) (den_pos s.1).le
  linarith
theorem avg_base (s:State) : avg 1 base s=100*avg 1 D s+3*avg 1 charge s+avg 1 dr s:=by
  simp [avg,base];ring
theorem no_gain {s:State} (pos:0<s.1) : avg 1 base s≤base s :=by
  obtain ⟨k,c⟩:=s
  change 0<k at pos
  have pp:(0:ℝ)<k:=by exact_mod_cast pos
  have r:=WalletCubicRadius.radius (k,c)
  have nc:=PairedWalk.rad_nn (k,c)
  have rr:avg 1 dr (k,c)≤dr (k,c)+2/den k:=by
    unfold dr;rw [←add_div];exact r.trans (div_le_div_of_nonneg_right (by linarith) (den_pos k).le)
  rw [avg_base];unfold base
  by_cases even:c%2=0
  · have eq:avg 1 D (k,c)=D (k,c):=by simp [avg,D,lo,hi,even]
    obtain ⟨v',a,vd,shape,odd⟩:=WalletResidenceFees.valued pos
    have holds:=WalletPairResidence.holding a c shape odd even
    have h:avg 1 charge (k,c)=charge (k,c)-1/den k:=by
      have h':((delay (v'+1) (lo (k,c)).2:ℝ)+(delay (v'+1) (hi (k,c)).2)+2)=2*(delay (v'+1) c:ℝ):=by exact_mod_cast holds
      simp only [lo,hi,even,ite_true] at h'
      simp only [avg,charge,lo,hi,even,ite_true,vd]
      field_simp [ne_of_gt (den_pos k)];linarith
    rw [eq,h]
    have inv:=inv_pos.mpr (den_pos k)
    simp only [div_eq_mul_inv,one_mul] at rr ⊢
    linarith
  · have gr:=PairedWalk.grades (k,c)
    have l:=neighbor pos gr.1 (lo (k,c)).2
    have h:=neighbor pos gr.2.1 (hi (k,c)).2
    have av:avg 1 charge (k,c)≤4/((k:ℝ)*(k+1)):=by
      change charge (lo (k,c))≤_ at l
      change charge (hi (k,c))≤_ at h
      change (charge (lo (k,c))+charge (hi (k,c)))/2≤_
      linarith
    have hd:=PairedWalk.height_odd pos even
    have cc:=charge_nn (k,c)
    have dd:=den_lower pos
    have he:PairedWalk.loss k=(1/((k:ℝ)*(k+1)))/2:=by unfold PairedWalk.loss;field_simp
    rw [hd,he];simp only [D]
    have pn:=inv_pos.mpr (show (0:ℝ)<k*(k+1) by positivity)
    simp only [div_eq_mul_inv,one_mul] at av rr dd ⊢
    linarith
end
end CollatzConjecture.WalletCubicDrift
namespace CollatzConjecture.WalletFiniteTrial
open PairedWalk (State avg lo hi live rad)
open WalletMergerEnvelopes (Reach)
noncomputable section
def trial (L:ℕ) (s:State):ℝ:=∑ i∈Finset.range L,avg i live s
theorem trial_bounds (L:ℕ) (s:State) : 0≤trial L s ∧ trial L s≤L :=by
  constructor
  · exact Finset.sum_nonneg (fun i _=>(PairedWalk.avg_range i s).1)
  · have h:=Finset.sum_le_sum (s:=Finset.range L) (fun i _=>(PairedWalk.avg_range i s).2)
    simpa [trial] using h
theorem trial_loss (L:ℕ) (s:State) :
    trial L s-avg 1 (trial L) s=live s-avg L live s :=by
  have e:=Finset.sum_range_succ' (fun t=>avg t live s) L
  rw [Finset.sum_range_succ] at e
  have f:avg 1 (trial L) s=∑ t∈Finset.range L,avg (t+1) live s:=by
    simp only [trial,avg,←Finset.sum_div,Finset.sum_add_distrib]
    try ring
  rw [f];unfold trial
  change _+_= _+live s at e
  linarith
theorem mass {d:ℕ} {s:State} (hit:Reach d s) : 1≤(2:ℝ)^d*(1-avg d live s) :=by
  induction d generalizing s with
  | zero=>change s=(0,0) at hit;subst s;norm_num [avg,live]
  | succ d ih=>
    have a:=(PairedWalk.avg_range d (lo s)).2
    have b:=(PairedWalk.avg_range d (hi s)).2
    have al:=mul_le_mul_of_nonneg_left a (show (0:ℝ)≤2^d by positivity)
    have bl:=mul_le_mul_of_nonneg_left b (show (0:ℝ)≤2^d by positivity)
    rcases hit with l|r
    · have w:=ih l;simp only [avg,pow_succ];linarith
    · have w:=ih r;simp only [avg,pow_succ];linarith
theorem small (c:ℤ) (smallrad:rad (0,c)≤10^15) :
    1≤(2:ℝ)^400*(1-avg 400 live (0,c)) :=by
  have sq:=PairedWalk.rad_sq (0,c)
  simp only [PairedWalk.mass,pow_zero,div_one] at sq
  have low:=PairedWalk.rad_nn (0,c)
  have sb:(c.natAbs:ℝ)≤(10:ℝ)^30:=by
    have h:=mul_nonneg low (sub_nonneg.mpr smallrad)
    nlinarith [mul_self_le_mul_self low smallrad]
  have nb:c.natAbs≤10^30:=by exact_mod_cast sb
  have bound:c.natAbs<2^100:=lt_of_le_of_lt nb (by decide)
  obtain ⟨d,dl,p⟩:=WalletPairZeroTime.zero_time 100 c bound
  have s:=mass (WalletPairForcing.toReach p)
  have down:avg 400 live (0,c)≤avg d live (0,c):=PairedWalk.fewer _ (by omega)
  have cc:(2:ℝ)^d≤(2:ℝ)^400:=pow_le_pow_right₀ (by norm_num) (by omega)
  apply s.trans
  exact mul_le_mul cc (by linarith) (by linarith [(PairedWalk.avg_range d (0,c)).2]) (by positivity)
end
end CollatzConjecture.WalletFiniteTrial
namespace CollatzConjecture.WalletOneStepPotential
open PairedWalk (State avg lo hi live rad)
open WalletCubicDrift (base charge)
open WalletCubicRadius (den dr)
open WalletFiniteTrial (trial)
noncomputable section
def bonus:ℝ:=128*2^400
def W (s:State):ℝ:=base s+bonus*trial 400 s
theorem nn (s:State):0≤W s:=by unfold W bonus;positivity [WalletCubicDrift.base_nn s,(WalletFiniteTrial.trial_bounds 400 s).1]
theorem avg_W (s:State) : avg 1 W s=avg 1 base s+bonus*avg 1 (trial 400) s:=by simp [avg,W];ring
theorem base_at_zero (c:ℤ) :
    avg 1 base (0,c)≤base (0,c)+125-rad (0,c)/(100*(10:ℝ)^9) :=by
  let s:State:=(0,c)
  have ac (t:State) (h:t.1≤1): charge t≤8:=by
    have x:=WalletCubicDrift.delay_cap t.1 t.2
    have b:(WalletPairResidence.delay (WalletResidenceFees.v t.1) t.2:ℝ)≤8:=by exact_mod_cast (show WalletPairResidence.delay (WalletResidenceFees.v t.1) t.2≤8 by omega)
    unfold charge
    apply (div_le_iff₀ (WalletCubicRadius.den_pos _)).2
    have i:1≤den t.1:=by unfold den;nlinarith [show 0≤(t.1:ℝ)^3 by positivity,sq_nonneg (t.1:ℝ)]
    linarith
  have gr:=PairedWalk.grades s
  have ls:(lo s).1≤1:=gr.2.2.1
  have hs:(hi s).1≤1:=gr.2.2.2
  have uc:avg 1 charge s≤8:=by change (charge _+charge _)/2≤8;linarith [ac _ ls,ac _ hs]
  have dd:= (PairedWalk.short_bounds s).1
  have rr:=WalletCubicRadius.radius s
  have c0:=WalletCubicDrift.charge_nn s
  change avg 1 base s≤base s+125-rad s/(100*(10:ℝ)^9)
  rw [WalletCubicDrift.avg_base];unfold base
  have d0:den s.1=(1000:ℝ)^3:=by norm_num [den,s]
  rw [d0] at rr
  simp only [dr,d0]
  linarith
theorem no_gain {s:State} (pos:0<s.1) : avg 1 W s≤W s :=by
  have b:=WalletCubicDrift.no_gain pos
  have t:=WalletFiniteTrial.trial_loss 400 s
  have nz:s≠(0,0):=fun eq=>by rw [eq] at pos;exact Nat.lt_irrefl _ pos
  rw [PairedWalk.live,if_neg nz] at t
  have a:avg 1 (trial 400) s≤trial 400 s:=by linarith [(PairedWalk.avg_range 400 s).2]
  rw [avg_W];unfold W
  exact add_le_add b (mul_le_mul_of_nonneg_left a (by norm_num [bonus]))
theorem at_zero {c:ℤ} (non:c≠0) : avg 1 W (0,c)+1≤W (0,c) :=by
  let s:State:=(0,c)
  have nz:s≠(0,0):=by intro eq;apply non;exact (Prod.mk.inj eq).2
  have loss:=WalletFiniteTrial.trial_loss 400 s
  rw [PairedWalk.live,if_neg nz] at loss
  have bd:=base_at_zero c
  change avg 1 base s≤base s+125-rad s/(100*10^9) at bd
  have p:0≤bonus:=by norm_num [bonus]
  have n:=PairedWalk.rad_nn s
  change avg 1 W s+1≤W s
  rw [avg_W];unfold W
  by_cases radius:rad s≤10^15
  · have win:=WalletFiniteTrial.small c radius
    change (1:ℝ)≤2^400*(1-avg 400 live s) at win
    have fix:128≤bonus*(trial 400 s-avg 1 (trial 400) s):=by rw [loss];unfold bonus;linarith
    linarith
  · have rank:= (PairedWalk.avg_range 400 s).2
    have fix:=mul_nonneg p (show 0≤trial 400 s-avg 1 (trial 400) s by linarith)
    linarith
end
end CollatzConjecture.WalletOneStepPotential
namespace CollatzConjecture.WalletSquareBudget
open PairedWalk (State lo hi avg live)
open WalletFirstGradePotential (weight rate)
open WalletOneStepPotential (W)
noncomputable section
def budget (J:ℕ) (s:State):ℝ:=weight J s+20*(J+1:ℕ)*W s
theorem nn (J:ℕ) (s:State) : 0≤budget J s:=by unfold budget;positivity [WalletOneStepPotential.nn s]
theorem mean (J:ℕ) (s:State) :
    avg 1 (budget J) s=((weight J (lo s):ℝ)+weight J (hi s))/2+20*(J+1:ℕ)*avg 1 W s:=by
  simp only [avg,budget];ring
theorem weight0 (J:ℕ) (c:ℤ) : weight J (0,c)=1:=by
  simp [weight,WalletGreenKernel.green,WalletResidenceFees.v,WalletPairResidence.delay]
theorem weight_le (J:ℕ) (s:State) : weight J s≤(18*J+14)*s.1+1:=by
  obtain ⟨k,c⟩:=s
  by_cases z:k=0
  · subst k;simp [weight0]
  · have:=WalletFirstGradePotential.weight_cap J k c (Nat.pos_of_ne_zero z);dsimp;omega
theorem inside {J:ℕ} {s:State} (lower:s.1<J) (live_s:s≠(0,0)) : avg 1 (budget J) s+1≤budget J s :=by
  rw [mean];unfold budget
  by_cases z:s.1=0
  · obtain ⟨k,c⟩:=s;change k=0 at z;subst k
    have cn:c≠0:=by intro h;apply live_s;rw [h]
    have r:=WalletOneStepPotential.at_zero cn
    have rr:=mul_le_mul_of_nonneg_left r (show (0:ℝ)≤20*(J+1:ℕ) by positivity)
    have gr:=PairedWalk.grades (0,c)
    have gl:(lo (0,c)).1≤1:=gr.2.2.1
    have gh:(hi (0,c)).1≤1:=gr.2.2.2
    have calc_w (t:State) (b:t.1≤1): (weight J t:ℝ)≤18*J+15:=by
      have x:=weight_le J t
      have y:=Nat.mul_le_mul_left (18*J+14) b
      exact_mod_cast (show weight J t≤18*J+15 by omega)
    rw [weight0];push_cast at *
    linarith [calc_w _ gl,calc_w _ gh]
  · have pos:=Nat.pos_of_ne_zero z
    have r:=WalletOneStepPotential.no_gain pos
    have w:=WalletFirstGradePotential.loss J s pos lower
    have ww:(weight J (lo s):ℝ)+weight J (hi s)+2≤2*(weight J s:ℝ):=by exact_mod_cast w
    have rr:=mul_le_mul_of_nonneg_left r (show (0:ℝ)≤20*(J+1:ℕ) by positivity)
    linarith
theorem high (J:ℕ) (s:State) (big:J ≤ s.1) : (J:ℝ)^2≤budget J s :=by
  have floor:(∑ t∈Finset.range J,2*(t+1))≤WalletGreenKernel.green rate J s.1:=by
    apply Finset.sum_le_sum
    intro t tm
    have small:t+1 ≤ s.1:=by have:=Finset.mem_range.mp tm;omega
    rw [min_eq_right small]
    exact Nat.le_mul_of_pos_right _ (by unfold rate;omega)
  have sum (n:ℕ): (∑ t∈Finset.range n,2*(t+1))=n*(n+1):=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [Finset.sum_range_succ,ih];ring
  rw [sum J] at floor
  have b:J^2≤weight J s:=by unfold weight;nlinarith
  have a:(J:ℝ)^2≤(weight J s:ℝ):=by exact_mod_cast b
  exact a.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (WalletOneStepPotential.nn s)))
theorem sample {J n:ℕ} (ncap:n≤J^2) (s:State) : (n:ℝ)*avg n live s≤budget J s :=by
  induction n generalizing s with
  | zero=>simpa using nn J s
  | succ n ih=>
    by_cases z:s=(0,0)
    · subst s;rw [PairedWalk.die_zero,mul_zero];exact nn J _
    by_cases lower:s.1<J
    · have le:=inside lower z
      have hl:=ih (by omega) (lo s);have hr:=ih (by omega) (hi s)
      have av:=(PairedWalk.avg_range (n+1) s).2
      simp only [avg] at le av ⊢
      push_cast
      linarith
    · have bound:=high J s (by omega)
      have nc:((n+1:ℕ):ℝ)≤(J:ℝ)^2:=by exact_mod_cast ncap
      have h:=mul_le_mul_of_nonneg_left (PairedWalk.avg_range (n+1) s).2 (show 0≤((n+1:ℕ):ℝ) by positivity)
      linarith
end
end CollatzConjecture.WalletSquareBudget
namespace CollatzConjecture.WalletUniformTail
open PairedWalk (State lo hi avg live fraction Holds)
noncomputable section
theorem clipped (J d:ℕ) (s:State) :
    ((min J s.1:ℕ):ℝ)*((J:ℝ)^2-d)≤(J:ℝ)^3*avg d live s :=by
  induction d generalizing s with
  | zero=>
    by_cases z:s=(0,0)
    · subst s;simp [avg,live]
    · have le:((min J s.1:ℕ):ℝ)≤J:=by exact_mod_cast min_le_left J s.1
      have b:=mul_le_mul_of_nonneg_right le (sq_nonneg (J:ℝ))
      simp only [avg,live,z,ite_false,mul_one,Nat.cast_zero,sub_zero]
      nlinarith
  | succ d ih=>
    by_cases above:J ≤ s.1
    · have h:=WalletPairMedian.stopped (s.1:ℝ) (d+1) s
      simp only [WalletPairMedian.dev,sub_self,zero_pow,OfNat.ofNat_ne_zero,zero_add] at h
      have ord:(J:ℝ) ≤ s.1:=by exact_mod_cast above
      have ord2:(J:ℝ)^2≤(s.1:ℝ)^2:=by gcongr
      have pr:0≤1-avg (d+1) live s:=sub_nonneg.mpr (PairedWalk.avg_range _ _).2
      have lift:=(mul_le_mul_of_nonneg_right ord2 pr).trans h
      rw [min_eq_left above]
      have f:=mul_le_mul_of_nonneg_left lift (show (0:ℝ)≤J by positivity)
      linarith
    · by_cases z:s.1=0
      · rw [z];simp only [Nat.min_zero,Nat.cast_zero,zero_mul]
        exact mul_nonneg (by positivity) (PairedWalk.avg_range _ _).1
      · have gr:=PairedWalk.grades s
        have l: (lo s).1≤J:=by omega
        have r: (hi s).1≤J:=by omega
        have sum:(lo s).1+(hi s).1=2*s.1:=by
          obtain ⟨k,c⟩:=s;cases k with
          | zero=>simp at z
          | succ k=>by_cases even:c%2=0 <;> simp [lo,hi,even] <;> omega
        have sum':((lo s).1:ℝ)+(hi s).1=2*(s.1:ℝ):=by exact_mod_cast sum
        have L:=ih (lo s);have R:=ih (hi s)
        rw [min_eq_right l] at L;rw [min_eq_right r] at R
        rw [min_eq_right (by omega:s.1 ≤ J),avg]
        have w:=add_le_add L R
        rw [←add_mul,sum'] at w
        push_cast
        linarith [show 0≤(s.1:ℝ) by positivity]
theorem fraction_floor {s:State} {p q:WalletPairedWords.Arm} (rel:Holds s p q) (J d:ℕ) :
    ((min J s.1:ℕ):ℝ)*((J:ℝ)^2-d)≤(J:ℝ)^3*(1-fraction p q d) :=by
  rw [PairedWalk.fraction,PairedWalk.exact_count rel,mul_div_cancel_left₀ _ (show (2:ℝ)^d≠0 by positivity)]
  simpa using clipped J d s
theorem original (g J d:ℕ) :
    ((min J (205+g):ℕ):ℝ)*((J:ℝ)^2-d) ≤ (J:ℝ)^3*(1-fraction WalletGainMedian.low (WalletGainMedian.high g) d) :=
  fraction_floor (WalletGainMedian.relation g) J d
theorem scale {s:State} {p q:WalletPairedWords.Arm} (rel:Holds s p q) (J d:ℕ)
    (jp:0<J) (time:4*d≤J^2) : 3*((min J s.1:ℕ):ℝ)≤4*J*(1-fraction p q d) :=by
  have b:=fraction_floor rel J d
  have t:(4:ℝ)*d≤(J:ℝ)^2:=by exact_mod_cast time
  have p0:(0:ℝ)<J:=by exact_mod_cast jp
  have f:=mul_le_mul_of_nonneg_left t (show 0≤((min J s.1:ℕ):ℝ) by positivity)
  apply (le_of_mul_le_mul_left _ (sq_pos_of_pos p0))
  nlinarith
end
end CollatzConjecture.WalletUniformTail
namespace CollatzConjecture.WalletSharpTail
open PairedWalk (State live avg)
open WalletCubicRadius (dr den)
open WalletCubicDrift (base charge)
open WalletOneStepPotential (W bonus)
open WalletSquareBudget (budget)
noncomputable section
set_option exponentiation.threshold 1024
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
def size (s:State):ℝ:=1+(s.1:ℝ)+dr s
theorem rad_nonneg (s:State) : 0≤dr s:=div_nonneg (PairedWalk.rad_nn s) (WalletCubicRadius.den_pos _).le
theorem W_cap (s:State) : W s≤2^417*size s :=by
  have h (k:ℕ):PairedWalk.H k≤k:=by
    induction k with
    | zero=>norm_num [PairedWalk.H]
    | succ k ih=>
      rw [PairedWalk.H];push_cast
      have d:1/((k:ℝ)+1)≤1:=by apply (div_le_iff₀ (by positivity)).2;linarith [show 0≤(k:ℝ) by positivity]
      linarith
  have cd:charge s≤4*((s.1:ℝ)+1):=by
    unfold charge;apply (div_le_iff₀ (WalletCubicRadius.den_pos _)).2
    have a:((WalletPairResidence.delay (WalletResidenceFees.v s.1) s.2):ℝ)≤4*((s.1:ℝ)+1):=by exact_mod_cast WalletCubicDrift.delay_cap s.1 s.2
    have b:1≤den s.1:=by unfold den;nlinarith [show 0≤(s.1:ℝ)^3 by positivity,sq_nonneg (s.1:ℝ)]
    exact a.trans (le_mul_of_one_le_right (by positivity) b)
  have f:=WalletFiniteTrial.trial_bounds 400 s
  have fr:=mul_le_mul_of_nonneg_left f.2 (show 0≤bonus by norm_num [bonus])
  unfold W bonus base size PairedWalk.D at *
  norm_num at fr ⊢
  linarith [h s.1,rad_nonneg s,show (0:ℝ) ≤ s.1 by positivity]
private theorem assembly (J X k a w y:ℝ) (jp:1≤J) (xp:1≤X) (kp:k≤X) (ap:2≤a)
    (wf:w≤(18*J+14)*k+1) (yf:y≤a*X) : w+20*(J+1)*y≤64*a*J*X:=by
  have X0:0≤X:=by linarith
  have jx:X≤J*X:=le_mul_of_one_le_left X0 jp
  have jx0:0≤J*X:=by linarith
  have w0:=mul_le_mul_of_nonneg_left kp (show 0≤18*J+14 by linarith)
  have y0:=mul_le_mul_of_nonneg_left yf (show 0≤20*(J+1) by linarith)
  have ax:=mul_le_mul_of_nonneg_left jx (show 0≤a by linarith)
  have aj:=mul_le_mul_of_nonneg_right ap jx0
  linarith
theorem budget_cap {J:ℕ} (pos:0<J) (s:State) : budget J s≤(2:ℝ)^423*J*size s:=by
  have wt:(WalletFirstGradePotential.weight J s:ℝ)≤(18*J+14)*(s.1:ℝ)+1:=by exact_mod_cast WalletSquareBudget.weight_le J s
  have sz:1 ≤ size s:=by unfold size;linarith [rad_nonneg s,show (0:ℝ) ≤ s.1 by positivity]
  have szk:(s.1:ℝ) ≤ size s:=by unfold size;linarith [rad_nonneg s]
  have u:=assembly J (size s) s.1 (2^417) (WalletFirstGradePotential.weight J s) (W s)
    (by exact_mod_cast pos) sz szk (by norm_num) wt (W_cap s)
  unfold budget;push_cast
  rw [show (2:ℝ)^423=64*2^417 by norm_num]
  exact u
theorem square (J:ℕ) (pos:0<J) (s:State) : (J:ℝ)*avg (J^2) live s≤2^423*size s:=by
  have le:=(WalletSquareBudget.sample (J:=J) (n:=J^2) le_rfl s).trans (budget_cap pos s)
  have jpos:(0:ℝ)<J:=by exact_mod_cast pos
  apply le_of_mul_le_mul_left _ jpos
  push_cast at le
  convert le using 1 <;> ring
theorem sqrt_bound (d:ℕ) (pos:0<d) (s:State) : (d.sqrt:ℝ)*avg d live s≤2^423*size s:=by
  have jp:0<d.sqrt:=by rw [Nat.sqrt_pos];omega
  have small:d.sqrt^2≤d:=Nat.sqrt_le' _
  have low:=PairedWalk.fewer s small
  exact (mul_le_mul_of_nonneg_left low (by positivity)).trans (square _ jp s)
theorem physical {s:State} {p q:WalletPairedWords.Arm} (rel:PairedWalk.Holds s p q)
    (d:ℕ) (pos:0<d) : (d.sqrt:ℝ)*(1-PairedWalk.fraction p q d)≤2^423*size s:=by
  rw [PairedWalk.fraction,PairedWalk.exact_count rel,mul_div_cancel_left₀ _ (show (2:ℝ)^d≠0 by positivity)]
  simpa using sqrt_bound d pos s
end
end CollatzConjecture.WalletSharpTail
namespace CollatzConjecture.WalletTailClassification
open PairedWalk (State lo hi avg live)
open WalletPairForcing (Walk)
noncomputable section
theorem shift {n:ℕ} {s t:State} (w:Walk n s t) (d:ℕ) :
    avg d live t ≤ (2:ℝ)^n*avg (d+n) live s :=by
  induction w with
  | zero=>simp
  | @low n x y p ih=>
    rw [show d+(n+1)=(d+n)+1 by omega,avg,pow_succ]
    have pos:=mul_nonneg (show (0:ℝ)≤2^n by positivity) (PairedWalk.avg_range (d+n) (hi x)).1
    linarith
  | @high n x y p ih=>
    rw [show d+(n+1)=(d+n)+1 by omega,avg,pow_succ]
    have pos:=mul_nonneg (show (0:ℝ)≤2^n by positivity) (PairedWalk.avg_range (d+n) (lo x)).1
    linarith
theorem reaches_positive {s:State} (non:s≠(0,0)) : ∃ h t, Walk h s t ∧ 0<t.1 :=by
  obtain ⟨k,c⟩:=s
  by_cases z:k=0
  · subst k
    have nz:c≠0:=by intro eq;apply non;rw [eq]
    obtain ⟨h,w,form,odd⟩:=WalletPairZeroCycle.odd_part nz
    have p:Walk h (0,c) (0,w):=form ▸ WalletPairZeroCycle.halves h 0 w
    have q:Walk 1 (0,w) (lo (0,w)):=Walk.low (Walk.zero _)
    exact ⟨1+h,_,WalletPairForcing.join p q,by simp [lo,show w%2≠0 by omega]⟩
  · exact ⟨0,_,Walk.zero _,by dsimp;omega⟩
theorem square_floor {s:State} (alive:0<s.1) (J:ℕ) (positive:0<J) :
    (3:ℝ)/8≤J*avg (J^2) live s :=by
  have h:=WalletUniformTail.clipped (2*J) (J^2) s
  have cut:1 ≤ min (2*J) s.1:=by omega
  have cast:(1:ℝ)≤((min (2*J) s.1:ℕ):ℝ):=by exact_mod_cast cut
  have p:(0:ℝ)<J:=by exact_mod_cast positive
  have power:0≤(2*(J:ℝ))^2-(J:ℝ)^2:=by nlinarith [sq_nonneg (J:ℝ)]
  have lo:=mul_le_mul_of_nonneg_right cast power
  push_cast at h lo
  have cmp:(3:ℝ)/8*(J:ℝ)^2≤(J*avg (J^2) live s)*(J:ℝ)^2:=by nlinarith only [h,lo]
  exact le_of_mul_le_mul_right cmp (sq_pos_of_pos p)
theorem lower {s:State} (non:s≠(0,0)) : ∃ a:ℝ,0<a ∧ ∀ d:ℕ,
    a≤(d.sqrt+1:ℕ)*avg d live s :=by
  obtain ⟨h,t,path,positive⟩:=reaches_positive non
  refine ⟨(3/8)/(2:ℝ)^h,by positivity,fun d=>?_⟩
  let J:=d.sqrt+1
  have p:=square_floor positive J (by dsimp [J];omega)
  have l:=shift path (J^2)
  have small:d≤J^2:=by
    have cap:=Nat.lt_succ_sqrt' d
    exact cap.le
  have le:=PairedWalk.fewer s (show d≤J^2+h by omega)
  have r:=l.trans (mul_le_mul_of_nonneg_left le (by positivity))
  have q:=p.trans (mul_le_mul_of_nonneg_left r (by positivity))
  apply (div_le_iff₀ (show (0:ℝ)<2^h by positivity)).mpr
  simpa [J,mul_comm,mul_left_comm,mul_assoc] using q
theorem infinite_mean {s:State} (non:s≠(0,0)) (B:ℝ) :
    ∃ n:ℕ, B≤∑ d∈Finset.range n,avg d live s :=by
  obtain ⟨a,ap,b⟩:=lower non
  obtain ⟨m,hm⟩:=exists_nat_ge (2*max 1 B/a)
  let J:=m+1
  have jpos:(1:ℝ)≤J:=by dsimp [J];push_cast;linarith [show 0≤(m:ℝ) by positivity]
  have h:=b (J^2)
  rw [Nat.sqrt_eq'] at h
  have hold:=Finset.sum_le_sum (s:=Finset.range (J^2)) (fun d hd=>PairedWalk.fewer s (Finset.mem_range.mp hd).le)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hold
  refine ⟨J^2,le_trans ?_ hold⟩
  have cap:2*max 1 B≤(m:ℝ)*a:=(div_le_iff₀ ap).mp hm
  have hj:2*max 1 B≤(J:ℝ)*a:=cap.trans (mul_le_mul_of_nonneg_right (by dsimp [J];push_cast;linarith) ap.le)
  have h2:=mul_le_mul_of_nonneg_left h (show 0≤(J:ℝ) by positivity)
  have aa:avg (J^2) live s≤(J:ℝ)*avg (J^2) live s:=le_mul_of_one_le_left (PairedWalk.avg_range _ _).1 jpos
  have jj:=mul_le_mul_of_nonneg_left aa (show 0≤(J:ℝ) by positivity)
  push_cast at *
  nlinarith [le_max_right (1:ℝ) B]
end
end CollatzConjecture.WalletTailClassification
namespace CollatzConjecture.WalletGainSharpTail
open PairedWalk (State rad fraction)
open WalletGainMedian (low high)
noncomputable section
set_option maxRecDepth 12000
def start (g:ℕ):State:=(205+g,337-(3:ℤ)^(205+g)*3199029553)
theorem radius_cap (g:ℕ) : rad (start g)≤60000:=by
  let k:=205+g
  have pow:(1:ℤ)≤3^k:=one_le_pow₀ (by norm_num)
  have low:337-(3:ℤ)^k*3199029553≤0:=by linarith
  have abs:((337-(3:ℤ)^k*3199029553).natAbs:ℤ)≤(3:ℤ)^k*3199029553:=by omega
  have ac:((337-(3:ℤ)^k*3199029553).natAbs:ℝ)≤(3:ℝ)^k*3199029553:=by exact_mod_cast abs
  have m:PairedWalk.mass (start g)≤3199029553:=by
    apply (div_le_iff₀ (show 0<(3:ℝ)^k by positivity)).mpr
    change ((337-(3:ℤ)^k*3199029553).natAbs:ℝ)≤3199029553*(3:ℝ)^k
    simpa [mul_comm] using ac
  have sq:=PairedWalk.rad_sq (start g)
  nlinarith [PairedWalk.rad_nn (start g)]
theorem physical (g d:ℕ) (pos:0<d) : (d.sqrt:ℝ)*(1-fraction low (high g) d)≤2^423*(207+g:ℕ) :=by
  have e:=WalletSharpTail.physical (WalletGainMedian.relation g) d pos
  have cap:WalletCubicRadius.dr (start g)≤1:=by
    unfold WalletCubicRadius.dr
    apply (div_le_iff₀ (WalletCubicRadius.den_pos _)).mpr
    have r:=radius_cap g
    unfold WalletCubicRadius.den
    dsimp [start];push_cast
    have rr:rad (start g)≤(1000:ℝ)^3:=by linarith
    exact rr.trans (by rw [one_mul];gcongr <;> linarith [show (0:ℝ) ≤ g by positivity])
  apply e.trans;apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (1:ℝ)+(205+g:ℕ)+WalletCubicRadius.dr (start g)≤(207+g:ℕ)
  push_cast;linarith
end
end CollatzConjecture.WalletGainSharpTail
namespace CollatzConjecture.WalletFairTail
open WalletPairedWords (Arm val)
open PairedWalk (State Holds fraction avg live)
open private order from Collatz.Community.Ledger.WalletPairedAll
noncomputable section
def Law (f:ℕ→ℝ):Prop:=(∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ d:ℕ,0<d →
      a≤(d.sqrt+1:ℕ)*(1-f d) ∧ (d.sqrt:ℝ)*(1-f d)≤b) ∧
    ∀ B:ℝ,∃ n:ℕ,B≤∑ d∈Finset.range n,(1-f d)
theorem holds {p q:Arm} {s:State} (rel:Holds s p q) (diff:¬∀n,val p n=val q n) : Law (fraction p q) :=by
  have non:s≠(0,0):=fun z=>diff ((PairedWalk.same_iff rel).mpr z)
  have transfer (d:ℕ):1-fraction p q d=avg d live s:=by
    rw [PairedWalk.fraction,PairedWalk.exact_count rel,mul_div_cancel_left₀ _ (show (2:ℝ)^d≠0 by positivity)]
    ring
  obtain ⟨a,ap,al⟩:=WalletTailClassification.lower non
  constructor
  · refine ⟨a,2^423*WalletSharpTail.size s,ap,?_,fun d dp=>?_⟩
    · unfold WalletSharpTail.size;positivity [WalletSharpTail.rad_nonneg s]
    · rw [transfer];exact ⟨al d,WalletSharpTail.sqrt_bound d dp s⟩
  · intro B
    obtain ⟨n,ok⟩:=WalletTailClassification.infinite_mean non B
    exact ⟨n,by simpa only [transfer] using ok⟩
theorem ordered {p q:Arm} {k:ℕ} (scale:q.slope=3^k*p.slope) (diff:¬∀n,val p n=val q n) : Law (fraction p q) :=by
  apply holds (s:=(k,(q.base:ℤ)-3^k*(p.base:ℤ))) _ diff
  intro n;dsimp only [val];rw [scale];push_cast;ring
theorem compatible {p q:Arm} (rel:WalletPairedAll.Compatible p q) (diff:¬∀n,val p n=val q n) : Law (fraction p q) :=by
  obtain ⟨i,j,eq⟩:=rel
  rcases Nat.le_total j i with l|r
  · exact ordered (order eq l) diff
  · have h:fraction p q=fraction q p:=by funext d;unfold fraction;rw [PairedWalk.swap_count]
    rw [h]
    exact ordered (order eq.symm r) (fun p=>diff (fun n=>(p n).symm))
end
end CollatzConjecture.WalletFairTail
#print axioms CollatzConjecture.WalletFirstGradeTail.uniform
#print axioms CollatzConjecture.WalletSquareBudget.sample
#print axioms CollatzConjecture.WalletUniformTail.scale
#print axioms CollatzConjecture.WalletSharpTail.physical
#print axioms CollatzConjecture.WalletTailClassification.infinite_mean
#print axioms CollatzConjecture.WalletGainSharpTail.physical
#print axioms CollatzConjecture.WalletFairTail.compatible
