import Collatz.Community.Ledger.WalletCertifiedSharpTail
namespace CollatzConjecture.WalletBurnIn
open PairedWalk (State avg lo hi live rad g)
open WalletSharpTail (size)
noncomputable section
set_option maxRecDepth 12000
theorem compose (m n:ℕ) (f:State→ℝ) (s:State) :
    avg (n+m) f s=avg m (avg n f) s :=by
  induction m generalizing s with
  | zero=>simp [avg]
  | succ m ih=>rw [show n+(m+1)=(n+m)+1 by omega,avg,avg,ih,ih]
theorem g_second (n:ℕ) (s:State) :
    avg n (fun t=>g t^2) s≤g s^2+n :=by
  induction n generalizing s with
  | zero=>simp [avg]
  | succ n ih=>
    obtain ⟨k,c⟩:=s
    have l:=ih (lo (k,c));have h:=ih (hi (k,c))
    rw [avg]
    by_cases zero:k=0
    · subst k;by_cases ev:c%2=0 <;> simp only [g,lo,hi,ev,ite_true,ite_false,Nat.zero_add,Nat.cast_zero,Nat.cast_one,Nat.cast_add] at * <;> linarith
    · obtain _|k:=k
      · contradiction
      by_cases ev:c%2=0 <;> simp only [g,lo,hi,ev,ite_true,ite_false,Nat.succ_ne_zero,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one] at * <;> linarith
theorem square_mean (n:ℕ) (f:State→ℝ) (s:State) : (avg n f s)^2≤avg n (fun t=>f t^2) s :=by
  induction n generalizing s with
  | zero=>simp [avg]
  | succ n ih=>simp only [avg];nlinarith [ih (lo s),ih (hi s),sq_nonneg (avg n f (lo s)-avg n f (hi s))]
theorem small_radius {k h:ℕ} {c:ℤ} (width:c.natAbs<2^h) : avg (32*h) rad (k,c)≤31:=by
  have rho:(29/30:ℝ)^32≤1/2:=by norm_num
  have scale:(29/30:ℝ)^(32*h)≤(1/2:ℝ)^h:=by
    rw [pow_mul];exact pow_le_pow_left₀ (by positivity) rho h
  have limit:rad (k,c)≤(2:ℝ)^h:=by
    have m:=PairedWalk.rad_sq (k,c)
    have pp:(1:ℝ)≤3^k:=one_le_pow₀ (by norm_num)
    have cap:PairedWalk.mass (k,c)≤(c.natAbs:ℝ):=by
      apply (div_le_iff₀ (by positivity)).mpr
      exact le_mul_of_one_le_right (by positivity) pp
    have x:(c.natAbs:ℝ)<(2:ℝ)^h:=by exact_mod_cast width
    have b:(1:ℝ)≤2^h:=one_le_pow₀ (by norm_num)
    nlinarith [PairedWalk.rad_nn (k,c),mul_self_le_mul_self (by positivity : (0:ℝ)≤1) b,
              mul_nonneg (sub_nonneg.mpr b) (show 0≤(2:ℝ)^h by positivity)]
  have a:=PairedWalk.radius_iter (32*h) (k,c)
  have z:=mul_le_mul scale limit (PairedWalk.rad_nn _) (by positivity)
  rw [←mul_pow] at z;norm_num at z
  linarith [show (0:ℝ)≤(29/30:ℝ)^(32*h) by positivity]
theorem average {k h b:ℕ} {c:ℤ} (width:c.natAbs<2^h) (height:k^2+32*h≤b^2) :
    avg (32*h) size (k,c)≤b+32:=by
  have sm:=small_radius (k:=k) width
  have ee:=g_second (32*h) (k,c)
  have sq:=(square_mean (32*h) g (k,c)).trans ee
  have hb:(k:ℝ)^2+(32*h:ℕ)≤(b:ℝ)^2:=by exact_mod_cast height
  have mg:avg (32*h) g (k,c)≤b:=le_of_sq_le_sq (sq.trans hb) (by positivity)
  have point (t:State) : size t≤g t+rad t+1:=by
    unfold size WalletCubicRadius.dr g
    have den:1≤WalletCubicRadius.den t.1:=by unfold WalletCubicRadius.den;nlinarith [show 0≤(t.1:ℝ)^3 by positivity,sq_nonneg (t.1:ℝ)]
    have dr:=div_le_self (PairedWalk.rad_nn t) den
    linarith
  have cmp:=PairedWalk.mono point (32*h) (k,c)
  have deal (n:ℕ) (s:State):avg n (fun t=>g t+rad t+1) s=avg n g s+avg n rad s+1:=by
    induction n generalizing s with
    | zero=>rfl
    | succ n ih=>simp only [avg,ih];ring
  rw [deal] at cmp;linarith
theorem tail {k h b:ℕ} {c:ℤ} (width:c.natAbs<2^h) (height:k^2+32*h≤b^2) (J:ℕ) (pos:0<J) :
    (J:ℝ)*avg (J^2+32*h) live (k,c)≤2^423*(b+32:ℕ) :=by
  have cmp:=PairedWalk.mono (WalletSharpTail.square J pos) (32*h) (k,c)
  have mulavg (n:ℕ) (a:ℝ) (f:State→ℝ) (s:State): avg n (fun t=>a*f t) s=a*avg n f s:=by
    induction n generalizing s with
    | zero=>rfl
    | succ n ih=>simp only [avg,ih];ring
  rw [mulavg,mulavg] at cmp
  rw [compose]
  exact cmp.trans (mul_le_mul_of_nonneg_left (by simpa using average width height) (by positivity))
end
end CollatzConjecture.WalletBurnIn
namespace CollatzConjecture.WalletMedianOrder
open PairedWalk (State avg lo hi live)
open WalletMergerEnvelopes (Reach)
noncomputable section
set_option maxRecDepth 12000
set_option exponentiation.threshold 2048
theorem reach_of_half {n:ℕ} {s:State} (good:avg n live s<1) : Reach n s:=by
  induction n generalizing s with
  | zero=>by_contra bad;change s≠(0,0) at bad;simp [avg,live,bad] at good
  | succ n ih=>
    by_cases left:avg n live (lo s)<1
    · exact Or.inl (ih left)
    · right;apply ih;simp only [avg] at good;linarith
private theorem square_cap (k r h:ℕ) (small:r^2≤h) : (k+6*(r+1)+32)^2≤4096*(k^2+h+1):=by
  zify at small ⊢
  nlinarith only [small,sq_nonneg ((k:ℤ)-6*(r:ℤ)),sq_nonneg ((k:ℤ)+6*(r:ℤ)-38),
      sq_nonneg (k:ℤ),sq_nonneg (r:ℤ),show (0:ℤ)≤h by positivity]
theorem above (k h:ℕ) (c:ℤ) (width:c.natAbs<2^h) :
    ∃ d≤2^861*(k^2+h+1),avg d live (k,c)≤1/2 :=by
  let b:=k+6*(h.sqrt+1)
  let J:=2^424*(b+32)
  have a:h≤(h.sqrt+1)^2:=(Nat.lt_succ_sqrt' h).le
  have bnd:k^2+32*h≤b^2:=by
    dsimp [b]
    nlinarith [Nat.zero_le (k*(h.sqrt+1)),a]
  have jp:0<J:=by dsimp [J];positivity
  have tail:=WalletBurnIn.tail width bnd J jp
  have step:avg (J^2+32*h) live (k,c)≤1/2:=by
    have eq:(J:ℝ)=2*((2:ℝ)^423*(b+32:ℕ)):=by dsimp [J];push_cast;rw [pow_succ];ring
    have pos:(0:ℝ)<J:=by exact_mod_cast jp
    apply le_of_mul_le_mul_left _ pos
    linarith only [eq,tail]
  have hh:h.sqrt^2≤h:=Nat.sqrt_le' h
  have bb:(b+32)^2≤4096*(k^2+h+1):=square_cap k h.sqrt h hh
  refine ⟨J^2+32*h,?_,step⟩
  change (2^424*(b+32))^2+32*h≤2^861*(k^2+h+1)
  rw [mul_pow,←pow_mul]
  have up:=Nat.mul_le_mul_left (2^848) bb
  norm_num at up ⊢
  omega
def length (c:ℤ):ℕ:=Nat.log 2 (1+c.natAbs)
theorem has (s:State) : ∃ d,avg d live s≤1/2:=by
  obtain ⟨k,c⟩:=s
  have w:=Nat.lt_pow_succ_log_self (by decide:1<2) (1+c.natAbs)
  obtain ⟨d,_,z⟩:=above k (length c+1) c (by dsimp [length];omega)
  exact ⟨d,z⟩
def median (s:State):ℕ:=by classical exact Nat.find (has s)
theorem attained (s:State) : avg (median s) live s≤1/2:=by classical exact Nat.find_spec (has s)
theorem least {s:State} {d:ℕ} (hit:avg d live s≤1/2) : median s≤d:=by classical exact Nat.find_min' (has s) hit
theorem bounds (k:ℕ) (c:ℤ) :
    let M:=median (k,c)
    k^2≤2*M ∧ 1+c.natAbs≤3^M ∧ M≤2^861*(k^2+length c+2):=by
  dsimp only
  let M:=median (k,c)
  have hit:=attained (k,c)
  have g:=WalletPairMedian.stopped (k:ℝ) M (k,c)
  simp only [WalletPairMedian.dev,sub_self,zero_pow,OfNat.ofNat_ne_zero,zero_add] at g
  have mul:=mul_le_mul_of_nonneg_left hit (sq_nonneg (k:ℝ))
  have kl:(k:ℝ)^2≤2*M:=by dsimp [M] at *;linarith
  have cd:=WalletPairLinearFloor.both (reach_of_half (by linarith:avg M live (k,c)<1))
  have w:=Nat.lt_pow_succ_log_self (by decide:1<2) (1+c.natAbs)
  obtain ⟨d,dl,p⟩:=above k (length c+1) c (by dsimp [length];omega)
  have num:1+c.natAbs≤3^M:=by simpa only [Nat.add_comm 1] using cd.2
  have eq:k^2+(length c+1)+1=k^2+length c+2:=by omega
  rw [eq] at dl
  exact ⟨by exact_mod_cast kl,num,(least p).trans dl⟩
theorem origin : median (0,0)=0:=Nat.eq_zero_of_le_zero (least (by norm_num [avg,live]))
end
end CollatzConjecture.WalletMedianOrder
namespace CollatzConjecture.WalletUniformOffset
open PairedWalk (avg live)
noncomputable section
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024
theorem tail {k h:ℕ} {c:ℤ} (width:c.natAbs<2^h) (d:ℕ) :
    (d.sqrt:ℝ)*avg d live (k,c)≤2^424*(k+6*(h.sqrt+1)+32:ℕ) :=by
  let b:=k+6*(h.sqrt+1)
  let R:=d.sqrt
  change (R:ℝ)*_≤2^424*(b+32:ℕ)
  have hb:k^2+32*h≤b^2:=by
    have a:h≤(h.sqrt+1)^2:=(Nat.lt_succ_sqrt' h).le
    dsimp [b];nlinarith [Nat.zero_le (k*(h.sqrt+1))]
  by_cases small:R≤2*b
  · have r:(R:ℝ)≤2*(b:ℝ):=by exact_mod_cast small
    have pr:=mul_le_mul_of_nonneg_left (PairedWalk.avg_range d (k,c)).2 (show 0≤(R:ℝ) by positivity)
    have a:2*(b:ℝ)≤2^424*(b+32:ℕ):=by
      push_cast;gcongr <;> norm_num
    linarith
  · let J:=R-b
    have big:0<J:=by dsimp [J];omega
    have shape:R=J+b:=by dsimp [J];omega
    have sz: J^2+32*h≤d:=by
      have r:R^2≤d:=Nat.sqrt_le' d
      rw [shape] at r
      nlinarith [Nat.zero_le (J*b)]
    have tail:=WalletBurnIn.tail width hb J big
    have le:=PairedWalk.fewer (k,c) sz
    have mu:=mul_le_mul_of_nonneg_left le (show (0:ℝ)≤J by positivity)
    have cap:R≤2*J:=by omega
    have up:(R:ℝ)≤2*J:=by exact_mod_cast cap
    have prod:=mul_le_mul_of_nonneg_right up (PairedWalk.avg_range d (k,c)).1
    rw [show (2:ℝ)^424=2*2^423 by norm_num]
    linarith only [prod,mu,tail]
theorem physical {k:ℕ} {c:ℤ} {p q:WalletPairedWords.Arm} (rel:PairedWalk.Holds (k,c) p q) (d:ℕ) :
    (d.sqrt:ℝ)*(1-PairedWalk.fraction p q d)≤2^424*(k+6*((WalletMedianOrder.length c+1).sqrt+1)+32:ℕ) :=by
  rw [PairedWalk.fraction,PairedWalk.exact_count rel,mul_div_cancel_left₀ _ (show (2:ℝ)^d≠0 by positivity)]
  rw [sub_sub_cancel]
  apply tail
  have e:=Nat.lt_pow_succ_log_self (by decide:1<2) (1+c.natAbs)
  unfold WalletMedianOrder.length;omega
end
end CollatzConjecture.WalletUniformOffset
namespace CollatzConjecture.WalletOffsetFloor
open PairedWalk (avg live)
open WalletMedianOrder (length median least attained)
private theorem bits {k d:ℕ} {c:ℤ} (b:1+c.natAbs≤3^d):length c≤2*d:=by
  have h:(3:ℕ)^d≤2^(2*d):=by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) d
  have v:=Nat.log_mono_right (b:=2) (b.trans h)
  simpa [length,Nat.log_pow (by decide:1<2)] using v
theorem size_floor (k:ℕ) (c:ℤ) : k^2+length c≤4*median (k,c) :=by
  obtain ⟨a,b,_⟩:=WalletMedianOrder.bounds k c
  have v:=bits (k:=k) b
  omega
theorem nearly (k:ℕ) (c:ℤ) (non:(k,c)≠(0,0)) :
    ∃ d:ℕ,1/2<avg d live (k,c) ∧ k^2+length c≤4*(d+1) :=by
  let m:=median (k,c)
  have mp:0 < m:=by
    by_contra! neg
    have z:m=0:=by omega
    have hit:=attained (k,c)
    change avg m live (k,c)≤1/2 at hit
    rw [z] at hit
    norm_num [avg,live,non] at hit
  have prev:m-1 < m:=by omega
  have h:1/2<avg (m-1) live (k,c):=by
    by_contra! small;have w:=least small;change m ≤ m-1 at w;omega
  exact ⟨m-1,h,by rw [show m-1+1=m by omega];exact size_floor k c⟩
end CollatzConjecture.WalletOffsetFloor
#print axioms CollatzConjecture.WalletBurnIn.tail
#print axioms CollatzConjecture.WalletMedianOrder.bounds
#print axioms CollatzConjecture.WalletUniformOffset.physical
#print axioms CollatzConjecture.WalletOffsetFloor.nearly
