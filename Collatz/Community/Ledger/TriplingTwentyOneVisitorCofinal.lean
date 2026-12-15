import Collatz.Community.Ledger.TriplingTwentyOneVisitor

namespace CollatzConjecture.TwentyOneVisitor
open Function TriplingForwardEndpointResidual TriplingOneFamilySparseRequests
open private through_head odd_then_reserve reserve_growth solve_mul from
  Collatz.Community.Ledger.TriplingFixedHeightSparse
open private drops_of_iterate noWord_of_congruence from
  Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private step_even step_odd from Collatz.Community.Ledger.TriplingSynchronizedCollateralReturn
set_option maxHeartbeats 1000000

private theorem odd_exponent_le {i j a b : ℕ} (ha : ¬ (2 ∣ a))
    (eqn : 2 ^ i * a = 2 ^ j * b) : j ≤ i := by
  by_contra! gt
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
  rw [hd,pow_add,pow_succ] at eqn
  apply ha
  refine ⟨2^d*b, Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i) ?_⟩
  calc
    2^i*a = _ := eqn
    _ = _ := by ring

/-- The new congruence forces the terminal odd-run coefficient to be 1 mod 4;
the earlier even-exponent tower would require it to be 3 mod 4. -/
theorem incompatible {k : ℕ} (p : Paid k) : ¬SynchronizedCollateral.ClockTwoPaid k := by
  obtain ⟨r,w,t,_,wp,shape,phase⟩ := p
  rintro ⟨L,j,v,a,H,_,vp,odd,shape',tower,_,_⟩
  have eqn := Nat.eq_of_mul_eq_mul_left (by decide : 0<16) (shape.symm.trans shape')
  have nodw : ¬2∣w := by
    intro hd
    have h := dvd_mul_of_dvd_right hd (3^r)
    rw [phase] at h
    omega
  have four := Nat.pow_dvd_pow 2 (show 2≤j+1 by obtain ⟨i,hi⟩ := odd; omega)
  change 4 ∣ 2^(j+1) at four
  rw [←tower] at four
  have nodv : ¬2∣v := by
    intro hd
    have h := dvd_mul_of_dvd_right hd (3^(L+2))
    omega
  have Lh := Nat.le_antisymm (odd_exponent_le nodw eqn) (odd_exponent_le nodv eqn.symm)
  subst L
  have vw := Nat.eq_of_mul_eq_mul_left (by positivity) eqn
  subst v
  have eq : 3^(r+19+2)*w=3^21*(8571+2^104*t) := by
    rw [show r+19+2=r+21 by omega,pow_add,←phase]; ring
  rw [eq] at four
  have bad (z : ℕ) : ¬4 ∣ 3^21*(8571+2^104*z)+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,Nat.add_mod 8571,Nat.mul_mod (2^104)]
    norm_num
  exact bad t four

private theorem reserve_old {L w f j R : ℕ} (wp : 0<w) (cap : w<2^f)
    (room : 2*f≤L+2) (height : 8≤R) (address : L+2+f+5<3^(R-1))
    (physical : 2^L*w=260+243*j) (ternary : 6*(154+144*j)-1 ≡ 32 [MOD 3^R]) :
    TriplingMersenneSupport.S (154+144*j) ∧ ¬good (j+1) := by
  let n := 615+576*j
  let B := 154+144*j
  have bp : 0<B := Nat.add_pos_left (by decide : 0<154) _
  have shape : 2^(L+2)*w=1040+972*j := by
    have eq : 2^(L+2)*w=4*(2^L*w) := by rw [pow_add]; ring
    rw [eq,physical]; omega
  have nlt : n<2^(L+2)*w := by rw [shape]; dsimp [n]; omega
  have lim : 2^(L+2)*w<2^(L+2+f) := by
    rw [pow_add (2:ℕ) (L+2) f]
    exact Nat.mul_lt_mul_of_pos_left cap (by positivity)
  have size : n.size≤L+2+f := Nat.size_le.mpr (nlt.trans lim)
  have reserve : 2^f*n ≤ 3^(L+2)*w-1 := by
    have h := Nat.mul_lt_mul_of_pos_left nlt (by positivity : 0<2^f)
    have e : 2^f*(2^(L+2)*w)=2^(L+2+f)*w := by rw [pow_add (2:ℕ) (L+2) f]; ring
    rw [e] at h
    have h' := Nat.mul_le_mul_right w (reserve_growth f (L+2) room)
    omega
  have middle := odd_then_reserve n (L+2) f w wp (by omega) reserve
  have total : drops n (f+(L+2)+4) n=false := by
    change drops (615+576*j) _ (615+576*j)=false
    rw [through_head,←show 2^(L+2)*w-1=1039+972*j by rw [shape]; omega]
    exact middle
  constructor
  · let ray : RequestRay := ⟨615,576,154,144⟩
    have reg : TriplingMersenneSupport.paperRequests[0]?=some ray := rfl
    change sparse Nat.size TriplingMersenneSupport.paperRequests (parent ray j)=true
    apply sparse_of_request (List.mem_of_getElem? reg) (by decide)
      (by change (154+144*j)%144=10; omega)
    change drops n n.size n=false
    cases test : drops n n.size n with
    | false => rfl
    | true =>
      have later := drops_mono n _ _ n (show n.size≤f+(L+2)+4 by omega) test
      rw [total] at later
      contradiction
  · intro old
    have base : 10+144*(j+1)=B := by dsimp [B]; omega
    change (_ ∨ _) ∧ (forwardTest (10+144*(j+1)) (9*(10+144*(j+1))-1) ∨
      wordTest (6*(10+144*(j+1))-1)) at old
    rw [base] at old
    have ult : 6*B<2^(L+2)*w := by rw [shape]; dsimp only [B]; omega
    have logu := (Nat.log2_lt (show 6*B≠0 by omega)).mpr (ult.trans lim)
    obtain fw|bw := old.2
    · obtain ⟨i,hi,pos,fee⟩ := fw
      have bl := (Nat.log2_lt bp.ne').mpr (show B<2^(L+2+f) by omega)
      have first : shortcutStep^[2] n=9*B-1 := by
        change shortcutStep (shortcutStep n) = _
        rw [show n=2*(307+288*j)+1 by dsimp [n]; omega,step_odd,
          show 3*(307+288*j)+2=2*(461+432*j)+1 by omega,step_odd]
        dsimp only [B]; omega
      have path : shortcutStep^[i+2] n=shortcutStep^[i] (9*B-1) := by rw [iterate_add_apply,first]
      have bn : B≤n := by dsimp only [B,n]; omega
      have low : shortcutStep^[i] (9*B-1)<n := by clear * - pos fee bn; omega
      have hit := drops_of_iterate (show i+2≤f+(L+2)+4 by omega)
        (path.symm ▸ pos) (path.symm ▸ low)
      rw [total] at hit
      contradiction
    · apply noWord_of_congruence height ternary _ bw
      change (6*B-1+1).log2+5<_
      rw [Nat.sub_add_cancel (by omega : 1≤6*B)]
      omega

private theorem address_bound (R : ℕ) (hR : 8≤R) : 6*R+400 < 3^(R-1) := by
  induction R,hR using Nat.le_induction with
  | base => decide
  | succ R hR ih =>
    have step : 3^(R+1-1) = 3^(R-1)*3 := by rw [←pow_succ]; congr 1; omega
    rw [step]
    omega

/-- Arbitrarily large actual sparse parents pay via the 21-step-shorter
visitor while failing both arms of the previous residual recognizer. -/
theorem cofinal_sparse_strict (N : ℕ) :
    ∃ k>N, TriplingMersenneSupport.S (10+144*k) ∧
      SynchronizedCollateral.Remaining k ∧ Paid k := by
  let R := N+8
  let r := 4*R+241
  let L := r+19
  let f := 105+2*(R+2)
  let P := 3^(R+2)
  have pp : 0<P := by dsimp [P]; positivity
  have rr : 8≤R := by dsimp [R]; omega
  have ll : 2*f≤L+2 := by dsimp [L,r,f]; omega
  have address : L+2+f+5<3^(R-1) := by
    have big := address_bound R rr
    dsimp only [L,r,f]
    omega
  obtain ⟨x,hx⟩ := solve_mul ((by decide : Nat.Coprime 3 (2^104)).pow_left r) 8571
  obtain ⟨y,hy⟩ := solve_mul ((by decide : Nat.Coprime 2 3).pow (L+5) (R+2)) 301
  let co : Nat.Coprime (2^104) P := (by decide : Nat.Coprime 2 3).pow 104 (R+2)
  let c := Nat.chineseRemainder co x y
  let M := 2^104*P
  let w := c.val+M
  have mp : 0<M := Nat.mul_pos (by positivity) pp
  have wp : 0<w := Nat.add_pos_right _ mp
  have wc : w ≡ c.val [MOD M] := by change (c.val+M)%M=c.val%M; simp
  have wx := (wc.of_dvd (show 2^104∣M from dvd_mul_right ..)).trans c.prop.1
  have wy := (wc.of_dvd (show P∣M from dvd_mul_left ..)).trans c.prop.2
  have phase : (3^r*w)%2^104=8571 := (wx.mul_left _).trans hx
  have gain := Nat.mod_add_div (3^r*w) (2^104)
  rw [phase] at gain
  have wcap : w<2^f := by
    have modest : c.val < M := Nat.chineseRemainder_lt_mul co x y (by decide) pp.ne'
    have pb : P≤2^(2*(R+2)) := by
      change 3^(R+2)≤2^(2*(R+2))
      rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have hb := Nat.mul_le_mul_left (2^104) pb
    have endcap : 2^f=2*(2^104*2^(2*(R+2))) := by
      dsimp only [f]
      rw [pow_add]; ring
    rw [endcap]
    change c.val+M<_
    change M≤_ at hb
    omega
  let t := 2^L*w
  have coeff : 2^(L+5)*w=32*t := by dsimp only [t]; rw [pow_add]; ring
  have target : 32*t ≡ 301 [MOD P] := coeff ▸ (wy.mul_left (2^(L+5))).trans hy
  have tm : t ≡ 17 [MOD 243] := by
    have d : 3^5∣P := Nat.pow_dvd_pow 3 (by omega)
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 243 32=1)
      ((target.of_dvd d).trans (by decide : 301 ≡ 32*17 [MOD 243]))
  have tlo : 17+243*(N+1)≤t := by
    have hlarge : N+9≤L := by dsimp only [L,r,R]; omega
    have po := Nat.pow_le_pow_right (by decide : 0<2) hlarge
    have self : N<2^N := Nat.lt_two_pow_self
    have spread := Nat.le_mul_of_pos_right (2^L) wp
    rw [pow_add (2:ℕ) N 9] at po
    change 2^L≤t at spread
    clear * - po self spread
    omega
  have rem : t%243=17 := tm
  let k := t/243
  have tf : t=17+243*k := by
    have h := Nat.mod_add_div t 243
    rw [rem] at h
    exact h.symm
  have big : N<k := by omega
  have ucong : 6*(10+144*k)-1 ≡ 32 [MOD 3^R] := by
    let Z := 6*(10+144*k)-1
    have form : 9*Z+13=32*t := by dsimp only [Z]; omega
    have modulus : 9*3^R=P := by dsimp only [P]; rw [pow_add]; ring
    have conj : 9*Z+13 ≡ 9*32+13 [MOD 9*3^R] := by rw [form,modulus]; exact target
    have can := Nat.ModEq.add_right_cancel' 13 conj
    exact Nat.ModEq.mul_left_cancel' (by decide : 9≠0) can
  have hPay : Paid k := by
    refine ⟨r,w,_,by dsimp only [r]; omega,wp,?_,gain.symm⟩
    change 27*(10+144*k)+2=16*t
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤k by omega)
  have kform : k=j+1 := by omega
  have phys : 2^L*w=260+243*j := by change t=_; omega
  have bform : 10+144*k=154+144*j := by omega
  rw [bform] at ucong
  have old := reserve_old wp wcap ll rr address phys ucong
  exact ⟨k,big,bform ▸ old.1,⟨kform ▸ old.2, incompatible hPay⟩,hPay⟩

#print axioms cofinal_sparse_strict

end CollatzConjecture.TwentyOneVisitor
