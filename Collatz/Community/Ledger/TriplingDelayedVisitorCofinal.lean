import Collatz.Community.Ledger.TriplingDelayedTwentyOneVisitor

/-! Cofinality for the five-step delayed twenty-one visitor family
(Principia part lean-36a3dfb86eb8; statement and construction outline by @uimspeedrun).
Adapts the reserve and ternary estimates of `TwentyOneVisitor.cofinal_sparse_strict`
to `DelayedTwentyOneVisitor.Paid`: for k = 2j with s = 77+2187j = 2^(r+21) w, CRT imposes
3^r w ≡ 8571 mod 2^104 and 64 s ≡ 2741 mod 3^(R+4). -/
namespace CollatzConjecture.DelayedTwentyOneVisitorCofinal
open Function TriplingForwardEndpointResidual TriplingOneFamilySparseRequests
open private odd_then_reserve reserve_growth solve_mul from
  Collatz.Community.Ledger.TriplingFixedHeightSparse
open private drops_of_iterate noWord_of_congruence from
  Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private step_even step_odd from Collatz.Community.Ledger.TriplingSynchronizedCollateralReturn
set_option maxHeartbeats 1000000

/-- The seven-step head from the row-zero source n = 39+1152j to s-1 = 76+2187j stays ≥ n. -/
private theorem head_seven (j f : ℕ) :
    drops (39+1152*j) (f+7) (39+1152*j) = drops (39+1152*j) f (76+2187*j) := by
  have e₁ : shortcutStep (39+1152*j)=59+1728*j := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
  have e₂ : shortcutStep (59+1728*j)=89+2592*j := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
  have e₃ : shortcutStep (89+2592*j)=134+3888*j := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
  have e₄ : shortcutStep (134+3888*j)=67+1944*j := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]; omega
  have e₅ : shortcutStep (67+1944*j)=101+2916*j := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
  have e₆ : shortcutStep (101+2916*j)=152+4374*j := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
  have e₇ : shortcutStep (152+4374*j)=76+2187*j := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]; omega
  simp only [drops,e₁,e₂,e₃,e₄,e₅,e₆,e₇,show ¬(39+1152*j < 39+1152*j) by omega,
    show ¬(59+1728*j < 39+1152*j) by omega,show ¬(89+2592*j < 39+1152*j) by omega,
    show ¬(134+3888*j < 39+1152*j) by omega,show ¬(67+1944*j < 39+1152*j) by omega,
    show ¬(101+2916*j < 39+1152*j) by omega,show ¬(152+4374*j < 39+1152*j) by omega,
    and_false,decide_false,Bool.false_or]

private theorem address_bound' (R : ℕ) (hR : 8 ≤ R) : 6*R+400 < 3^(R-1) := by
  induction R,hR using Nat.le_induction with
  | base => decide
  | succ R hR ih =>
    have step : 3^(R+1-1) = 3^(R-1)*3 := by rw [←pow_succ]; congr 1; omega
    rw [step]
    omega

/-- Even indices are never paid by the two earlier two-step certificates. -/
private theorem excludes_even (j : ℕ) : ¬ TwentyOneVisitor.Paid (2*j) ∧
    ¬ SynchronizedCollateral.ClockTwoPaid (2*j) := by
  have nodiv : ¬32 ∣ 27*(10+144*(2*j))+2 := by omega
  constructor
  · rintro ⟨r,w,_,_,_,sh,_⟩
    rw [pow_succ] at sh
    apply nodiv
    exact ⟨2^(r+18)*w,by rw [sh]; ring⟩
  · rintro ⟨L,r,w,a,H,hh,wp,odd,sh,tower,ter,gain⟩
    have le : 1 ≤ L := by omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add] at sh
    apply nodiv
    exact ⟨2^i*w,by rw [sh]; ring⟩

/-- Arbitrarily large actual sparse parents in the twenty-one-visitor residual
are paid by the five-step delayed visitor. -/
theorem cofinal_sparse_strict (N : ℕ) :
    ∃ k > N, TriplingMersenneSupport.S (10+144*k) ∧
      TwentyOneVisitor.Remaining k ∧ DelayedTwentyOneVisitor.Paid k := by
  let R := N+8
  let r := 4*R+241
  let q := r+21
  let f := 105+2*(R+4)
  let P := 3^(R+4)
  have pp : 0 < P := by dsimp [P]; positivity
  have rr : 8 ≤ R := by dsimp [R]; omega
  have qf : 2*f ≤ q := by dsimp [q,r,f]; omega
  have address : q+f+5 < 3^(R-1) := by
    have big := address_bound' R rr
    dsimp only [q,r,f]
    omega
  obtain ⟨x,hx⟩ := solve_mul ((by decide : Nat.Coprime 3 (2^104)).pow_left r) 8571
  obtain ⟨y,hy⟩ := solve_mul ((by decide : Nat.Coprime 2 3).pow (r+27) (R+4)) 2741
  let co : Nat.Coprime (2^104) P := (by decide : Nat.Coprime 2 3).pow 104 (R+4)
  let c := Nat.chineseRemainder co x y
  let M := 2^104*P
  let w := c.val+M
  have mp : 0 < M := Nat.mul_pos (by positivity) pp
  have wp : 0 < w := Nat.add_pos_right _ mp
  have wc : w ≡ c.val [MOD M] := by change (c.val+M)%M=c.val%M; simp
  have wx := (wc.of_dvd (show 2^104∣M from dvd_mul_right ..)).trans c.prop.1
  have wy := (wc.of_dvd (show P∣M from dvd_mul_left ..)).trans c.prop.2
  have phase : (3^r*w)%2^104=8571 := (wx.mul_left _).trans hx
  have gain := Nat.mod_add_div (3^r*w) (2^104)
  rw [phase] at gain
  have wcap : w < 2^f := by
    have modest : c.val < M := Nat.chineseRemainder_lt_mul co x y (by decide) pp.ne'
    have pb : P ≤ 2^(2*(R+4)) := by
      change 3^(R+4) ≤ 2^(2*(R+4))
      rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have hb := Nat.mul_le_mul_left (2^104) pb
    have endcap : 2^f=2*(2^104*2^(2*(R+4))) := by
      dsimp only [f]
      rw [pow_add]; ring
    rw [endcap]
    change c.val+M < _
    change M ≤ _ at hb
    omega
  obtain ⟨s,hs⟩ : ∃ s, s = 2^q*w := ⟨_,rfl⟩
  have coeff : 2^(r+27)*w=64*s := by
    rw [hs,show r+27=q+6 by dsimp only [q],pow_add]; ring
  have target : 64*s ≡ 2741 [MOD P] := coeff ▸ (wy.mul_left (2^(r+27))).trans hy
  have sm : s ≡ 77 [MOD 2187] := by
    have d : 3^7∣P := Nat.pow_dvd_pow 3 (by omega)
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2187 64=1)
      ((target.of_dvd d).trans (by decide : 2741 ≡ 64*77 [MOD 2187]))
  have rem : s%2187=77 := sm
  obtain ⟨j,hj⟩ : ∃ j, j = s/2187 := ⟨_,rfl⟩
  have sf : s=77+2187*j := by
    have h := Nat.mod_add_div s 2187
    rw [rem,←hj] at h
    exact h.symm
  have spread : 2^q ≤ s := by rw [hs]; exact Nat.le_mul_of_pos_right _ wp
  have big : N < j := by
    have hlarge : N+12 ≤ q := by dsimp only [q,r,R]; omega
    have po := Nat.pow_le_pow_right (by decide : 0 < 2) hlarge
    have self : N < 2^N := Nat.lt_two_pow_self
    rw [pow_add (2:ℕ) N 12] at po
    clear * - po self spread sf
    omega
  have run : 77+2187*j=2^(r+21)*w := by rw [←sf,hs]
  have hPay : DelayedTwentyOneVisitor.Paid (2*j) :=
    DelayedTwentyOneVisitor.paid_of_phase (by dsimp only [r]; omega) wp run gain.symm
  have ucong : 6*(10+144*(2*j))-1 ≡ 32 [MOD 3^R] := by
    obtain ⟨Z,hZ⟩ : ∃ Z, Z = 6*(10+144*(2*j))-1 := ⟨_,rfl⟩
    rw [←hZ]
    have form : 81*Z+149=64*s := by rw [hZ,sf]; omega
    have modulus : 81*3^R=P := by dsimp only [P]; rw [pow_add]; ring
    have conj : 81*Z+149 ≡ 81*32+149 [MOD 81*3^R] := by rw [form,modulus]; exact target
    have can := Nat.ModEq.add_right_cancel' 149 conj
    exact Nat.ModEq.mul_left_cancel' (by decide : 81≠0) can
  -- the source survives its whole size clock
  obtain ⟨n,hn⟩ : ∃ n, n = 39+1152*j := ⟨_,rfl⟩
  have hns : n < s := by omega
  have lim : s < 2^(q+f) := by
    rw [hs,pow_add (2:ℕ) q f]
    exact Nat.mul_lt_mul_of_pos_left wcap (by positivity)
  have start : n ≤ 2^q*w-1 := by rw [←hs]; omega
  have reserve : 2^f*n ≤ 3^q*w-1 := by
    have h := Nat.mul_lt_mul_of_pos_left hns (by positivity : 0 < 2^f)
    have e : 2^f*s=2^(q+f)*w := by rw [hs,pow_add (2:ℕ) q f]; ring
    rw [e] at h
    have h' := Nat.mul_le_mul_right w (reserve_growth f q qf)
    omega
  have middle := odd_then_reserve n q f w wp start reserve
  have total : drops n (f+q+7) n=false := by
    rw [hn,head_seven,show 76+2187*j=2^q*w-1 by rw [←hs]; omega,←hn]
    exact middle
  have sizeN : n.size ≤ f+q+7 := Nat.size_le.mpr
    (lt_of_lt_of_le (hns.trans lim) (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 2*j by omega)
  have bform : 10+144*(2*j)=154+144*u := by omega
  have nform : 615+576*u=n := by omega
  have sparseB : TriplingMersenneSupport.S (10+144*(2*j)) := by
    rw [bform]
    let ray : RequestRay := ⟨615,576,154,144⟩
    have reg : TriplingMersenneSupport.paperRequests[0]?=some ray := rfl
    change sparse Nat.size TriplingMersenneSupport.paperRequests (parent ray u)=true
    apply sparse_of_request (List.mem_of_getElem? reg) (by decide)
      (by change (154+144*u)%144=10; omega)
    change drops (615+576*u) (615+576*u).size (615+576*u)=false
    rw [nform]
    cases test : drops n n.size n with
    | false => rfl
    | true =>
      have later := drops_mono n _ _ n sizeN test
      rw [total] at later
      exact absurd later (by decide)
  have notgood : ¬good (2*j) := by
    intro old
    change (_ ∨ _) ∧ (forwardTest (10+144*(2*j)) (9*(10+144*(2*j))-1) ∨
      wordTest (6*(10+144*(2*j))-1)) at old
    obtain fw|bw := old.2
    · obtain ⟨i,hi,pos,fee⟩ := fw
      have bl := (Nat.log2_lt (show 10+144*(2*j)≠0 by omega)).mpr
        (show 10+144*(2*j) < 2^(q+f) by omega)
      have first : shortcutStep^[2] n=9*(10+144*(2*j))-1 := by
        rw [hn]
        change shortcutStep (shortcutStep _) = _
        rw [show 39+1152*j=2*(19+576*j)+1 by omega,step_odd,
          show 3*(19+576*j)+2=2*(29+864*j)+1 by omega,step_odd]
        omega
      have path : shortcutStep^[i+2] n=shortcutStep^[i] (9*(10+144*(2*j))-1) := by
        rw [iterate_add_apply,first]
      have low : shortcutStep^[i] (9*(10+144*(2*j))-1) < n := by clear * - pos fee hn; omega
      have hit := drops_of_iterate (show i+2 ≤ f+q+7 by omega)
        (path.symm ▸ pos) (path.symm ▸ low)
      rw [total] at hit
      exact absurd hit (by decide)
    · apply noWord_of_congruence rr ucong _ bw
      change (6*(10+144*(2*j))-1+1).log2+5 < _
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 6*(10+144*(2*j)))]
      have logu := (Nat.log2_lt (show 6*(10+144*(2*j))≠0 by omega)).mpr
        (show 6*(10+144*(2*j)) < 2^(q+f) by omega)
      omega
  have ex := excludes_even j
  exact ⟨2*j,by omega,sparseB,⟨⟨notgood,ex.2⟩,ex.1⟩,hPay⟩

#print axioms cofinal_sparse_strict

end CollatzConjecture.DelayedTwentyOneVisitorCofinal
