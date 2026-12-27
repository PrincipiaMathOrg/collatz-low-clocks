import Collatz.Community.Ledger.WeightedCentreOriginalLiveSeedNow

namespace CollatzConjecture.WeightedCentreFixedPrefixSeedNow
open Function
open WeightedCentrePhysicalPhaseRebaseNow
open WeightedCentreCompatibleSeedPhaseNow
open CompatibleCentreEqualSeedNow CompatibleCentrePacketActionNow
open PureIntegerRelayTail (a B)
open DirectGeneralCentrePairNow (Compatible centre_phase)
open DirectCentreCarryNow (centreNum shift_identity)
open PreparedDebtConstructiveNow (S actualWord actualWord_identity)
set_option maxHeartbeats 6000000

/-- Retain the full ten-bit witness in the physical seed construction.
The algebraic construction uses the checked prescribed word and two-bridge
lemmas; no new packet or grade search. -/
private theorem two_pow_head (n : ℕ) : n+1≤(2:ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ];omega

/-- Given an exact compatible pair with equal odd count p and
the selected full phase, construct the actual balanced seed of
residual -3. Headroom is an explicit natural inequality. -/
theorem seed_from_phase_mod1024 (L U : List Bool) (k A p r : ℕ)
    (hc : Compatible L U k A) (hl : L.count true=p) (hu : U.count true=p)
    (hp : 4≤p) (hroom : 3*3^p≤4*(12*2^k+A))
    (hmod : 256∣12*2^k+A+31*3^p)
    (hphase : ∀ v : ℕ,
      (2:ℕ)^(a (r+3^(p-2)*v)+k) ≡ 12*2^k+A [MOD 3^p])
    (hhead : ∀ v : ℕ, 12*2^k+A+31*3^p≤(2:ℕ)^(a (r+3^(p-2)*v)+k)) :
    ∃ P : Phase (p-2) (k+2) (fun v=>B (r+3^(p-2)*v))
        (fun v=>9*B (r+3^(p-2)*v)-1),
      (∀ v, P.y v=P.x v+3) ∧ (∀ v, P.x v%1024=120) := by
  obtain ⟨lenL,lenU,numL,numU⟩ := hc
  let t := fun v : ℕ => r+3^(p-2)*v
  let M := (3:ℕ)^p
  let c0 := 12*2^k+A
  let F := fun v : ℕ => (2:ℕ)^(a (t v)+k)-c0
  let x := fun v : ℕ => F v/M-1
  have bal (v : ℕ) : M*(x v+1)+c0=(2:ℕ)^(a (t v)+k) := by
    have hf : F v+c0=(2:ℕ)^(a (t v)+k) := by
      unfold F c0
      exact Nat.sub_add_cancel (by have h:=hhead v;dsimp [t] at *;omega)
    have hm := hphase v
    change (2:ℕ)^(a (t v)+k) ≡ c0 [MOD M] at hm
    rw [←hf] at hm
    have hz : F v ≡ 0 [MOD M] := by
      apply Nat.ModEq.add_right_cancel' c0
      simpa only [zero_add] using hm
    have hd : M∣F v := Nat.dvd_of_mod_eq_zero (by simpa only [Nat.ModEq,Nat.zero_mod] using hz)
    have he : M*(F v/M)=F v := Nat.mul_div_cancel' hd
    have hhead' := hhead v
    change c0+31*M≤(2:ℕ)^(a (t v)+k) at hhead'
    have hh : c0+2*M≤(2:ℕ)^(a (t v)+k) := by omega
    rw [←hf,←he] at hh
    have hM : 0<M := by unfold M;positivity
    have hq : 2≤F v/M := by
      by_contra! h
      have H := Nat.mul_lt_mul_of_pos_left h hM
      omega
    have hx : x v+1=F v/M := by
      dsimp [x]
      omega
    rw [hx,he]
    exact hf
  have xp (v : ℕ) : 0<x v := by
    have hb := bal v
    have hhead' := hhead v
    change c0+31*M≤(2:ℕ)^(a (t v)+k) at hhead'
    have hh : c0+2*M≤(2:ℕ)^(a (t v)+k) := by omega
    rw [←hb] at hh
    by_contra! h
    have e : x v=0 := by omega
    rw [e,zero_add,mul_one] at hh
    have hM : 0<M := by unfold M;positivity
    omega
  have hB (v : ℕ) : 2^k*B (t v)+12*2^k=(2:ℕ)^(a (t v)+k) := by
    have h12 : 12≤(2:ℕ)^(a (t v)) := by
      have h4 : 4≤a (t v) := by unfold a;omega
      have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) h4
      norm_num at h
      omega
    unfold B
    rw [pow_add,show 12*(2:ℕ)^k=2^k*12 by ring,←Nat.mul_add,Nat.sub_add_cancel h12]
    ring
  have low (v : ℕ) : 3^L.count true*x v+S L=2^L.length*B (t v) := by
    have h := shift_identity L
    rw [lenL,numL,hl] at h
    rw [lenL,hl]
    have hb:=bal v
    have ht:=hB v
    change 3^p*(x v+1)+(12*2^k+A)=_ at hb
    change 3^p+(2^k+A)=2^k+S L at h
    nlinarith only [hb,ht,h]
  have high (v : ℕ) : 3^U.count true*(9*x v+8)+S U=2^U.length*(9*B (t v)-1) := by
    have h:=shift_identity U
    rw [lenU,numU,hu] at h
    have hb:=bal v
    have ht:=hB v
    have hbpos : 0<B (t v) := by
      unfold B
      have h4 : 4≤a (t v) := by unfold a;omega
      have h:=Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) h4
      norm_num at h
      omega
    have e : (2:ℕ)^k*(9*B (t v)-1)+2^k=9*(2^k*B (t v)) := by
      calc
        _ = 2^k*(9*B (t v)-1)+2^k*1 := by rw [mul_one]
        _ = 2^k*((9*B (t v)-1)+1) := by rw [Nat.mul_add]
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤9*B (t v))];ring
    rw [lenU,hu]
    change 3^p*(x v+1)+(12*2^k+A)=_ at hb
    nlinarith only [hb,ht,h,e]
  have lhit (v : ℕ) : shortcutStep^[k] (x v)=B (t v) := by
    simpa only [lenL] using shortcutIterate_of_prescribedWord (low v)
  have uhit (v : ℕ) : shortcutStep^[k] (9*x v+8)=9*B (t v)-1 := by
    simpa only [lenU] using shortcutIterate_of_prescribedWord (high v)
  have lc (v : ℕ) : shortcutOddCount k (x v)=p := by
    simpa only [lenL,hl] using prescribed_count (low v)
  have uc (v : ℕ) : shortcutOddCount k (9*x v+8)=p := by
    simpa only [lenU,hu] using prescribed_count (high v)
  have hp' : p-2+2=p := by omega
  let W := (2:ℕ)^(a r+k+2)
  have hW : W%3≠0 := by
    unfold W
    simpa only [mul_one] using WeightedCentreCommonUnitPrefixNow.even_pad_unit (a r+k+2) 1 (by decide)
  have power (v : ℕ) : (2:ℕ)^(a (t v)+k)*4=W*(2:ℕ)^(66*3^(p-2)*v) := by
    have he : a (t v)+k+2=a r+k+2+66*3^(p-2)*v := by unfold t a;ring
    calc
      _ = (2:ℕ)^(a (t v)+k+2) := by simp only [pow_add]; norm_num
      _ = _ := by rw [he,pow_add]
  let c := 4*c0+4*M
  let d := 4*c0+M
  have hd : d+3*M=4*c0+4*M := by dsimp [d];ring
  let P : Phase (p-2) (k+2) (fun v=>B (r+3^(p-2)*v))
        (fun v=>9*B (r+3^(p-2)*v)-1) :=
    { x:=fun v=>4*x v, y:=fun v=>4*x v+3, w:=W, c:=c, d:=d,
      wunit:=hW,
      affineX:=by
        intro v
        rw [hp',←power]
        dsimp [c,M]
        have e:=congrArg (fun N : ℕ=>4*N) (bal v)
        change 4*(3^p*(x v+1)+c0)=_ at e
        nlinarith only [e],
      affineY:=by
        intro v
        rw [hp',←power]
        have e:=congrArg (fun N : ℕ=>4*N) (bal v)
        change 4*(3^p*(x v+1)+c0)=_ at e
        change 3^p*(4*x v+3)+d=_
        change d+3*3^p=4*c0+4*3^p at hd
        nlinarith only [e,hd],
      positiveX:=fun v=>by have h:=xp v;omega,
      positiveY:=fun v=>by omega,
      contactX:=by
        intro v
        rw [iterate_add_apply,(two_bridge (x v)).1,lhit],
      contactY:=by
        intro v
        rw [iterate_add_apply,(two_bridge (x v)).2.2.1,uhit],
      countX:=by
        intro v
        rw [Nat.add_comm k 2,shortcutOddCount_iterate_add,
          (two_bridge (x v)).1,(two_bridge (x v)).2.1,lc]
        omega,
      countY:=by
        intro v
        rw [Nat.add_comm k 2,shortcutOddCount_iterate_add,
          (two_bridge (x v)).2.2.1,(two_bridge (x v)).2.2.2,uc]
        omega }
  refine ⟨P,by intro v;rfl,?_⟩
  intro v
  have hb := bal v
  have hhead' := hhead v
  change c0+31*M≤(2:ℕ)^(a (t v)+k) at hhead'
  have hM : 0<M := by unfold M;positivity
  have hx30 : 30≤x v := by
    by_contra! bad
    have hlt := Nat.mul_lt_mul_of_pos_left (by omega : x v+1<31) hM
    omega
  have hz : x v-30+30=x v := Nat.sub_add_cancel hx30
  have eq : M*(x v-30)+(c0+31*M)=(2:ℕ)^(a (t v)+k) := by
    have e := congrArg (fun n : ℕ=> M*n) hz
    nlinarith only [e,hb]
  have hd : 256∣(2:ℕ)^(a (t v)+k) := by
    rw [show a (t v)+k=8+(a (t v)+k-8) by unfold a;omega,pow_add]
    exact ⟨2^(a (t v)+k-8),rfl⟩
  rw [←eq] at hd
  change 256∣c0+31*M at hmod
  have hmul : 256∣M*(x v-30) := by
    simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hd hmod
  have hcop : Nat.Coprime 256 M := ((by decide : Nat.Coprime 256 3).pow_right _)
  have residue := Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hmul)
  change (4*x v)%1024=120
  omega

/-- Any equal-count compatible seed whose coarse mod-nine phase
is known has a sufficient-tail balanced initializer: the initial
modulus is 3^(p-2), not an arbitrary deeper precision. -/
theorem seed_cofinal_mod1024 (L U : List Bool) (k A p s : ℕ) (hs : s<9)
    (hc : Compatible L U k A) (hl : L.count true=p) (hu : U.count true=p)
    (hp : 4≤p) (hroom : 3*3^p≤4*(12*2^k+A))
    (hmod : 256∣12*2^k+A+31*3^p)
    (coarse : (2:ℕ)^(a s+k) ≡ 12*2^k+A [MOD 81]) :
    ∃ r : ℕ, r%9=s ∧
      ∃ P : Phase (p-2) (k+2) (fun v=>B (r+3^(p-2)*v))
        (fun v=>9*B (r+3^(p-2)*v)-1),
        (∀ v, P.y v=P.x v+3) ∧ (∀ v, P.x v%1024=120) := by
  have hh := coarse
  change (2:ℕ)^(a s+k) ≡ 12*2^k+A [MOD 3^(2+2)] at hh
  obtain ⟨j,hj,hph⟩ := centre_phase 2 (p-4) s k A hh
  have e1 : 2+(p-4)=p-2 := by omega
  have e2 : 2+(p-4)+2=p := by omega
  rw [e2,e1] at hph
  let N := 12*2^k+A+31*3^p
  let r := s+9*j+3^(p-2)*N
  have rmod : r%9=s := by
    have hdiv : 9∣(3:ℕ)^(p-2) := by
      refine ⟨3^(p-4),?_⟩
      change 3^(p-2)=3^2*3^(p-4)
      rw [←pow_add,show 2+(p-4)=p-2 by omega]
    have hzero := Nat.mod_eq_zero_of_dvd hdiv
    dsimp [r]
    rw [Nat.add_mod,Nat.mul_mod (3^(p-2)) N 9,hzero,zero_mul,Nat.zero_mod,
      add_zero,Nat.mod_mod]
    omega
  refine ⟨r,rmod,seed_from_phase_mod1024 L U k A p r hc hl hu hp hroom hmod ?_ ?_⟩
  · intro v
    have h := hph (N+v)
    have e : s+3^2*j+3^(p-2)*(N+v)=r+3^(p-2)*v := by unfold r;norm_num;ring
    rw [e] at h
    exact h
  · intro v
    have hN : N≤r+3^(p-2)*v := by
      have h1 : 1≤(3:ℕ)^(p-2) := Nat.succ_le_of_lt (by positivity)
      have h2:=Nat.mul_le_mul_right N h1
      dsimp [r]
      omega
    have e := two_pow_head (a (r+3^(p-2)*v)+k)
    have ha : r+3^(p-2)*v≤a (r+3^(p-2)*v)+k+1 := by unfold a;omega
    exact hN.trans (ha.trans e)

theorem bounded_equal_seed_mod256 (s : ℕ) (hs : s<9) :
    ∃ L U : List Bool, ∃ k A p : ℕ, 18≤k ∧ k≤28 ∧ 8≤p ∧ p≤12 ∧
      2*p≤k ∧ 0<A ∧ Compatible L U k A ∧
      L.count true=p ∧ U.count true=p ∧ 3*3^p≤4*(12*2^k+A) ∧ 256∣12*2^k+A+31*3^p ∧
      (2:ℕ)^(a s+k) ≡ 12*2^k+A [MOD 81] := by
  obtain ⟨h,o,r,x,hlo,hhi,olo,ohi,hoc,atom,phase⟩ := bounded_atoms s hs
  let L := DirectJointCentreNow.lower
  let U := DirectJointCentreNow.upper
  have c : Compatible L U 8 49 := by unfold Compatible; decide +kernel
  obtain ⟨A',hA',c',balance⟩ := packet_action atom c (by decide : 0<49)
  have ph : x+12 ≡ 2^(a s) [MOD 81] := by
    change (x+12)%81=(2:ℕ)^(812+66*s)%81
    exact phase
  have cl : L.count true=4 := by decide +kernel
  have cu : U.count true=4 := by decide +kernel
  have al := (actualWord_identity h r).2.1
  have au := (actualWord_identity h (9*r-1)).2.1
  rw [atom.clo] at al
  rw [atom.chi] at au
  have h3 : (3:ℕ)^(4+o)≤3^12 :=
    Nat.pow_le_pow_right (by decide : 1≤(3:ℕ)) (by omega)
  have h2 : (2:ℕ)^18≤2^(8+h) :=
    Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (by omega)
  have hroom : 3*3^(4+o)≤4*(12*2^(8+h)+A') := by
    norm_num at h3 h2
    omega
  refine ⟨L++actualWord h r,U++actualWord h (9*r-1),8+h,A',4+o,
    by omega,by omega,by omega,by omega,by omega,hA',c',?_,?_,hroom,?_,
    packet_phase atom c c' olo ph⟩
  · rw [List.count_append,cl,al]
  · rw [List.count_append,cu,au]

  · have bal : (12*2^(8+h)+A'+31*3^(4+o))+256*3^o*r=
          256*(12*2^h+10*3^o+2^h*x) := by
      rw [pow_add (2:ℕ) 8 h,pow_add (3:ℕ) 4 o]
      norm_num at balance ⊢
      nlinarith only [balance]
    have hsum : 256∣(12*2^(8+h)+A'+31*3^(4+o))+256*3^o*r :=
      ⟨_,bal⟩
    have hd : 256∣256*3^o*r := ⟨3^o*r,by ring⟩
    simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hsum hd

/-- Each of the nine frozen equal seed families has x=120 mod1024
on the entire selected actual grade progression. -/
theorem original_fixed_prefix_seed (s : ℕ) (hs : s<9) :
    ∃ p k r : ℕ, 8≤p ∧ p≤12 ∧ 18≤k ∧ k≤28 ∧ r%9=s ∧
      ∃ P : Phase (p-2) (k+2) (fun v=>B (r+3^(p-2)*v))
        (fun v=>9*B (r+3^(p-2)*v)-1),
      (∀ v, P.y v=P.x v+3) ∧ (∀ v, P.x v%1024=120) := by
  obtain ⟨L,U,k,A,p,hk,hk',hp,hp',_,_,hc,hl,hu,hr,hm,coarse⟩ :=
    bounded_equal_seed_mod256 s hs
  obtain ⟨r,hr',P,hP,hmod⟩ := seed_cofinal_mod1024 L U k A p s hs hc hl hu (by omega) hr hm coarse
  exact ⟨p,k,r,hp,hp',hk,hk',hr',P,hP,hmod⟩

/-- The first ten physical ticks on both arms, including their exact
parity words and odd counts. The residue is universal on these nine
seed phases; no physical grade evaluation appears in the proof. -/
theorem ten_prefix (z : ℕ) :
    let x := 1024*z+120
    let y := x+3
    actualWord 10 x=[false,false,false,true,true,true,true,false,false,false] ∧
    actualWord 10 y=[true,true,false,true,true,false,true,false,false,true] ∧
    shortcutStep^[10] x=81*z+10 ∧ shortcutStep^[10] y=729*z+89 ∧
    shortcutOddCount 10 x=4 ∧ shortcutOddCount 10 y=6 := by
  let L : List Bool := [false,false,false,true,true,true,true,false,false,false]
  let U : List Bool := [true,true,false,true,true,false,true,false,false,true]
  let x := 1024*z+120
  let y := x+3
  have low : 3^L.count true*x+S L=2^L.length*(81*z+10) := by
    change 81*(1024*z+120)+520=1024*(81*z+10)
    ring
  have high : 3^U.count true*y+S U=2^U.length*(729*z+89) := by
    change 729*(1024*z+120+3)+1469=1024*(729*z+89)
    ring
  exact ⟨exact_word low,exact_word high,shortcutIterate_of_prescribedWord low,
    shortcutIterate_of_prescribedWord high,prescribed_count low,prescribed_count high⟩

#print axioms seed_from_phase_mod1024
#print axioms seed_cofinal_mod1024
#print axioms bounded_equal_seed_mod256
#print axioms original_fixed_prefix_seed
#print axioms ten_prefix
end CollatzConjecture.WeightedCentreFixedPrefixSeedNow
