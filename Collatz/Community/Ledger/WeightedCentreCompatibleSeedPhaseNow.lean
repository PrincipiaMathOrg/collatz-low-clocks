import Collatz.Community.Ledger.WeightedCentrePhysicalPhaseRebaseNow
import Collatz.Community.Ledger.CompatibleCentrePacketActionNow

namespace CollatzConjecture.WeightedCentreCompatibleSeedPhaseNow
open Function
open WeightedCentrePhysicalPhaseRebaseNow
open PureIntegerRelayTail (a B)
open DirectGeneralCentrePairNow (Compatible centre_phase)
open DirectCentreCarryNow (centreNum shift_identity)
open PreparedDebtConstructiveNow (S actualWord actualWord_identity)
set_option maxHeartbeats 6000000

-- The literal-word proof is reused from the exact archived v179
-- WeightedCentrePhysicalSaturationNow draft, not a new word search.
/-- Strengthen the established prescribed-word replay to retain the
literal parity word. The same first-bit equation forces its parity. -/
theorem exact_word {w : List Bool} {x y : ℕ}
    (h : 3^w.count true*x+S w=2^w.length*y) :
    actualWord w.length x=w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    let A := if b then 3*x+1 else x
    have hf : 3^w.count true*A+2*S w=2*(2^w.length*y) := by
      cases b
      · rw [show (false::w).count true=w.count true by simp,List.length_cons,pow_succ' 2,mul_assoc (2:ℕ)] at h
        exact h
      · rw [show (true::w).count true=w.count true+1 by simp,List.length_cons,pow_succ 3,pow_succ' 2,mul_assoc (2:ℕ)] at h
        change 3^w.count true*3*x+(3^w.count true+2*S w)=_ at h
        change 3^w.count true*(3*x+1)+2*S w=_
        rw [show 3^w.count true*(3*x+1)+2*S w=3^w.count true*3*x+(3^w.count true+2*S w) by ring]
        exact h
    have hd : 2∣3^w.count true*A := by
      have hv : 2∣3^w.count true*A+2*S w := by rw [hf];exact dvd_mul_right _ _
      simpa using Nat.dvd_sub hv (dvd_mul_right (2:ℕ) (S w))
    have hm : A%2=0 := Nat.mod_eq_zero_of_dvd
      (((by decide : Nat.Coprime 2 3).pow_right _).dvd_of_dvd_mul_left hd)
    have hfirst : 2*shortcutStep x=A := by
      cases b
      · exact two_mul_shortcutStep_of_mod_two_eq_zero hm
      · exact two_mul_shortcutStep_of_mod_two_eq_one (by change (3*x+1)%2=0 at hm;omega)
    have ht : 3^w.count true*shortcutStep x+S w=2^w.length*y := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc
        _ = 3^w.count true*(2*shortcutStep x)+2*S w := by ring
        _ = _ := by rw [hfirst,hf]
    have hh := ih ht
    rw [List.length_cons,actualWord,hh]
    cases b
    · change x%2=0 at hm
      simp [hm]
    · change (3*x+1)%2=0 at hm
      have hodd : x%2=1 := by omega
      simp [hodd]


theorem prescribed_count {w : List Bool} {x y : ℕ}
    (h : 3^w.count true*x+S w=2^w.length*y) :
    shortcutOddCount w.length x=w.count true := by
  have hc := (actualWord_identity w.length x).2.1
  rw [exact_word h] at hc
  exact hc.symm

/-- The explicit two-EE/two-OO bridge from a compatible seed.
If its actual inputs are x,9x+8 at common odd count p, then
the new inputs are 4x,4x+3 at counts p,p+2. -/
theorem two_bridge (x : ℕ) :
    shortcutStep^[2] (4*x)=x ∧ shortcutOddCount 2 (4*x)=0 ∧
    shortcutStep^[2] (4*x+3)=9*x+8 ∧ shortcutOddCount 2 (4*x+3)=2 := by
  have h1 : shortcutStep (4*x+3)=6*x+5 := by
    rw [show 4*x+3=2*(2*x+1)+1 by ring,shortcutStep_two_mul_add_one]
    ring
  have h2 : shortcutStep (6*x+5)=9*x+8 := by
    rw [show 6*x+5=2*(3*x+2)+1 by ring,shortcutStep_two_mul_add_one]
    ring
  refine ⟨by simpa only [show (2:ℕ)^2=4 by decide] using shortcutIterate_two_pow_mul 2 x,
    by simpa only [show (2:ℕ)^2=4 by decide] using shortcutOddCount_two_pow_mul 2 x,?_,?_⟩
  · rw [show (2:ℕ)=1+1 by decide,iterate_add_apply]
    change shortcutStep (shortcutStep (4*x+3))=9*x+8
    rw [h1,h2]
  · rw [show (2:ℕ)=1+1 by decide,shortcutOddCount_succ_mod,h1,
      show (1:ℕ)=0+1 by decide,shortcutOddCount_succ_mod,h2]
    have h0 : shortcutOddCount 0 (9*x+8)=0 := rfl
    omega

private theorem two_pow_head (n : ℕ) : n+1≤(2:ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ];omega

/-- Given an exact compatible pair with equal odd count p and
the selected full phase, construct the actual balanced seed of
residual -3. Headroom is an explicit natural inequality. -/
theorem seed_from_phase (L U : List Bool) (k A p r : ℕ)
    (hc : Compatible L U k A) (hl : L.count true=p) (hu : U.count true=p)
    (hp : 4≤p) (hroom : 3*3^p≤4*(12*2^k+A))
    (hphase : ∀ v : ℕ,
      (2:ℕ)^(a (r+3^(p-2)*v)+k) ≡ 12*2^k+A [MOD 3^p])
    (hhead : ∀ v : ℕ, 12*2^k+A+2*3^p≤(2:ℕ)^(a (r+3^(p-2)*v)+k)) :
    ∃ P : Phase (p-2) (k+2) (fun v=>B (r+3^(p-2)*v))
        (fun v=>9*B (r+3^(p-2)*v)-1),
      ∀ v, P.y v=P.x v+3 := by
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
    have hh := hhead v
    change c0+2*M≤(2:ℕ)^(a (t v)+k) at hh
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
    have hh := hhead v
    change c0+2*M≤(2:ℕ)^(a (t v)+k) at hh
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
  exact ⟨P,by intro v;rfl⟩

/-- Any equal-count compatible seed whose coarse mod-nine phase
is known has a sufficient-tail balanced initializer: the initial
modulus is 3^(p-2), not an arbitrary deeper precision. -/
theorem seed_cofinal (L U : List Bool) (k A p s : ℕ) (hs : s<9)
    (hc : Compatible L U k A) (hl : L.count true=p) (hu : U.count true=p)
    (hp : 4≤p) (hroom : 3*3^p≤4*(12*2^k+A))
    (coarse : (2:ℕ)^(a s+k) ≡ 12*2^k+A [MOD 81]) :
    ∃ r : ℕ, r%9=s ∧
      ∃ P : Phase (p-2) (k+2) (fun v=>B (r+3^(p-2)*v))
        (fun v=>9*B (r+3^(p-2)*v)-1),
        ∀ v, P.y v=P.x v+3 := by
  have hh := coarse
  change (2:ℕ)^(a s+k) ≡ 12*2^k+A [MOD 3^(2+2)] at hh
  obtain ⟨j,hj,hph⟩ := centre_phase 2 (p-4) s k A hh
  have e1 : 2+(p-4)=p-2 := by omega
  have e2 : 2+(p-4)+2=p := by omega
  rw [e2,e1] at hph
  let N := 12*2^k+A+2*3^p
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
  refine ⟨r,rmod,seed_from_phase L U k A p r hc hl hu hp hroom ?_ ?_⟩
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

#print axioms prescribed_count
#print axioms two_bridge
#print axioms seed_from_phase
#print axioms seed_cofinal
end CollatzConjecture.WeightedCentreCompatibleSeedPhaseNow
