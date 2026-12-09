import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.GapTwoDyadicAdaptive

namespace CollatzConjecture.ClockTwo4510SignedReturn55
open Function
set_option maxHeartbeats 1500000

private theorem atClock {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h n : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem physical (t : ℕ) :
    let B := 4510+1179648*t
    let C := 226+59049*t
    shortcutStep^[17] B=27*C-1 ∧ shortcutStep^[17] (9*B-1)=C := by
  dsimp only
  constructor
  · rw [show 4510+1179648*t=4510+2^17*(9*t) by ring,shortcutIterate_add_pow,
      show shortcutStep^[17] 4510=6101 by decide,show shortcutSlope 17 4510=177147 by decide]
    omega
  · rw [show 9*(4510+1179648*t)-1=40589+2^17*(81*t) by omega,shortcutIterate_add_pow,
      show shortcutStep^[17] 40589=226 by decide,show shortcutSlope 17 40589=729 by decide]
    omega

private theorem liftWord (a h s p b j : ℕ)
    (v : shortcutStep^[h] a=b) (m : shortcutSlope h a=p) :
    shortcutStep^[h] (a+2^h*(s*j))=b+p*s*j := by
  rw [shortcutIterate_add_pow,v,m,Nat.mul_assoc]

private theorem returnBlock (j : ℕ) :
    let w := 195+256*j
    let u := 27+36*j
    u<w ∧ 64*(55*u+27)=9*(55*w+27) ∧
    shortcutStep^[5] w=2*u+1 ∧ shortcutStep^[9] (2*w+1)=shortcutStep^[2] u := by
  dsimp only
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [show 195+256*j=195+2^5*(8*j) by ring,liftWord 195 5 8 9 55 j (by decide) (by decide)]
    omega
  · rw [show 2*(195+256*j)+1=391+2^9*(1*j) by ring,
      liftWord 391 9 1 81 62 j (by decide) (by decide),
      show 27+36*j=27+2^2*(9*j) by ring,liftWord 27 2 9 9 62 j (by decide) (by decide)]

private def aligned (w n : ℕ) : Prop :=
  shortcutStep^[n] w=shortcutStep^[n+1] (2*w+1)

private theorem undoblock (j n : ℕ) : aligned (195+256*j) (n+8) ↔ aligned (27+36*j) (n+2) := by
  let w := 195+256*j
  let u := 27+36*j
  obtain ⟨_,_,a,b⟩ := returnBlock j
  change shortcutStep^[5] w=2*u+1 at a
  change shortcutStep^[9] (2*w+1)=shortcutStep^[2] u at b
  have left : shortcutStep^[n+8] w=shortcutStep^[n+2+1] (2*u+1) := by
    calc
      _ = shortcutStep^[n+2+1] (shortcutStep^[5] w) := by
        rw [← iterate_add_apply]
      _ = _ := by rw [a]
  have right : shortcutStep^[n+8+1] (2*w+1)=shortcutStep^[n+2] u := by
    calc
      _ = shortcutStep^[n] (shortcutStep^[9] (2*w+1)) := by rw [← iterate_add_apply]
      _ = shortcutStep^[n] (shortcutStep^[2] u) := by rw [b]
      _ = _ := (iterate_add_apply ..).symm
  change (shortcutStep^[n+8] w = shortcutStep^[n+8+1] (2*w+1)) ↔ _
  rw [left,right]; exact eq_comm

/-- Transport all aligned-clock tests after k returns. The smaller state is unique
by the displayed linear identity. No comparison hypothesis occurs. -/
theorem clockTwo4510Signed55TransportAcrossReturns (k w l : ℕ)
    (shape : 55*w+27=64^k*(4*l)) :
    ∃ u ≤ w, 55*u+27=9^k*(4*l) ∧
    ∀ n, (shortcutStep^[6*k+n+2] w=shortcutStep^[6*k+n+2+1] (2*w+1)) ↔
      (shortcutStep^[n+2] u=shortcutStep^[n+2+1] (2*u+1)) := by
  induction k generalizing w l with
  | zero => exact ⟨w,le_rfl,by simpa using shape,fun _ => by simp⟩
  | succ k ih =>
    have hs : 55*w+27=256*(64^k*l) := by rw [shape,pow_succ]; ring
    let j := w/256
    have rep : w=195+256*j := by dsimp [j]; omega
    obtain ⟨sm,sc,_,_⟩ := returnBlock j
    have step : 55*(27+36*j)+27=64^k*(4*(9*l)) := by
      have h : 9*(55*(195+256*j)+27)=64*(64^k*(4*(9*l))) := by rw [← rep,shape,pow_succ]; ring
      omega
    obtain ⟨u,ule,ut,meet⟩ := ih _ _ step
    refine ⟨u,ule.trans (rep ▸ sm.le),?_,?_⟩
    · rw [ut,pow_succ]; ring
    · intro n
      change aligned w (6*(k+1)+n+2) ↔ aligned u (n+2)
      rw [rep,show 6*(k+1)+n+2=6*k+n+8 by omega,undoblock]; exact meet n

private theorem endClocks (j : ℕ) : aligned (11+16*j) 4 ∧ ¬aligned (11+16*j) 3 := by
  constructor
  · change shortcutStep^[4] (11+16*j)=shortcutStep^[5] (2*(11+16*j)+1)
    rw [show 2*(11+16*j)+1=23+2^5*(1*j) by ring,show 11+16*j=11+2^4*(1*j) by ring,
      liftWord 11 4 1 27 20 j (by decide) (by decide),liftWord 23 5 1 27 20 j (by decide) (by decide)]
  · change shortcutStep^[3] (11+16*j)≠shortcutStep^[4] (2*(11+16*j)+1)
    rw [show 2*(11+16*j)+1=23+2^4*(2*j) by ring,show 11+16*j=11+2^3*(2*j) by ring,
      liftWord 11 3 2 9 13 j (by decide) (by decide),liftWord 23 4 2 27 40 j (by decide) (by decide)]
    omega

theorem clockTwo4510Signed55ExactCofactorClock (k w m : ℕ)
    (shape : 55*w+27=64^k*(8+16*m)) :
    shortcutStep^[6*k+4] w=shortcutStep^[6*k+5] (2*w+1) ∧
    shortcutStep^[6*k+3] w≠shortcutStep^[6*k+4] (2*w+1) := by
  obtain ⟨u,_,val,tests⟩ := clockTwo4510Signed55TransportAcrossReturns k w (2+4*m)
    (by rw [shape]; ring)
  have p : 9^k%2=1 := by simp [Nat.pow_mod]
  have hv : 55*u+27=8+16*((9^k/2)+9^k*m) := by
    calc
      _ = 8*9^k+16*(9^k*m) := by rw [val]; ring
      _ = _ := by omega
  have rep : u=11+16*(u/16) := by omega
  have term := endClocks (u/16)
  rw [← rep] at term
  exact ⟨(tests 2).mpr term.1, fun eq => term.2 ((tests 1).mp eq)⟩

private theorem liftModNe {n m k a : ℕ} (dv : k ∣ m) (bad : n%k≠a%k) : n%m≠a := by
  intro eq
  exact bad ((Nat.mod_mod_of_dvd n dv).symm.trans (congrArg (fun x => x%k) eq))

private theorem fourPrice {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {C : ℕ} (hc : C%8=4) (ht : C%729=226) : W C ≤ C := by
  have n7 : C%8 ≠ 7 := by rw [hc]; decide
  have n0 : C%8 ≠ 0 := by rw [hc]; decide
  have n1 : C%8 ≠ 1 := by rw [hc]; decide
  have p1 : C%729 ≠ 1 := by rw [ht]; decide
  have pm : C%729 ≠ 712 := by rw [ht]; decide
  have h4 : C%4≠1 := by
    rw [← Nat.mod_mod_of_dvd C (by decide : 4 ∣ 8)]
    rw [hc]; decide
  have ext : extendedTriplingWeight C=C := by
    unfold extendedTriplingWeight
    rw [if_neg (liftModNe (k:=8) (by decide) n7 : C%8192≠2031),
      if_neg (liftModNe (k:=8) (by decide) n1 : C%16≠1),
      if_neg (liftModNe (k:=729) (by decide) p1 : C%4782969≠1),
      if_neg (liftModNe (k:=729) (by decide) pm : C%4782969≠4782952),
      if_neg (liftModNe (k:=8) (by decide) n7 : C%1099511627776≠1099511627759),
      if_neg (liftModNe (k:=8) (by decide) n0 : C%1099511627776≠1099511627768),
      if_neg (liftModNe (k:=8) (by decide) n7 : C%1099511627776≠1099511627775),
      if_neg (liftModNe (k:=8) (by decide) n0 : C%1099511627776≠0),one_mul]
  exact hw.2.2 C ext (Or.inl h4) (liftModNe (k:=8) (by decide) n7)


private theorem price4 {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (s : ℕ) : W (118324+472392*s) ≤ 118324+472392*s :=
  fourPrice hw (by omega) (by omega)

private theorem shellResidue (t n : ℕ) (h : 111842+29229255*t=8*n) : t=2+8*(t/8) := by
  have eq : (2+7*t)+8*(13980+3653656*t)=8*n := by rw [← h]; ring
  have e : (2+7*t)%8=0 := by
    calc
      _ = ((2+7*t)+8*(13980+3653656*t))%8 := (Nat.add_mul_mod_self_left ..).symm
      _ = _ := by rw [eq]; simp
  clear h eq
  omega

private theorem parentRaw (t : ℕ) (h : t=2+8*(t/8)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) : W (226+59049*t) ≤ 226+59049*t := by
  have eq : 226+59049*t=118324+472392*(t/8) := by omega
  rw [eq]; exact price4 hw _

theorem clockTwo4510Signed55OriginalRankAcrossAllDepths {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (t k m : ℕ) (shell : 111842+29229255*t=64^k*(8+16*m))
    (below : TriplingAgreementBelowWith W P (4510+1179648*t)) :
    P (4510+1179648*t) ↔ P (9*(4510+1179648*t)-1) := by
  let C := 226+59049*t
  let B := 4510+1179648*t
  let w := 9*C-1
  have wc : 55*w+27=111842+29229255*t := by dsimp [w,C]; omega
  have div : 111842+29229255*t=8*(64^k*(1+2*m)) := by rw [shell]; ring
  have light : W C ≤ C := parentRaw t (shellResidue t _ div) hw
  have small : C<B := by dsimp [C,B]; omega
  have pos : 0<C := by dsimp [C]; positivity
  have mod9 : C%9=1 := by dsimp [C]; omega
  have gate := below C pos mod9
    (light.trans_lt (small.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have meet := (clockTwo4510Signed55ExactCofactorClock k w m (wc.trans shell)).1
  have lab := atClock hp (6*k+4) w
  rw [meet] at lab
  have joined := lab.trans (atClock hp (6*k+5) (2*w+1)).symm
  have step : shortcutStep (2*w+1)=27*C-1 := by
    rw [shortcutStep,ite_eq_right (by simpa only [Nat.even_iff] using (show (2*w+1)%2≠0 by omega))]
    dsimp [w,C]; omega
  have next := hp (2*w+1)
  rw [step] at next
  obtain ⟨lb,ub⟩ := physical t
  have lo := atClock hp 17 B
  have hi := atClock hp 17 (9*B-1)
  change shortcutStep^[17] B=27*C-1 at lb
  change shortcutStep^[17] (9*B-1)=C at ub
  rw [lb] at lo
  rw [ub] at hi
  exact lo.trans (next.symm.trans (joined.symm.trans (gate.symm.trans hi.symm)))

#print axioms clockTwo4510Signed55TransportAcrossReturns
#print axioms clockTwo4510Signed55ExactCofactorClock
#print axioms clockTwo4510Signed55OriginalRankAcrossAllDepths
end CollatzConjecture.ClockTwo4510SignedReturn55
