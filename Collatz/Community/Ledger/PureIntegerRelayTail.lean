import Collatz.Community.Ledger.PureQuarterCrossedGate

namespace CollatzConjecture.PureIntegerRelayTail
open Function TriplingNineStackedThree
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem affine (h a d r s : ℕ)
    (base : shortcutStep^[h] a = r) (slope : 3^shortcutOddCount h a*d = s)
    (n : ℕ) : shortcutStep^[h] (a+2^h*(d*n)) = r+s*n := by
  rw [shortcutIterate_add_two_pow_mul, base, ← mul_assoc, slope]

private theorem sameLabel {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h j a b : ℕ} (meet : shortcutStep^[h] a = shortcutStep^[j] b) : P a ↔ P b := by
  have path (r x : ℕ) : P x ↔ P (shortcutStep^[r] x) := by
    induction r with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  have p := path h a
  rw [meet] at p
  exact p.trans (path j b).symm

private theorem price314 (x : ℕ) (row : x%288=82)
    (phase : (x/288)%4≠3) (lo : ¬2^22 ∣ 46+162*(x/288))
    (hi : 8 ∣ 46+162*(x/288)) : EvenCoverActualParent.W x=243000*x := by
  have bot : Bottom x := Or.inr (Or.inr row)
  have ext : ThreeExtendedSkipRank.W x=243*x := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨bad,_⟩|⟨_,d⟩)
      · exact off bot
      · omega
      · omega
      · exact lo d),ite_eq_right (by rintro ⟨_,_,bad⟩; exact bad hi)]
    have ix : x=82+288*(x/288) := by omega
    have pr := residueRank_314 (x/288)
    rw [ite_eq_right phase, ←ix] at pr
    exact pr
  unfold EvenCoverActualParent.W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩; omega)]
  split <;> rw [ext] <;> ring

private theorem mod6 (e : ℕ) : (2:ℕ)^e %9=2^(e%6)%9 := by
  have h : (2:ℕ)^6 ≡ 1 [MOD 9] := by decide
  have hm := h.pow (e/6)
  have ee : e=e%6+6*(e/6) := by omega
  have z : (2:ℕ)^e ≡ 2^(e%6) [MOD 9] := by
    conv_lhs => rw [ee,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using hm.mul_left (2^(e%6))
  exact z

def a (t : ℕ) := 812+66*t
def B (t : ℕ) := 2^a t-12
def L (t n : ℕ) := 2^(a t-n)-1

private theorem power_split {y z : ℕ} (h : z≤y) :
    (2:ℕ)^y=2^z*2^(y-z) := by rw [←pow_add,Nat.add_sub_of_le h]

theorem parent_fee (t : ℕ) : EvenCoverActualParent.W (B t)=81000*B t := by
  let w := (2:ℕ)^(a t-64)
  have hw : w%9=7 := by
    unfold w
    rw [mod6,show (a t-64)%6=4 by unfold a;omega]
    decide
  have he : w=7+9*(w/9) := by omega
  have hA : (2:ℕ)^a t=2^64*w := power_split (by unfold a;omega)
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal B
  rw [hA,he]
  left; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem budget (t n f K D : ℕ) (h : n≤a t)
    (hb : 4*f*K≤3*81000*2^n) :
    f*(K*2^(a t-n)-D)<81000*B t := by
  have hA : (2:ℕ)^a t=2^n*2^(a t-n) := power_split h
  have hm := Nat.mul_le_mul_right (2^(a t-n)) hb
  have hz : 4*(f*(K*2^(a t-n)-D))≤3*81000*2^a t := calc
    _ ≤ 4*(f*(K*2^(a t-n))) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left f (Nat.sub_le _ _))
    _ = (4*f*K)*2^(a t-n) := by ring
    _ ≤ (3*81000*2^n)*2^(a t-n) := hm
    _ = _ := by rw [hA]; ring
  have hp : 64≤(2:ℕ)^a t := by
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold a;omega : 6≤a t)
  unfold B
  omega

private theorem gate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t n C f K D cl pl cu pu : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t))
    (hn : n≤a t) (hb : 4*f*K≤3*81000*2^n)
    (shape : C=K*2^(a t-n)-D)
    (pos : 0<C) (unit : C%9=1) (fee : EvenCoverActualParent.W C=f*C)
    (lo : shortcutStep^[cl] C=shortcutStep^[pl] (L t n))
    (hi : shortcutStep^[cu] (9*C-1)=shortcutStep^[pu] (L t (n+7))) :
    P (L t n) ↔ P (L t (n+7)) := by
  have cash : EvenCoverActualParent.W C<EvenCoverActualParent.W (B t) := by
    rw [fee,parent_fee,shape]
    exact budget t n f K D hn hb
  exact (sameLabel inv lo).symm.trans ((below C pos unit cash).trans (sameLabel inv hi))

private def C0 (v : ℕ) := 604462909807314587352763+1360041547066457821544448*v
private theorem atom0 (v : ℕ) :
    0<C0 v ∧ C0 v%9=1 ∧ EvenCoverActualParent.W (C0 v)=81000*C0 v ∧
    shortcutStep^[21] (C0 v)=shortcutStep^[8] (2^64*(4+9*v)-1) ∧
    shortcutStep^[40] (9*C0 v-1)=shortcutStep^[20] (2^57*(4+9*v)-1) := by
  have a0 := affine 21 604462909807314587352763 648518346341351424 1891079497931380752383 4254928870345606692864 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 8 73786976294838206463 648518346341351424 1891079497931380752383 4254928870345606692864 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 40 5440166188265831286174866 11132555231232 1916879996223737561087 4312979991503409512448 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 20 576460752303423487 1236950581248 1916879996223737561087 4312979991503409512448 (by decide +kernel) (by decide +kernel) v
  have e0 : C0 v=604462909807314587352763+2^21*(648518346341351424*v) := by unfold C0; omega
  have e1 : 2^64*(4+9*v)-1=73786976294838206463+2^8*(648518346341351424*v) := by omega
  have e2 : 9*C0 v-1=5440166188265831286174866+2^40*(11132555231232*v) := by unfold C0; omega
  have e3 : 2^57*(4+9*v)-1=576460752303423487+2^20*(1236950581248*v) := by omega
  refine ⟨by unfold C0; omega,by unfold C0; omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C0
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private def C1 (v : ℕ) := 116056878683004400771790155+130563988518379950868267008*v
private theorem atom1 (v : ℕ) :
    0<C1 v ∧ C1 v%9=1 ∧ EvenCoverActualParent.W (C1 v)=81000*C1 v ∧
    shortcutStep^[32] (C1 v)=shortcutStep^[14] (2^64*(8+9*v)-1) ∧
    shortcutStep^[51] (9*C1 v-1)=shortcutStep^[26] (2^57*(8+9*v)-1) := by
  have a0 := affine 32 116056878683004400771790155 30399297484750848 43081154812249267765247 48466299163780426235904 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 14 147573952589676412927 10133099161583616 43081154812249267765247 48466299163780426235904 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 51 1044511908147039606946111394 521838526464 43668922413972021313535 49127537715718523977728 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 26 1152921504606846975 19327352832 43668922413972021313535 49127537715718523977728 (by decide +kernel) (by decide +kernel) v
  have e0 : C1 v=116056878683004400771790155+2^32*(30399297484750848*v) := by unfold C1; omega
  have e1 : 2^64*(8+9*v)-1=147573952589676412927+2^14*(10133099161583616*v) := by omega
  have e2 : 9*C1 v-1=1044511908147039606946111394+2^51*(521838526464*v) := by unfold C1; omega
  have e3 : 2^57*(8+9*v)-1=1152921504606846975+2^26*(19327352832*v) := by omega
  refine ⟨by unfold C1; omega,by unfold C1; omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C1
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private def C2 (v : ℕ) := 25387442211907212668828155+32640997129594987717066752*v
private theorem atom2 (v : ℕ) :
    0<C2 v ∧ C2 v%9=1 ∧ EvenCoverActualParent.W (C2 v)=81000*C2 v ∧
    shortcutStep^[28] (C2 v)=shortcutStep^[12] (2^64*(7+9*v)-1) ∧
    shortcutStep^[47] (9*C2 v-1)=shortcutStep^[24] (2^57*(7+9*v)-1) := by
  have a0 := affine 28 25387442211907212668828155 121597189939003392 16753782426985826353151 21540577406124633882624 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 12 129127208515966861311 40532396646334464 16753782426985826353151 21540577406124633882624 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 47 228486979907164914019453394 2087354105856 16982358716544674955263 21834461206986010656768 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 24 1008806316530991103 77309411328 16982358716544674955263 21834461206986010656768 (by decide +kernel) (by decide +kernel) v
  have e0 : C2 v=25387442211907212668828155+2^28*(121597189939003392*v) := by unfold C2; omega
  have e1 : 2^64*(7+9*v)-1=129127208515966861311+2^12*(40532396646334464*v) := by omega
  have e2 : 9*C2 v-1=228486979907164914019453394+2^47*(2087354105856*v) := by unfold C2; omega
  have e3 : 2^57*(7+9*v)-1=1008806316530991103+2^24*(77309411328*v) := by omega
  refine ⟨by unfold C2; omega,by unfold C2; omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C2
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private def C3 (v : ℕ) := 72535549176877750482367819+130563988518379950868267008*v
private theorem atom3 (v : ℕ) :
    0<C3 v ∧ C3 v%9=1 ∧ EvenCoverActualParent.W (C3 v)=81000*C3 v ∧
    shortcutStep^[32] (C3 v)=shortcutStep^[14] (2^64*(5+9*v)-1) ∧
    shortcutStep^[51] (9*C3 v-1)=shortcutStep^[26] (2^57*(5+9*v)-1) := by
  have a0 := affine 32 72535549176877750482367819 30399297484750848 26925721757655792353279 48466299163780426235904 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 14 92233720368547758079 10133099161583616 26925721757655792353279 48466299163780426235904 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 51 652819942591899754341310370 521838526464 27293076508732513320959 49127537715718523977728 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 26 720575940379279359 19327352832 27293076508732513320959 49127537715718523977728 (by decide +kernel) (by decide +kernel) v
  have e0 : C3 v=72535549176877750482367819+2^32*(30399297484750848*v) := by unfold C3; omega
  have e1 : 2^64*(5+9*v)-1=92233720368547758079+2^14*(10133099161583616*v) := by omega
  have e2 : 9*C3 v-1=652819942591899754341310370+2^51*(521838526464*v) := by unfold C3; omega
  have e3 : 2^57*(5+9*v)-1=720575940379279359+2^26*(19327352832*v) := by omega
  refine ⟨by unfold C3; omega,by unfold C3; omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C3
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private def C4 (v : ℕ) := 3626777458843887524116987+32640997129594987717066752*v
private theorem atom4 (v : ℕ) :
    0<C4 v ∧ C4 v%9=1 ∧ EvenCoverActualParent.W (C4 v)=81000*C4 v ∧
    shortcutStep^[28] (C4 v)=shortcutStep^[12] (2^64*(1+9*v)-1) ∧
    shortcutStep^[47] (9*C4 v-1)=shortcutStep^[24] (2^57*(1+9*v)-1) := by
  have a0 := affine 28 3626777458843887524116987 121597189939003392 2393397489569403764735 21540577406124633882624 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 12 18446744073709551615 40532396646334464 2393397489569403764735 21540577406124633882624 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 47 32640997129594987717052882 2087354105856 2426051245220667850751 21834461206986010656768 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 24 144115188075855871 77309411328 2426051245220667850751 21834461206986010656768 (by decide +kernel) (by decide +kernel) v
  have e0 : C4 v=3626777458843887524116987+2^28*(121597189939003392*v) := by unfold C4; omega
  have e1 : 2^64*(1+9*v)-1=18446744073709551615+2^12*(40532396646334464*v) := by omega
  have e2 : 9*C4 v-1=32640997129594987717052882+2^47*(2087354105856*v) := by unfold C4; omega
  have e3 : 2^57*(1+9*v)-1=144115188075855871+2^24*(77309411328*v) := by omega
  refine ⟨by unfold C4; omega,by unfold C4; omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C4
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private def C5 (v : ℕ) := 37778931862957161709426+170005193383307227693056*v
private theorem atom5 (v : ℕ) :
    0<C5 v ∧ C5 v%9=1 ∧ EvenCoverActualParent.W (C5 v)=243000*C5 v ∧
    shortcutStep^[15] (C5 v)=shortcutStep^[5] (2^64*(2+9*v)-1) ∧
    shortcutStep^[34] (9*C5 v-1)=shortcutStep^[17] (2^57*(2+9*v)-1) := by
  have a0 := affine 15 37778931862957161709426 5188146770730811392 280159925619463815167 1260719665287587168256 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 5 36893488147419103231 5188146770730811392 280159925619463815167 1260719665287587168256 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 34 340010386766614455384833 89060441849856 283982221662775934975 1277919997482491707392 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 17 288230376151711743 9895604649984 283982221662775934975 1277919997482491707392 (by decide +kernel) (by decide +kernel) v
  have e0 : C5 v=37778931862957161709426+2^15*(5188146770730811392*v) := by unfold C5; omega
  have e1 : 2^64*(2+9*v)-1=36893488147419103231+2^5*(5188146770730811392*v) := by omega
  have e2 : 9*C5 v-1=340010386766614455384833+2^34*(89060441849856*v) := by unfold C5; omega
  have e3 : 2^57*(2+9*v)-1=288230376151711743+2^17*(9895604649984*v) := by omega
  refine ⟨by unfold C5; omega,by unfold C5; omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply price314
  · unfold C5; omega
  · unfold C5; omega
  · unfold C5
    rintro ⟨q,hq⟩
    norm_num at hq
    omega
  · unfold C5
    refine ⟨(46+162*((37778931862957161709426+170005193383307227693056*v)/288))/8,?_⟩
    omega

/-- The same-rank integer relay, including the three earlier starting deficits. -/
theorem step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t n : ℕ) (hn : n≤100) (start : 20≤n ∨ n=14 ∨ n=15 ∨ n=18)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (L t n) ↔ P (L t (n+7)) := by
  have bound : n+64≤a t := by unfold a; omega
  let w := (2:ℕ)^(a t-n-64)
  have hA : (2:ℕ)^(a t-n)=2^64*w := power_split (by omega)
  have hJ : (2:ℕ)^(a t-(n+7))=2^57*w := by
    unfold w
    rw [←pow_add]
    congr 1
    omega
  have phase : (a t-n)%6=0 ∨ (a t-n)%6=1 ∨ (a t-n)%6=2 ∨
      (a t-n)%6=3 ∨ (a t-n)%6=4 ∨ (a t-n)%6=5 := by omega
  rcases phase with ph|ph|ph|ph|ph|ph
  · have hr : w%9=4 := by
      unfold w
      rw [mod6,show (a t-n-64)%6=2 by omega]
      decide
    let v := w/9
    have hw : w=4+9*v := by unfold v;omega
    have hbudget : 4*81000*8192≤3*81000*2^n := by
      have ht : 14≤n := by unfold a at ph; omega
      exact (by decide : 4*81000*8192≤3*81000*2^14).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht))
    have shape : C0 v=8192*2^(a t-n)-325 := by
      rw [hA,hw]; unfold C0; omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom0 v
    apply gate inv t n (C0 v) 81000 8192 325 21 8 40 20 below (by omega) hbudget shape pos unit fee
    · unfold L; rw [hA,hw]; exact lo
    · unfold L; rw [hJ,hw]; exact hi
  · have hr : w%9=8 := by
      unfold w
      rw [mod6,show (a t-n-64)%6=3 by omega]
      decide
    let v := w/9
    have hw : w=8+9*v := by unfold v;omega
    have hbudget : 4*81000*786432≤3*81000*2^n := by
      have ht : 20≤n := by unfold a at ph; omega
      exact (by decide : 4*81000*786432≤3*81000*2^20).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht))
    have shape : C1 v=786432*2^(a t-n)-2741 := by
      rw [hA,hw]; unfold C1; omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom1 v
    apply gate inv t n (C1 v) 81000 786432 2741 32 14 51 26 below (by omega) hbudget shape pos unit fee
    · unfold L; rw [hA,hw]; exact lo
    · unfold L; rw [hJ,hw]; exact hi
  · have hr : w%9=7 := by
      unfold w
      rw [mod6,show (a t-n-64)%6=4 by omega]
      decide
    let v := w/9
    have hw : w=7+9*v := by unfold v;omega
    have hbudget : 4*81000*196608≤3*81000*2^n := by
      have ht : 18≤n := by unfold a at ph; omega
      exact (by decide : 4*81000*196608≤3*81000*2^18).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht))
    have shape : C2 v=196608*2^(a t-n)-1541 := by
      rw [hA,hw]; unfold C2; omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom2 v
    apply gate inv t n (C2 v) 81000 196608 1541 28 12 47 24 below (by omega) hbudget shape pos unit fee
    · unfold L; rw [hA,hw]; exact lo
    · unfold L; rw [hJ,hw]; exact hi
  · have hr : w%9=5 := by
      unfold w
      rw [mod6,show (a t-n-64)%6=5 by omega]
      decide
    let v := w/9
    have hw : w=5+9*v := by unfold v;omega
    have hbudget : 4*81000*786432≤3*81000*2^n := by
      have ht : 20≤n := by unfold a at ph; omega
      exact (by decide : 4*81000*786432≤3*81000*2^20).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht))
    have shape : C3 v=786432*2^(a t-n)-2741 := by
      rw [hA,hw]; unfold C3; omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom3 v
    apply gate inv t n (C3 v) 81000 786432 2741 32 14 51 26 below (by omega) hbudget shape pos unit fee
    · unfold L; rw [hA,hw]; exact lo
    · unfold L; rw [hJ,hw]; exact hi
  · have hr : w%9=1 := by
      unfold w
      rw [mod6,show (a t-n-64)%6=0 by omega]
      decide
    let v := w/9
    have hw : w=1+9*v := by unfold v;omega
    have hbudget : 4*81000*196608≤3*81000*2^n := by
      have ht : 18≤n := by unfold a at ph; omega
      exact (by decide : 4*81000*196608≤3*81000*2^18).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht))
    have shape : C4 v=196608*2^(a t-n)-1541 := by
      rw [hA,hw]; unfold C4; omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom4 v
    apply gate inv t n (C4 v) 81000 196608 1541 28 12 47 24 below (by omega) hbudget shape pos unit fee
    · unfold L; rw [hA,hw]; exact lo
    · unfold L; rw [hJ,hw]; exact hi
  · have hr : w%9=2 := by
      unfold w
      rw [mod6,show (a t-n-64)%6=1 by omega]
      decide
    let v := w/9
    have hw : w=2+9*v := by unfold v;omega
    have hbudget : 4*243000*1024≤3*81000*2^n := by
      have ht : 12≤n := by unfold a at ph; omega
      exact (by decide : 4*243000*1024≤3*81000*2^12).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht))
    have shape : C5 v=1024*2^(a t-n)-142 := by
      rw [hA,hw]; unfold C5; omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom5 v
    apply gate inv t n (C5 v) 243000 1024 142 15 5 34 17 below (by omega) hbudget shape pos unit fee
    · unfold L; rw [hA,hw]; exact lo
    · unfold L; rw [hJ,hw]; exact hi


private theorem terminal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t n : ℕ) (hn : 101≤n) (hm : n≤107)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (L t n) ↔ P 1 := by
  have hb : 4*EvenCoverActualParent.cost*1≤3*81000*2^n := by
    exact (by decide +kernel : 4*EvenCoverActualParent.cost*1≤3*81000*2^101).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn))
  have hpp : 2<=(2:ℕ)^(a t-n) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold a;omega : 1≤a t-n)
  apply EvenCoverActualParent.small_label inv below (by unfold L; omega)
  rw [parent_fee]
  have h := budget t n EvenCoverActualParent.cost 1 1 (by unfold a;omega) hb
  simpa only [one_mul,L] using h.le

/-- All grades: any label in the established integer-tail interval or the three
earlier entries reaches 1 under the original matching Below. -/
theorem tail {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t n : ℕ) (hn : n≤107) (start : 20≤n ∨ n=14 ∨ n=15 ∨ n=18)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (L t n) ↔ P 1 := by
  have main (m : ℕ) : ∀ j : ℕ, 107-j=m → j≤107 →
      (20≤j ∨ j=14 ∨ j=15 ∨ j=18) → (P (L t j) ↔ P 1) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hj cap st
      by_cases stop : 101≤j
      · exact terminal inv t j stop cap below
      · exact (step inv t j (by omega) st below).trans
          (ih (107-(j+7)) (by omega) (j+7) rfl (by omega) (Or.inl (by omega)))
  exact main (107-n) n rfl hn start

#print axioms parent_fee
#print axioms step
#print axioms tail
end CollatzConjecture.PureIntegerRelayTail
