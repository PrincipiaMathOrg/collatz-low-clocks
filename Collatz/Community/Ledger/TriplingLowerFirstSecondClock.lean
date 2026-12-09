import Collatz.Community.Ledger.TriplingLowerFirstMiddleGate
import Collatz.Community.Ledger.TriplingLowerFirstSignedGrade

/-! Original-budget payments at the second binary clock of the height-forty row. -/

namespace CollatzConjecture.TriplingLowerFirstSecondClock
open Function TriplingAffineRoute
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private twos avoid from Collatz.Community.Ledger.TriplingLowerFirstMiddleGate
open private physical_trit second_phase from Collatz.Community.Ledger.TriplingLowerFirstSignedGrade
open private follow walk_label from Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute

private theorem light {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    {j u : ℕ} (small : j<40) (odd : Odd u) (newPhase : (3^(j+1)*u)%4=1)
    (trit : (2^j*u)%81=19) (safe : j=0 → u%16≠15) : W (2^j*u)≤2^j*u := by
  let c:=2^j*u
  have t : c%81=19:=trit
  have zero : c%1099511627776≠0 := twos small odd
  have exclude : c%4≠1 ∧ c%1099511627776≠1099511627759 ∧ c%1099511627776≠1099511627775 ∧
      c%8192≠2031 ∧ c%262144≠194543 := by
    cases j with
    | zero =>
      have su:=safe rfl
      change (3*u)%4=1 at newPhase
      dsimp only [c,pow_zero,one_mul]
      clear * -newPhase su;omega
    | succ j =>
      have ev : c=2*(2^j*u) := by dsimp only [c];rw [pow_succ];ring
      clear * -ev;omega
  have eight : c%1099511627776≠1099511627768 := by
    by_cases hj : 4≤j
    · obtain ⟨t,et⟩:=Nat.exists_eq_add_of_le hj
      have dc : c=16*(2^t*u) := by dsimp only [c];rw [et,pow_add];ring
      clear * -dc;omega
    · rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by clear * -hj;omega) with h|h|h|h
      · dsimp only [c];rw [h];obtain ⟨t,et⟩:=odd;clear * -et;omega
      · dsimp only [c];rw [h];obtain ⟨t,et⟩:=odd;clear * -et;omega
      · dsimp only [c];rw [h];obtain ⟨t,et⟩:=odd;clear * -et;omega
      · rw [h,Nat.mul_mod] at newPhase
        have uu : u%4=1 := by norm_num at newPhase;exact newPhase
        dsimp only [c];rw [h];clear * -uu;omega
  obtain ⟨basic,b17,b1,b13,b18⟩:=exclude
  have ext : extendedTriplingWeight c=c := by
    unfold extendedTriplingWeight
    rw [ite_eq_right b13,ite_eq_right (show c%16≠1 by clear * -basic;omega),
      ite_eq_right (avoid (k:=81) (by decide) (by rw [t];decide) : c%4782969≠1),
      ite_eq_right (avoid (k:=81) (by decide) (by rw [t];decide) : c%4782969≠4782952),
      ite_eq_right b17,ite_eq_right eight,ite_eq_right b1,ite_eq_right zero,one_mul]
  exact hw.2.2 c ext (Or.inl basic) b18


private abbrev start : Form := (9907224800758076403845363,15315157070759521893765312)
private abbrev last : Form := (148633473250665447023231,229766158998662761414656)
private abbrev gateA : Form := (6772112624983444429996027,10468720619376572066955264)
private abbrev gateB : Form := (1238403100094759550480670,1914394633844940236720664)
private def ops : List ℕ := [3,0,0,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,1,1,1,1,2,0,0,3,5,0,3,0,3,0,3,0,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,3,3,3,3,3]
private def allowed (c : Form) : Bool := decide (c=gateA ∨ c=gateB)
set_option maxRecDepth 8192 in
private theorem cert : follow allowed start ops=some last := by decide +kernel

private theorem minusOne {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v k B c w : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 64*c=1+3^30*v) (res : c%16=15) (upper : w+1=12*c)
    (below : TriplingAgreementBelowWith W P B) : P w ↔ P 1 := by
  let j:=k/256
  have cc : c=15+16*(c/16) := by have z:=Nat.mod_add_div c 16;rw [res] at z;exact z.symm
  have key : 79766443076872509863361*k+48169959993471077672347=256*(c/16) := by linarith only [physical,inner,cc]
  have eqmod : 79766443076872509863361*k+48169959993471077672347 ≡ 0 [MOD 256] := key ▸ Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have sum : 79766443076872509863361*k+48169959993471077672347 ≡ 79766443076872509863361*165+48169959993471077672347 [MOD 256] := eqmod.trans (by decide)
  have residues : k ≡ 165 [MOD 256] := Nat.ModEq.cancel_left_of_coprime (by decide)
    (Nat.ModEq.add_right_cancel' 48169959993471077672347 sum)
  change k%256=165 at residues
  have km : k=165+256*j := by
    have h:=Nat.mod_add_div k 256;rw [residues] at h;exact h.symm
  clear_value j
  have shape : v=256633356343+396718580736*j := by rw [physical,km];ring
  have eqb : B=7134406716031941457115155+11028775631935812547903488*j := by linarith only [parent,shape]
  have eqw : w=value start j := by dsimp only [start,value];linarith only [upper,inner,shape]
  have cap:= ((extendedTriplingWeight_ge B).trans (hw.1 B))
  have ask : ∀ d : Form, 0<value d j → value d j%9=1 → allowed d=true →
      (P (value d j) ↔ P (9*value d j-1)) := by
    intro d pos adm ok
    obtain h|h:=of_decide_eq_true ok
    · subst d
      exact below _ pos adm ((light_sound hw (c:=gateA) (by decide) j).trans_lt
        ((show value gateA j<B by rw [eqb];dsimp only [value,gateA];nlinarith only [Nat.zero_le j]).trans_le cap))
    · subst d
      exact below _ pos adm ((light_sound hw (c:=gateB) (by decide) j).trans_lt
        ((show value gateB j<B by rw [eqb];dsimp only [value,gateB];nlinarith only [Nat.zero_le j]).trans_le cap))
  rw [eqw]
  apply (walk_label hp ask ops start last cert).trans
  exact TriplingInitialInterval38.initial_interval hp hw below (by dsimp only [last,value];positivity)
    ((show 38*value last j<B by rw [eqb];dsimp only [last,value];nlinarith only [Nat.zero_le j]).trans_le cap)


set_option maxHeartbeats 1000000 in
/-- On the physical height-forty, second-clock-two family, every factorization
of (w+1)/3 of binary valuation between two and forty-one funds w at the
original parent. -/
theorem paid {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v k B m w j t : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w)
    (shape : w+1=3*(2^(j+2)*t)) (small : j<40) (odd : Odd t)
    (below : TriplingAgreementBelowWith W P B) : P w ↔ P 1 := by
  let c:=2^j*t
  have pos : 0<v := by rw [physical];positivity
  have tc : 0<c := by dsimp only [c];have:=odd.pos;positivity
  have upper : w+1=12*c := by rw [shape,pow_add (2:ℕ) j 2];dsimp only [c];ring
  have vc : 64*c=1+3^30*v := by linarith only [upper,inner,second]
  have tern : c%81=19 := by
    have modn : 3^30*v%81=0 := by rw [Nat.mul_mod];norm_num
    have md : 64*c ≡ 64*19 [MOD 81] := by
      change (64*c)%81=1
      rw [vc,Nat.add_mod,modn]
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 81 64=1) md
  have upperRep : w+1=2^(j+2)*(3*t) := by rw [shape];ring
  have middle : 3^(j+2)*(3*t)=3^(j+3)*t := by rw [pow_succ (3:ℕ) (j+2)];ring
  by_cases free : (3^(j+3)*t)%4=3
  · exact second_phase hp inner second upperRep (by simpa only [middle] using free)
      (TriplingLowerFirstSignedGrade.paid hp hw (physical_trit physical) parent below)
  have odds : (3^(j+3)*t)%2=1 := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow).mul odd)
  have hard : (3^(j+3)*t)%4=1 := by clear * -odds free;omega
  have prev : (3^(j+2)*t)%4=3 := by
    rw [pow_succ (3:ℕ) (j+2)] at hard
    rw [show 3^(j+2)*3*t=3*(3^(j+2)*t) by ring] at hard
    clear * -hard;omega
  have lowPhase : (3^(j+1)*t)%4=1 := by
    rw [pow_add (3:ℕ) (j+1) 2] at hard
    rw [show 3^(j+1)*3^2*t=9*(3^(j+1)*t) by ring] at hard
    clear * -hard;omega
  by_cases safe : j=0 → t%16≠15
  · have rank:= (extendedTriplingWeight_ge B).trans (hw.1 B)
    have gate:=below c tc (show c%9=1 by clear * -tern;omega)
      ((light hw small odd lowPhase tern safe).trans_lt ((show c<B by linarith only [vc,parent,pos]).trans_le rank))
    have npaid:=TriplingInitialInterval38.initial_interval hp hw below
      (show 0<2^29*v-1 by clear * -pos;omega)
      (((Nat.mul_le_mul_left 38 (Nat.sub_le (2^29*v) 1)).trans_lt
          (show 38*(2^29*v)<B by linarith only [parent,pos])).trans_le rank)
    have visit : shortcutStep^[29] (2^29*v-1)=4*m := by rw [adaptive_odd_shift 29 v pos,inner];exact Nat.add_sub_cancel_left 1 _
    have halve : shortcutStep^[2] (4*m)=m := shortcutFork_halvings 2 m
    have middleEven : shortcutStep m=8*c := by
      have ne : ¬Even m := by rw [Nat.even_iff];clear * -second;omega
      rw [shortcutStep,ite_eq_right ne]
      clear * -second upper;omega
    have cpaid := (label hp (shortcutFork_halvings 3 c)).symm.trans
      ((middleEven ▸ hp m).symm.trans ((label hp halve).symm.trans ((label hp visit).symm.trans npaid)))
    have left : shortcutStep^[j] (9*c-1)=3^(j+2)*t-1 := by
      have rt : 0<9*t := by have:=odd.pos;positivity
      rw [show 9*c=2^j*(9*t) by dsimp only [c];ring,adaptive_odd_shift j (9*t) rt,pow_add]
      ring_nf
    have right : shortcutStep^[j+2] w=3*(3^(j+2)*t)-1 := by
      have rt : 0<3*t := by have:=odd.pos;positivity
      rw [show w=2^(j+2)*(3*t)-1 by rw [←upperRep];exact (Nat.add_sub_cancel w 1).symm,adaptive_odd_shift (j+2) _ rt]
      ring_nf
    exact (label hp right).trans ((adaptive_free_phase hp prev).symm.trans
      ((label hp left).symm.trans (gate.symm.trans cpaid)))
  · have jz : j=0 := by tauto
    subst j
    have tt : t%16=15 := by tauto
    exact minusOne hp hw physical parent vc (by simpa only [c,pow_zero,one_mul] using tt) upper below

end CollatzConjecture.TriplingLowerFirstSecondClock
#print axioms CollatzConjecture.TriplingLowerFirstSecondClock.paid
