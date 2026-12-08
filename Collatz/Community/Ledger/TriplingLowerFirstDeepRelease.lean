import Collatz.Community.Ledger.TriplingLowerFirstDeepSigned
import Collatz.Community.Ledger.TriplingLowerFirstTiedOccupancy
import Mathlib.FieldTheory.Finite.Basic

set_option maxHeartbeats 70000
namespace CollatzConjecture.TriplingLowerFirstDeepRelease
open Function
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

private theorem lap (j z : ℕ) (pos : 0<z) :
    shortcutStep^[3*j] (8^j*z-5) = 9^j*z-5 := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    have a : 0<8^j*z := Nat.mul_pos (by positivity) pos
    have b : 8^(j+1)*z-5=3+2^3*(8^j*z-1) := by
      rw [show 8^(j+1)*z=8*(8^j*z) by rw [pow_succ];ring]
      clear * -a;omega
    have c : 4+9*(8^j*z-1)=8^j*(9*z)-5 := by
      rw [show 8^j*(9*z)=9*(8^j*z) by ring];clear * -a;omega
    rw [Nat.mul_succ,iterate_add_apply,b,shortcutIterate_add_pow,
      show shortcutStep^[3] 3=4 by decide,show shortcutSlope 3 3=9 by decide,
      c,ih (9*z) (by omega),pow_succ,Nat.mul_assoc]
    
private def off (r : ℕ) := if r=0 then 5 else if r=1 then 7 else 10

private theorem release {g j r u : ℕ} (split : g+1=3*j+r) (hr : r<3) (up : 11≤u) :
    shortcutStep^[g+1] (2*(2^g*u)-5)=9^j*3^r*u-off r := by
  have x : 2*(2^g*u)=8^j*(2^r*u) := by
    rw [←Nat.mul_assoc,←pow_succ',split,pow_add,pow_mul];ring
  rw [x,split,Nat.add_comm,iterate_add_apply,lap _ _ (by positivity)]
  have z : 11≤9^j*u := up.trans (Nat.le_mul_of_pos_left _ (by positivity))
  interval_cases r
  · simp [off]
  · rw [show 9^j*(2^1*u)-5=17+2^1*(9^j*u-11) by
          linarith only [Nat.sub_add_cancel z,Nat.sub_add_cancel (show 5≤9^j*(2^1*u) by linarith only [z])],
        shortcutIterate_add_pow,show shortcutStep^[1] 17=26 by decide,show shortcutSlope 1 17=3 by decide]
    change 26+3*(9^j*u-11)=9^j*3*u-7
    linarith only [Nat.sub_add_cancel z,Nat.sub_add_cancel (show 7≤9^j*3*u by linarith only [z])]
  · rw [show 9^j*(2^2*u)-5=39+2^2*(9^j*u-11) by
          linarith only [Nat.sub_add_cancel z,Nat.sub_add_cancel (show 5≤9^j*(2^2*u) by linarith only [z])],
        shortcutIterate_add_pow,show shortcutStep^[2] 39=89 by decide,show shortcutSlope 2 39=9 by decide]
    change 89+9*(9^j*u-11)=9^j*9*u-10
    linarith only [Nat.sub_add_cancel z,Nat.sub_add_cancel (show 10≤9^j*9*u by linarith only [z])]

private def blocks (j : ℕ) := (17*j+99)/100

private theorem growth (j : ℕ) : 9^j≤2^(blocks j)*8^j := by
  have tile : (9^100:ℕ)≤2^17*8^100 := by decide
  have scale := Nat.pow_le_pow_left tile j
  have ex : 17*j≤(blocks j)*100 := by unfold blocks;omega
  apply le_of_pow_le_pow_left₀ (n:=100) (by decide) (by positivity)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul]
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at scale
  rw [Nat.mul_comm j 100]
  exact scale.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ex))

private theorem step_bound (x : ℕ) : 2*shortcutStep x≤3*x+1 := by
  unfold shortcutStep;split <;> omega

private theorem step_pos {x : ℕ} (h : 0<x) : 0<shortcutStep x := by
  unfold shortcutStep;split
  · rename_i e;rw [Nat.even_iff] at e;omega
  · omega

private theorem fee {v B g j r u z : ℕ} (parent : 2048*(2^40*v)=81*B+509)
    (shape : 16*(2^g*u)=1+3^30*v) (vp : 0<v)
    (split : g+1=3*j+r) (hr : r<3) (up : 11≤u)
    (reset : shortcutStep^[2] (9^j*3^r*u-off r)=2^(8+blocks j)*z) : 0<z ∧ 38*z<B := by
  let N:=9^j*3^r*u-off r
  have big : 11≤9^j*3^r*u := up.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have offBounds : 1≤off r ∧ off r≤10 := by unfold off;split_ifs <;> decide
  have less : off r<9^j*3^r*u := offBounds.2.trans_lt ((show 10<11 by decide).trans_le big)
  have npos : 0<N := Nat.sub_pos_of_lt less
  have a:=step_bound N
  have b:=step_bound (shortcutStep N)
  change shortcutStep (shortcutStep N)=_ at reset
  have p:=step_pos (step_pos npos)
  have zp : 0<z := by
    by_contra! h
    rw [Nat.le_zero.mp h,Nat.mul_zero] at reset
    exact (Nat.ne_of_gt p) reset
  have eq : N+off r=9^j*3^r*u := Nat.sub_add_cancel less.le
  have upper : 4*(2^(8+blocks j)*z)≤9*(9^j*3^r*u) := by linarith only [a,b,eq,offBounds.1,reset]
  have gr:=Nat.mul_le_mul_right (3^r*u) (growth j)
  have rr : 38*9*3^r≤4*256*2^r := by interval_cases r <;> decide
  have rr' := Nat.mul_le_mul_left (2^(blocks j)*8^j*u) rr
  have gpos : 0<2^(blocks j) := by positivity
  rw [pow_add 2 8] at upper
  have cancel : (2^((blocks j))*1024)*(38*z) ≤ (2^((blocks j))*1024)*(8^j*2^r*u) := by
    linarith only [Nat.mul_le_mul_left 38 upper,Nat.mul_le_mul_left (38*9) gr,rr']
  have eqg : 8^j*2^r*u=2*(2^g*u) := by
    rw [show (8:ℕ)^j*2^r=2^(3*j+r) by rw [pow_add,pow_mul];rfl,←split,pow_succ'];ring
  exact ⟨zp,(Nat.le_of_mul_le_mul_left cancel (by positivity)).trans_lt
    (eqg.trans_lt (show 2*(2^g*u)<B by linarith only [parent,shape,vp]))⟩


private theorem oddSlope (d x : ℕ) : Odd (shortcutSlope d x) := by
  induction d generalizing x with
  | zero => exact ⟨0,rfl⟩
  | succ d ih => unfold shortcutSlope;split <;> exact Odd.mul (by decide) (ih _)

private theorem selectClass (g j r n : ℕ) (hn : 0<n) :
    ∃ a, Odd a ∧ 11≤a ∧ (3^(g+1)*a)%4=1 ∧ ∀ t,
      2^n ∣ shortcutStep^[2] (9^j*3^r*(a+2^(n+2)*t)-off r) := by
  let base := 3^(g+1)+64
  let c := 9^j*3^r
  let N := c*base-off r
  let dest := shortcutStep^[2] N
  let d := shortcutSlope 2 N*c
  have cp : 0<c := by dsimp [c];positivity
  have ub : off r≤10 := by dsimp [off];split_ifs <;> decide
  have big : off r≤c*base := ub.trans ((show 10≤base from (show 10≤64 by decide).trans (Nat.le_add_left _ _)).trans
    (Nat.le_mul_of_pos_left _ cp))
  have od : Odd d := (oddSlope _ _).mul (((by decide : Odd (9:ℕ)).pow).mul ((by decide : Odd (3:ℕ)).pow))
  have size : 1<2^n := one_lt_pow₀ (by decide) (by omega)
  let q:=2^n
  have cop : Nat.Coprime d q := od.coprime_two_right.pow_right n
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop size
  have unit : d*b ≡ 1 [MOD q] := by change (d*b)%q=1%q; rwa [Nat.mod_eq_of_lt size]
  let k := b*((q-1)*dest)
  have modK : d*k ≡ (q-1)*dest [MOD q] := by
    simpa only [k,←Nat.mul_assoc,one_mul] using unit.mul_right ((q-1)*dest)
  have dz : q∣dest+d*k := Nat.modEq_zero_iff_dvd.mp <| (modK.add_left dest).trans (by
    have eq : dest+(q-1)*dest=q*dest := by
      have z := Nat.sub_add_cancel (show 1≤q from size.le)
      linarith only [congrArg (fun i : ℕ=>i*dest) z]
    rw [eq];exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  let a:=base+4*k
  have phase : 3^(g+1)*a≡1 [MOD 4] := by
    have u : (9:ℕ)^(g+1) ≡ 1 [MOD 4] := by simpa only [one_pow] using (show (9:ℕ)≡1 [MOD 4] by decide).pow (g+1)
    rw [show 3^(g+1)*a=9^(g+1)+4*((16+k)*3^(g+1)) by
      dsimp [a,base];rw [show (9:ℕ)=3*3 by decide,mul_pow];ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr u
  have odda : Odd a := Nat.odd_iff.mpr (by
    have od3 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=g+1))
    dsimp [a,base];clear * -od3;omega)
  refine ⟨a,odda,by dsimp only [a,base];exact (show 11≤64 by decide).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),phase,?_⟩
  intro t
  have src : c*(a+2^(n+2)*t)-off r=N+2^2*(c*(k+q*t)) := by
    have e:=Nat.sub_add_cancel big
    have f : off r≤c*(a+2^(n+2)*t) :=
      big.trans (Nat.mul_le_mul_left c (by dsimp only [a];exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    dsimp only [N,a,q] at f ⊢
    rw [pow_add 2 n 2] at f ⊢
    linarith only [e,Nat.sub_add_cancel f]
  change q ∣ shortcutStep^[2] (c*(a+2^(n+2)*t)-off r)
  rw [src,shortcutIterate_add_pow,show shortcutStep^[2] N+shortcutSlope 2 N*(c*(k+q*t))=
    (dest+d*k)+q*(d*t) by dsimp only [dest,d];ring]
  exact dvd_add dz (dvd_mul_right _ _)


/-- Each height has a hard-sign dyadic cofactor class on which the signed exit enters the
original paid interval after two steps and at most eight plus the indicated ceiling
of additional halvings. The class contains arbitrarily large physical parameters. -/
theorem occupied_paid (g : ℕ) (hg : 42≤g) :
    let n:=8+(17*((g+1)/3)+99)/100
    ∃ a, Odd a ∧ (3^(g+1)*a)%4=1 ∧
    (∀ L, ∃ u k v B m w : ℕ, L<u ∧ L<k ∧ a≤u ∧ u ≡ a [MOD 2^(n+2)] ∧
      v=935833603+1549681956*k ∧ 2048*(2^40*v)=81*B+509 ∧
      3^29*v=1+4*m ∧ 9*m=1+4*w ∧ w+1=3*(2^g*u)) ∧
    (∀ u k v B m w : ℕ, a≤u → u ≡ a [MOD 2^(n+2)] →
      v=935833603+1549681956*k → 2048*(2^40*v)=81*B+509 →
      3^29*v=1+4*m → 9*m=1+4*w → w+1=3*(2^g*u) →
      ∃ z, 0<z ∧ 38*z<B ∧ shortcutStep^[n+2+(g+1)] (2*(2^g*u)-5)=z ∧
      ∀ {P : ℕ→Prop} {W : ℕ→ℕ}, (∀ x,P x ↔ P (shortcutStep x)) →
        TriplingRaisedWeightCompatible W → TriplingAgreementBelowWith W P B → (P w ↔ P 1)) := by
  let j:=(g+1)/3
  let r:=(g+1)%3
  let n:=8+blocks j
  change ∃ a, _ ∧ _ ∧ (∀ L, ∃ u k v B m w : ℕ, _ ∧ _ ∧ _ ∧ u ≡ a [MOD 2^(n+2)] ∧ _) ∧ _
  obtain ⟨a,odda,ap,phase,cls⟩:=selectClass g j r n (by dsimp only [n];omega)
  refine ⟨a,odda,phase,?_,?_⟩
  · intro L
    obtain ⟨u,k,v,m,w,B,hu,hk,_,uc,phys,par,inn,sec,sh,_⟩ :=
      TriplingLowerFirstTiedOccupancy.occupied (g-1) (n+2) a (L+a) (by clear * -n;omega) odda
    rw [Nat.sub_add_cancel (show 1≤g by clear * -hg;omega)] at sh
    exact ⟨u,k,v,B,m,w,(Nat.le_add_right _ _).trans_lt hu,(Nat.le_add_right _ _).trans_lt hk,(Nat.le_add_left _ _).trans hu.le,uc,phys,par,inn,sec,sh⟩
  · intro u k v B m w au uc phys par inn sec sh
    obtain ⟨t,ht⟩:= (Nat.modEq_iff_dvd' au).mp uc.symm
    have rep : u=a+2^(n+2)*t := by change u-a=2^(n+2)*t at ht;clear * -ht au;omega
    have dvz : 2^n ∣ shortcutStep^[2] (9^j*3^r*u-off r) := by rw [rep];exact cls t
    obtain ⟨z,hz⟩ := dvz
    have eq : g+1=3*j+r := (Nat.div_add_mod (g+1) 3).symm
    have hr : r<3 := Nat.mod_lt _ (by decide)
    have vp : 0<v := by rw [phys];positivity
    have vx : 16*(2^g*u)=1+3^30*v := by linarith only [sh,sec,inn]
    obtain ⟨zp,cheap⟩ := fee par vx vp eq hr (ap.trans au) hz
    have visit : shortcutStep^[n+2+(g+1)] (2*(2^g*u)-5)=z := by
      rw [iterate_add_apply,release eq hr (ap.trans au),iterate_add_apply,hz,shortcutFork_halvings]
    refine ⟨z,zp,cheap,visit,?_⟩
    intro P W hp hw below
    have dv : 64∣2^g*u := (Nat.pow_dvd_pow 2 (by clear * -hg;omega : 6≤g)).trans (dvd_mul_right _ _)
    exact (TriplingLowerFirstDeepSigned.bridge hp hw phys par inn sec sh dv below).trans
      ((label hp visit).trans (TriplingInitialInterval38.initial_interval hp hw below zp
        (cheap.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))))

end CollatzConjecture.TriplingLowerFirstDeepRelease
#print axioms CollatzConjecture.TriplingLowerFirstDeepRelease.occupied_paid
