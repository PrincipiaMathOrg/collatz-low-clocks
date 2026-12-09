import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture.TriplingClockThirteenSignedTransfer
open Function
set_option maxHeartbeats 800000

private def parent : EarlySignedAffine := ⟨945721,2359296⟩
private def gateOne : EarlySignedStep := ⟨252478,5,3,0,false,13,0,false⟩
private def gateTwo : EarlySignedStep := ⟨504955,6,3,0,false,3,4,false⟩
private def minusOne : EarlySignedAffine := ⟨84159,209952⟩
private def minusFive : EarlySignedAffine := ⟨639085,1594323⟩
private def minusSeventeen : EarlySignedAffine := ⟨1704223,4251528⟩
private theorem checked :
    earlySignedCheck parent minusOne 0 (14,1) parent [] = true ∧
    earlySignedCheck parent minusFive 0 (5,0) parent [gateOne] = true ∧
    earlySignedCheck parent minusSeventeen 0 (3,0) parent [gateOne,gateTwo] = true := by decide +kernel

/-- Under the original parent budget, two strictly paid gates connect three signed cycles. -/
theorem triplingClockThirteenSquareThreeSignedExits {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v X : ℕ} (adm : u%9=1) (shape : 9*u=1+8192*v) (hx : X=81*v+1)
    (deep : 32∣X) (below : TriplingAgreementBelowWith W P u) :
    (P u ↔ P (X-1)) ∧ (P u ↔ P (243*(X/32)-5)) ∧ (P u ↔ P (81*(X/4)-17)) := by
  have rv : v%2592=1039 := by
    have u9 : u ≡ 1 [MOD 9] := adm
    have h1 : 1+8192*v ≡ 1+8192*1039 [MOD 81] := by
      rw [←shape]
      exact (Nat.ModEq.mul_left' 9 u9).trans (by decide)
    have bv := Nat.ModEq.cancel_left_div_gcd (by decide : 0<81) (Nat.ModEq.add_left_cancel' 1 h1)
    rw [show Nat.gcd 81 8192=1 by decide,Nat.div_one] at bv
    have h2 : 1+81*v ≡ 1+81*1039 [MOD 32] := by
      change (1+81*v)%32=0
      rw [Nat.add_comm,←hx,Nat.mod_eq_zero_of_dvd deep]
    have dv := Nat.ModEq.cancel_left_div_gcd (by decide : 0<32) (Nat.ModEq.add_left_cancel' 1 h2)
    rw [show Nat.gcd 32 81=1 by decide,Nat.div_one] at dv
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 81 32)).mp ⟨bv,dv⟩
  let k := v/2592
  have ev : v=1039+2592*k := by dsimp [k]; omega
  obtain ⟨c1,c5,c17⟩ := checked
  have pe : parent.value k=u := by change 945721+2359296*k=u; omega
  have h1 := earlySignedCheck_sound (b:=parent) (start:=parent) (target:=minusOne)
    (x:=0) (finish:=(14,1)) (path:=[]) (bound:=u) hp hw c1 k pe.le below
  have h5 := earlySignedCheck_sound (b:=parent) (start:=parent) (target:=minusFive)
    (x:=0) (finish:=(5,0)) (path:=[gateOne]) (bound:=u) hp hw c5 k pe.le below
  have h17 := earlySignedCheck_sound (b:=parent) (start:=parent) (target:=minusSeventeen)
    (x:=0) (finish:=(3,0)) (path:=[gateOne,gateTwo]) (bound:=u) hp hw c17 k pe.le below
  have ex : X=84160+209952*k := by rw [hx,ev]; ring
  have ed (q q0 q1 : ℕ) (qpos : 0<q) (z0 : q*q0=84160) (z1 : q*q1=209952) :
      X/q=q0+q1*k := by
    rw [ex,←z0,←z1,Nat.mul_assoc,←Nat.mul_add,Nat.mul_div_cancel_left _ qpos]
  have e1 : minusOne.value k=X-1 := by change 84159+209952*k=X-1; rw [ex]; omega
  have e5 : minusFive.value k=243*(X/32)-5 := by
    rw [ed 32 2630 6561 (by decide) (by decide) (by decide)]
    change 639085+1594323*k=243*(2630+6561*k)-5
    omega
  have e17 : minusSeventeen.value k=81*(X/4)-17 := by
    rw [ed 4 21040 52488 (by decide) (by decide) (by decide)]
    change 1704223+4251528*k=81*(21040+52488*k)-17
    omega
  rw [pe,e1] at h1
  rw [pe,e5] at h5
  rw [pe,e17] at h17
  exact ⟨h1,h5,h17⟩

#print axioms triplingClockThirteenSquareThreeSignedExits

private def IsLap (h p c : ℕ) : Prop :=
  shortcutStep^[h] (2^h*c-c)=3^p*c-c ∧ shortcutSlope h (2^h*c-c)=3^p
private instance (h p c : ℕ) : Decidable (IsLap h p c) := by unfold IsLap; infer_instance
private theorem laps :
    IsLap 1 1 1 ∧ IsLap 3 2 5 ∧ IsLap 3 2 7 ∧ IsLap 3 2 10 ∧ IsLap 11 7 17 := by decide +kernel

private theorem travel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h p c : ℕ} (ok : IsLap h p c) (j m : ℕ) (hm : c≤ m) :
    P (2^(h*j)*m-c) ↔ P (3^(p*j)*m-c) := by
  have lab (n t : ℕ) : P n ↔ P (shortcutStep^[t] n) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  obtain ⟨endpt,slope⟩ := ok
  have walk (n : ℕ) (hn : c≤n) : P (2^h*n-c) ↔ P (3^p*n-c) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    have a : c≤ 2^h*c := Nat.le_mul_of_pos_left _ (by positivity)
    have b : c≤ 3^p*c := Nat.le_mul_of_pos_left _ (by positivity)
    have e : 2^h*(c+t)-c=(2^h*c-c)+2^h*t := by rw [Nat.mul_add]; omega
    have f : 3^p*(c+t)-c=(3^p*c-c)+3^p*t := by rw [Nat.mul_add]; omega
    rw [e,f]
    have z := lab ((2^h*c-c)+2^h*t) h
    rwa [shortcutIterate_add_pow,endpt,slope] at z
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Nat.mul_succ, pow_add, pow_add]
    have m1 : c≤ 2^(h*j)*m := hm.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have m2 : c≤ 3^p*m := hm.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have first := walk (2^(h*j)*m) m1
    have rest := ih (3^p*m) m2
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using first.trans
      (show P (3^p*(2^(h*j)*m)-c) ↔ P (3^(p*j)*(3^p*m)-c) by
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using rest)

/-- The initial interval pays every indicated faster-cycle reference at its actual cost. -/
theorem triplingClockThirteenFasterCrestDonors {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u h p c j w : ℕ} (fast : (h=1 ∧ p=1 ∧ c=1) ∨
        (h=3 ∧ p=2 ∧ (c=5 ∨ c=7 ∨ c=10)))
    (cw : c≤w) (pos : c<2^(h*j)*w) (price : 38*(2^(h*j)*w-c)<u)
    (below : TriplingAgreementBelowWith W P u) : P (3^(p*j)*w-c) ↔ P 1 := by
  have valid : IsLap h p c := by
    rcases fast with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,hc⟩
    · exact laps.1
    rcases hc with rfl|rfl|rfl
    · exact laps.2.1
    · exact laps.2.2.1
    · exact laps.2.2.2.1
  exact (travel hp valid j w cw).symm.trans
    (TriplingInitialInterval38.initial_interval (B:=u) hp hw below (Nat.sub_pos_of_lt pos)
      (price.trans_le ((extendedTriplingWeight_ge u).trans (hw.1 u))))

/-- Independent decompositions of the same physical secondary clock give its two slower crests. -/
theorem triplingClockThirteenSquareCofactorCrests {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v X H w k e l f : ℕ} (adm : u%9=1) (shape : 9*u=1+8192*v)
    (hx : X=81*v+1) (digits : X=2^H*w) (positive : 0<w)
    (five : H=5+3*k+e) (seventeen : H=2+11*l+f)
    (below : TriplingAgreementBelowWith W P u) :
    (P u ↔ P (3^(2*k)*(243*2^e*w)-5)) ∧ (P u ↔ P (3^(7*l)*(81*2^f*w)-17)) := by
  have x5 : X=32*(2^(3*k)*(2^e*w)) := by
    rw [digits,five,pow_add,pow_add]
    simp only [Nat.mul_assoc]; rfl
  have x17 : X=4*(2^(11*l)*(2^f*w)) := by
    rw [digits,seventeen,pow_add,pow_add]
    simp only [Nat.mul_assoc]; rfl
  obtain ⟨_,g5,g17⟩ := triplingClockThirteenSquareThreeSignedExits hp hw adm shape hx
    ⟨_,x5⟩ below
  rw [x5,Nat.mul_div_cancel_left _ (by decide : 0<32)] at g5
  rw [x17,Nat.mul_div_cancel_left _ (by decide : 0<4)] at g17
  have ge5 : 5≤ 243*2^e*w := by
    have : 0<2^e*w := by positivity
    rw [Nat.mul_assoc]; omega
  have ge17 : 17≤81*2^f*w := by
    have : 0<2^f*w := by positivity
    rw [Nat.mul_assoc]; omega
  constructor
  · apply g5.trans
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      travel hp laps.2.1 k (243*2^e*w) ge5
  · apply g17.trans
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      travel hp laps.2.2.2.2 l (81*2^f*w) ge17

#print axioms triplingClockThirteenFasterCrestDonors
#print axioms triplingClockThirteenSquareCofactorCrests


/-- From the sixteenth complete lap of the slow crest onward all four faster signed
references, at the *same* cofactor and scale as the slow crest, are funded. -/
theorem triplingClockThirteenSquareFourFundedReferences {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v X H w l f : ℕ} (shape : 9*u=1+8192*v) (hx : X=81*v+1)
    (digits : X=2^H*w) (pos : 0<w) (clock : H=2+11*l+f) (long : 16≤l)
    (below : TriplingAgreementBelowWith W P u) :
    ∀ c ∈ ([1,5,7,10] : List ℕ), P (3^(7*l)*(81*2^f*w)-c) ↔ P 1 := by
  let q := (7*l)/2
  let r := (7*l)%2
  let m := 3^(4+r)*(2^f*w)
  have decomp : 2*q+r=7*l := by dsimp [q,r]; omega
  have rsmall : r≤1 := by dsimp [r]; omega
  have num : 3^(4+r) ≤ 2^8 := by interval_cases r <;> decide
  have cap : 3*q+8+f+2≤H := by omega
  have price0 : 4*(2^(3*q)*m) ≤ X := by
    rw [digits]
    calc
      4*(2^(3*q)*m) ≤ 4*(2^(3*q)*(2^8*(2^f*w))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ num))
      _ = 2^(3*q+8+f+2)*w := by simp only [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) cap)
  have vpos : 0<v := by omega
  have paid : 38*(2^(3*q)*m)<u := by omega
  have mp : 81≤ m := by
    dsimp [m]; rw [pow_add,Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have ez : 3^(2*q)*m = 3^(7*l)*(81*2^f*w) := by
    dsimp [m]; rw [←decomp,pow_add,pow_add]
    ring
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rw [←ez]
  rcases hc with rfl|hc
  · have bound : 2^(2*q)*m≤ 2^(3*q)*m := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega))
    have mp' : m ≤ 2^(2*q)*m := Nat.le_mul_of_pos_left _ (by positivity)
    have pm : 0<2^(2*q)*m-1 := Nat.sub_pos_of_lt
      ((show 1 < m from (by decide : 1<81).trans_le mp).trans_le mp')
    have pr : 38*(2^(2*q)*m-1)<u :=
      (Nat.mul_le_mul_left 38 ((Nat.sub_le _ 1).trans bound)).trans_lt paid
    have lab := travel hp laps.1 (2*q) m (by omega)
    simp only [one_mul] at lab
    exact lab.symm.trans (TriplingInitialInterval38.initial_interval (B:=u) hp hw below pm
      (pr.trans_le ((extendedTriplingWeight_ge u).trans (hw.1 u))))
  · have mp' : m ≤ 2^(3*q)*m := Nat.le_mul_of_pos_left _ (by positivity)
    apply triplingClockThirteenFasterCrestDonors (h:=3) (p:=2) (j:=q) hp hw
      (Or.inr ⟨rfl,rfl,hc⟩) (by rcases hc with rfl|rfl|rfl <;> omega) _ _ below
    · rcases hc with rfl|rfl|rfl <;> omega
    · omega

#print axioms triplingClockThirteenSquareFourFundedReferences


private theorem sixMeet (t : ℕ) :
    shortcutStep^[6] (32+64*t)=shortcutStep^[6] (42+64*t) := by
  rw [show (64:ℕ)=2^6 by decide,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[6] 32=shortcutStep^[6] 42 by decide,
      show shortcutSlope 6 32=shortcutSlope 6 42 by decide]

private theorem iteLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n m : ℕ) :
    P n ↔ P (shortcutStep^[m] n) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem sixAt {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) (hit : z%64=49) : P (z-17) ↔ P (z-7) := by
  have ev : z=49+64*(z/64) := by omega
  have left : z-17=32+64*(z/64) := by omega
  have right : z-7=42+64*(z/64) := by omega
  have e := sixMeet (z/64)
  rw [←left,←right] at e
  exact (iteLabel hp _ 6).trans (e ▸ (iteLabel hp _ 6).symm)

private theorem cheapUpper {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v : ℕ} (shape : 9*u=1+8192*v) (below : TriplingAgreementBelowWith W P u) :
    P (9*u-1) ↔ P 1 := by
  have vpos : 0<v := by omega
  have rank := (extendedTriplingWeight_ge u).trans (hw.1 u)
  have cost : 38*v<u := by omega
  have paid := TriplingInitialInterval38.initial_interval (B:=u) (n:=v) hp hw below vpos (cost.trans_le rank)
  have eqv : 9*u-1=2^13*v := by omega
  have q := iteLabel hp (2^13*v) 13
  rw [shortcutFork_halvings 13 v] at q
  rw [eqv]
  exact q.trans paid

/-- A six-step meeting with the paid minus-seven reference closes an unbounded family
of actual parents, also on the two protected ternary trits. -/
theorem triplingClockThirteenSquarePaidMinusSevenReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v X H w l : ℕ} (adm : u%9=1) (shape : 9*u=1+8192*v)
    (hx : X=81*v+1) (digits : X=2^H*w) (pos : 0<w) (clock : H=2+11*l)
    (long : 16≤l) (hit : (3^(7*l)*(81*w))%64=49)
    (below : TriplingAgreementBelowWith W P u) : P u ↔ P (9*u-1) := by
  let Z := 3^(7*l)*(81*w)
  have hZ : Z%64=49 := hit
  have phase : H=2+11*l+0 := by omega
  have five : H=5+3*0+(H-5) := by omega
  have native : P u ↔ P (Z-17) := by
    simpa [Z] using (triplingClockThirteenSquareCofactorCrests hp hw adm shape hx digits pos
      five phase below).2
  have known : P (Z-7) ↔ P 1 := by
    simpa [Z] using triplingClockThirteenSquareFourFundedReferences hp hw shape hx digits pos
      phase long below 7 (by simp)
  exact native.trans ((sixAt hp Z hZ).trans (known.trans (cheapUpper hp hw shape below).symm))

#print axioms triplingClockThirteenSquarePaidMinusSevenReturn

end CollatzConjecture.TriplingClockThirteenSignedTransfer
