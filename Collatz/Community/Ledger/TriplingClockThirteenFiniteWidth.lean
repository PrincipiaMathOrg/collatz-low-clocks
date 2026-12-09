import Mathlib
import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.TriplingClockThirteenDepthZeroPhaseThreeResidual
import Collatz.Ledger.TriplingEarlySignedCutoff
import Collatz.Ledger.SignedFiveAdaptive

namespace CollatzConjecture.TriplingClockThirteenFiniteWidth
open Function TriplingAffineRoute TriplingTowerForkRoute TriplingClockThirteenDepthZeroPhaseThreeResidual
open private follow pay follow_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private EarlySignedAffine.join_label from Collatz.Ledger.TriplingEarlySignedCutoff

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def input (j : ℕ) := 39571640080904618663477247+62812323716259432401731584*j

private theorem along {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n k : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem enter {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (input j) ↔ P (81*((input j+1)/4)-17) := by
  let x : Form := (39571640080904618663477247,62812323716259432401731584)
  let y : Form := (801325711638318527935414255,1271949555254253506135064576)
  have verified : follow (pay 444678841622456290934438419 705841640443892003065823232) x
      (digits "ODGOHHIDIIGHOH")=some y := by decide +kernel
  have funded := (extendedTriplingWeight_ge (residualParent13 j)).trans (hw.1 _)
  change 444678841622456290934438419+705841640443892003065823232*j ≤ W (residualParent13 j) at funded
  have e := follow_label hp hw funded below verified
  change P (input j) ↔ P (801325711638318527935414255+1271949555254253506135064576*j) at e
  rwa [show 81*((input j+1)/4)-17=801325711638318527935414255+1271949555254253506135064576*j by unfold input; omega]

private theorem rounds {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (q y : ℕ) (pos : 0<y) :
    P (2048^q*y-17) ↔ P (2187^q*y-17) := by
  induction q generalizing y with
  | zero => rfl
  | succ q ih =>
    let a := 2048^q*y
    have pa : 0<a := by dsimp [a]; positivity
    have l := along hp (2048*a-17) 11
    have one : shortcutStep^[11] (2048*a-17)=2187*a-17 := by
      rw [show 2048*a-17=2031+2^11*(a-1) by omega,shortcutIterate_add_pow,
        show shortcutStep^[11] 2031=2170 by decide,show shortcutSlope 11 2031=2187 by decide]; omega
    rw [one] at l
    have r := ih (2187*y) (by positivity)
    have start : 2048^(q+1)*y=2048*a := by dsimp [a]; rw [pow_succ]; ring
    rw [start,show 2187^(q+1)*y=2187^q*(2187*y) by rw [pow_succ]; ring]
    exact l.trans (by simpa only [a,Nat.mul_left_comm] using r)

private structure Row where
  phase : ℕ
  odds : ℕ
  center : ℕ
  loss : ℕ
  donor : ℕ
  bits : ℕ
  residue : ℕ
  seed : ℕ

private def table (i : Fin 22) : Row := match i.val with
  | 0 => ⟨0,0,17,3,7,7,101,127⟩
  | 1 => ⟨1,1,25,3,7,8,193,83⟩
  | 2 => ⟨2,2,37,3,7,6,37,63⟩
  | 3 => ⟨3,3,55,4,5,8,55,7⟩
  | 4 => ⟨4,4,82,4,5,9,423,119⟩
  | 5 => ⟨5,4,41,3,7,7,41,11⟩
  | 6 => ⟨6,5,61,3,10,8,229,255⟩
  | 7 => ⟨7,6,91,4,7,8,91,235⟩
  | 8 => ⟨8,7,136,4,10,11,1949,909⟩
  | 9 => ⟨9,7,68,4,5,10,295,1015⟩
  | 10 => ⟨10,7,34,4,5,9,375,327⟩
  | 11 => ⟨0,0,17,3,7,11,471,245⟩
  | 12 => ⟨1,1,25,3,7,9,479,397⟩
  | 13 => ⟨2,2,37,3,7,11,463,93⟩
  | 14 => ⟨3,3,55,4,5,8,55,7⟩
  | 15 => ⟨4,4,82,4,5,9,423,119⟩
  | 16 => ⟨5,4,41,3,5,7,125,71⟩
  | 17 => ⟨6,5,61,5,5,10,741,711⟩
  | 18 => ⟨7,6,91,5,5,10,997,455⟩
  | 19 => ⟨8,7,136,5,5,12,1045,2263⟩
  | 20 => ⟨9,7,68,4,5,10,295,1015⟩
  | _ => ⟨10,7,34,3,5,10,109,535⟩

/-- An ordinary affine join carries labels without any ranked comparison. -/
private def joins (x y : EarlySignedAffine) (a b : ℕ) : Bool :=
  earlySignedCheck x y 0 (a,b) x []
private theorem joinLabels {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (x y : EarlySignedAffine) (a b j : ℕ) (h : joins x y a b=true) : P (x.value j) ↔ P (y.value j) :=
  EarlySignedAffine.join_label hp (i:=a) (j:=b) (of_decide_eq_true h) j

private def preX (r : Row) : EarlySignedAffine := ⟨2^r.phase*81-17,2^r.phase⟩
private def preY (r : Row) : EarlySignedAffine := ⟨3^r.odds*81-r.center,3^r.odds⟩
private def joinX (r : Row) : EarlySignedAffine := ⟨3^r.loss*r.seed-r.center,3^r.loss*2^r.bits⟩
private def joinY (r : Row) : EarlySignedAffine := ⟨r.seed-r.donor,2^r.bits⟩

private def good (i : Fin 22) : Prop :=
  let r := table i
  r.phase=i.val%11 ∧ 17 ≤ 2^r.phase*81 ∧ r.center ≤ 3^r.odds*81 ∧
  r.center ≤ 3^r.loss*r.seed ∧ r.donor ≤ r.seed ∧ r.seed<2^r.bits ∧
  r.residue<2^r.bits ∧ (3^r.loss*r.seed)%2^r.bits=r.residue ∧
  Nat.gcd (2^r.bits) (3^r.loss)=1 ∧ joins (preX r) (preY r) r.phase 0=true ∧
  joins (joinX r) (joinY r) r.bits r.bits=true
private instance (i : Fin 22) : Decidable (good i) := by unfold good; infer_instance
private theorem checked : ∀ i : Fin 22, good i := by decide +kernel

private theorem phaseDonor {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i : Fin 22) (q j m : ℕ) (hm : 0 < m)
    (space : (table i).loss ≤ 4+7*q+(table i).odds)
    (height : input j+1=2^(2+11*q+(table i).phase)*m)
    (hit : (3^(4+7*q+(table i).odds)*m)%2^(table i).bits=(table i).residue)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (input j) ↔ P (3^(4+7*q+(table i).odds-(table i).loss)*m-(table i).donor) := by
  let r := table i
  let A := 3^(4+7*q)*m
  let X := 3^(4+7*q+r.odds-r.loss)*m
  obtain ⟨_,p0,p1,j0,j1,sm,_,res,gcd,precheck,merge⟩ := checked i
  change 17 ≤ 2^r.phase*81 at p0
  change r.center ≤ 3^r.odds*81 at p1
  change r.center ≤ 3^r.loss*r.seed at j0
  change r.donor ≤ r.seed at j1
  have A81 : 81 ≤ A := (show 3^4 ≤ (3:ℕ)^(4+7*q) from Nat.pow_le_pow_right (by decide) (by omega)).trans
    (Nat.le_mul_of_pos_right _ hm)
  have exp : 3^(4+7*q+r.odds)*m=3^r.loss*X := by
    dsimp [X]
    conv_lhs => rw [show 4+7*q+r.odds=r.loss+(4+7*q+r.odds-r.loss) by change (table i).loss ≤ 4+7*q+(table i).odds at space; dsimp [r]; omega,pow_add]
    ring
  have mult : 3^r.loss*X ≡ 3^r.loss*r.seed [MOD 2^r.bits] := by
    change (3^r.loss*X)%2^r.bits=(3^r.loss*r.seed)%2^r.bits
    rw [←exp]; exact hit.trans res.symm
  have base := Nat.ModEq.cancel_left_div_gcd (by positivity : 0<2^r.bits) mult
  rw [gcd,Nat.div_one] at base
  have seedEq : X%2^r.bits=r.seed := by change X%2^r.bits=r.seed%2^r.bits at base; rwa [Nat.mod_eq_of_lt sm] at base
  let k := X/2^r.bits
  have decomp : r.seed+2^r.bits*k=X := by rw [←seedEq]; exact Nat.mod_add_div _ _

  have start := enter hp hw j below
  have ax : (input j+1)/4=2048^q*(2^r.phase*m) := by
    rw [height,show (2:ℕ)^(2+11*q+r.phase)*m=4*(2048^q*(2^r.phase*m)) by rw [pow_add,pow_add,pow_mul]; norm_num; ring]; omega
  rw [ax,show 81*(2048^q*(2^r.phase*m))=2048^q*(2^r.phase*(81*m)) by ring] at start
  have l := rounds hp q (2^r.phase*(81*m)) (by positivity)
  have powers : 2187^q*(2^r.phase*(81*m))=2^r.phase*A := by dsimp [A]; rw [pow_add,pow_mul]; norm_num; ring
  rw [powers] at l
  have p := joinLabels hp _ _ _ _ (A-81) precheck
  have aeq : 81+(A-81)=A := by omega
  change P (2^r.phase*81-17+2^r.phase*(A-81)) ↔ P (3^r.odds*81-r.center+3^r.odds*(A-81)) at p
  have peq : 2^r.phase*81+2^r.phase*(A-81)=2^r.phase*A := by rw [←Nat.mul_add,aeq]
  have seq : 3^r.odds*81+3^r.odds*(A-81)=3^(4+7*q+r.odds)*m := by
    rw [←Nat.mul_add,aeq,pow_add]; dsimp [A]; ring
  have p' : P (2^r.phase*A-17) ↔ P (3^r.loss*X-r.center) := by
    rw [←exp]; convert p using 2 <;> omega
  have z := joinLabels hp _ _ _ _ k merge
  change P (3^r.loss*r.seed-r.center+3^r.loss*2^r.bits*k) ↔ P (r.seed-r.donor+2^r.bits*k) at z
  have jeq : 3^r.loss*r.seed+3^r.loss*2^r.bits*k=3^r.loss*X := by rw [Nat.mul_assoc,←Nat.mul_add,decomp]
  have z' : P (3^r.loss*X-r.center) ↔ P (X-r.donor) := by convert z using 2 <;> omega
  exact start.trans (l.trans (p'.trans z'))

def preLength (donor : ℕ) : ℕ := if donor=5 then 0 else if donor=7 then 1 else 2

private theorem ordinaryOdd {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a b : ℕ) (odd : a%2=1) (eq : 3*a+1=2*b) : P a ↔ P b := by
  have hn : ¬Even a := by rintro ⟨n,he⟩; omega
  simpa [shortcutStep, hn, eq] using hp a

private theorem preFive {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {donor M : ℕ} (ad : donor=5 ∨ donor=7 ∨ donor=10) (hm : 10 ≤ M) :
    P (2^(preLength donor)*M-5) ↔ P (3^(preLength donor)*M-donor) := by
  rcases ad with rfl|rfl|rfl
  · rfl
  · change P (2*M-5) ↔ P (3*M-7)
    exact ordinaryOdd hp _ _ (by omega) (by omega)
  · change P (4*M-5) ↔ P (9*M-10)
    exact (ordinaryOdd hp (4*M-5) (6*M-7) (by omega) (by omega)).trans
      (ordinaryOdd hp _ _ (by omega) (by omega))

/-- Rewind the -5 cycle to a positive point paid by the original interval.
The hypothesis on exponents controls the orbit size uniformly over m. -/
theorem payPreFive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {j h exponent donor m : ℕ} (hm : 0 < m) (nn : input j+1=2^h*m)
    (ad : donor=5 ∨ donor=7 ∨ donor=10)
    (space : preLength donor+4 ≤ exponent)
    (cap : 3*((exponent-preLength donor)/2)+preLength donor+2*((exponent-preLength donor)%2)+2 ≤ h)
    (merged : P (input j) ↔ P (3^exponent*m-donor))
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  let i := preLength donor
  let a := (exponent-i)/2
  let r := (exponent-i)%2
  let M := 2^i*3^r*m
  have decomp : exponent=2*a+r+i := by dsimp [a,r,i]; omega
  have len : 2 ≤ a := by dsimp [a,i]; omega
  have Mpos : 0<M := by dsimp [M]; positivity
  have npre : 10 ≤ 3^(2*a+r)*m := by
    have large : 3^3 ≤ (3:ℕ)^(2*a+r) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (show 10 ≤ 3^3 by decide).trans (large.trans (Nat.le_mul_of_pos_right _ hm))
  have enter := preFive hp ad npre
  have hdiv : 3^i*(3^(2*a+r)*m)=3^exponent*m := by
    conv_rhs => rw [decomp,pow_add]
    ring
  have join : 2^i*(3^(2*a+r)*m)=9^a*M := by
    dsimp [M]; rw [pow_add,pow_mul]; norm_num; ring
  change P (2^i*(3^(2*a+r)*m)-5) ↔ P (3^i*(3^(2*a+r)*m)-donor) at enter
  rw [hdiv,join] at enter
  have iter := shortcut_signedFive_periods_of_positive (n:=a) (by omega) Mpos
  have step := along hp (2^(3*a)*M-5) (3*a)
  rw [iter] at step
  simp only [pow_mul,show (2:ℕ)^3=8 by decide,show (3:ℕ)^2=9 by decide] at step
  have radius : 4*(8^a*M) ≤  input j+1 := by
    rw [nn]
    have split : r<2 := Nat.mod_lt _ (by decide)
    have small : (3:ℕ)^r ≤ 2^(2*r) := by
      rcases (show r=0 ∨ r=1 by omega) with e|e <;> rw [e] <;> decide
    have power : 4*(8^a*M) ≤ 2^(3*a+i+2*r+2)*m := by
      calc 4*(8^a*M) = (2^(3*a+i+2)*m)*3^r := by
             dsimp [M]; rw [pow_add,pow_add,pow_mul]; norm_num; ring
           _ ≤ (2^(3*a+i+2)*m)*2^(2*r) := Nat.mul_le_mul_left _ small
           _ = 2^(3*a+i+2*r+2)*m := by
             rw [show 3*a+i+2*r+2=3*a+i+2+(2*r) by omega,pow_add]; ring
    exact power.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) cap))
  have lower : 8 ≤ 8^a*M :=
    (show 8 ≤ 8^a by simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0<(8:ℕ)) (by omega : 1 ≤ a))).trans
      (Nat.le_mul_of_pos_right _ Mpos)
  have base : 11*(input j+1) ≤ residualParent13 j := by unfold input residualParent13; omega
  have zpos : 0<8^a*M-5 := by omega
  have zfee : 38*(8^a*M-5)<residualParent13 j := by omega
  have original := TriplingInitialInterval38.initial_interval hp hw below zpos
    (zfee.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have paid := merged.trans (enter.symm.trans (step.symm.trans original))
  let t := 3015671397721735913997+4786794979138807529472*j
  have first : 96787+147456*t=residualParent13 j := by unfold residualParent13; dsimp [t]; omega
  have last : 27*(319+486*t)=input j := by unfold input; dsimp [t]; omega
  have equivalent := triplingClockThirteenDepthZeroPhaseThreeSingleLabel hp hw t (first ▸ below)
  rw [first,last] at equivalent
  exact equivalent.mpr paid


/-- Certificates numbered 0–10 select a bounded-width class at each height.
The second eleven select the narrower exact-valuation-two side. -/
private def slot (h : ℕ) (hard : Bool) : Fin 22 :=
  ⟨(h-2)%11+(if hard then 11 else 0), by cases hard <;> simp <;> omega⟩

def bits (h : ℕ) (hard : Bool) : ℕ := (table (slot h hard)).bits
def residue (h : ℕ) (hard : Bool) : ℕ := (table (slot h hard)).residue
def coefficient (h : ℕ) (hard : Bool) : ℕ := 3^(4+7*((h-2)/11)+(table (slot h hard)).odds)

private theorem arithmeticBudget (i : Fin 22) (q : ℕ) (height : 54 ≤ 2+11*q+(table i).phase) :
    let r := table i
    let e := 4+7*q+r.odds-r.loss
    r.loss ≤ 4+7*q+r.odds ∧ (r.donor=5 ∨ r.donor=7 ∨ r.donor=10) ∧
    preLength r.donor+4 ≤ e ∧
    3*((e-preLength r.donor)/2)+preLength r.donor+2*((e-preLength r.donor)%2)+2 ≤ 2+11*q+r.phase := by
  fin_cases i <;> norm_num [table,preLength] at * <;> omega

private theorem slotPhase (h : ℕ) (hard : Bool) : (table (slot h hard)).phase=(h-2)%11 := by
  have e := (checked (slot h hard)).1
  rw [e]; cases hard <;> simp [slot]

theorem width (h : ℕ) (hard : Bool) : 1 ≤ bits h hard ∧ bits h hard ≤ (if hard then 12 else 11) ∧
    Odd (residue h hard) ∧ residue h hard<2^(bits h hard) := by
  have tab : ∀ i : Fin 22, 1 ≤ (table i).bits ∧
      (table i).bits ≤ (if i.val<11 then 11 else 12) ∧ Odd (table i).residue ∧
      (table i).residue<2^(table i).bits := by decide +kernel
  have h0 := tab (slot h hard)
  change 1 ≤ (table (slot h hard)).bits ∧ _ at h0
  cases hard <;> simpa [bits,residue,slot,Nat.mod_lt _ (by decide : 0<11)] using h0

theorem agreementAt {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j h m : ℕ) (hard : Bool) (hh : 54 ≤ h) (hm : 0 < m)
    (height : input j+1=2^h*m) (hit : (coefficient h hard*m)%2^(bits h hard)=residue h hard)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  let q := (h-2)/11
  let i := slot h hard
  have exactH : 2+11*q+(table i).phase=h := by rw [show (table i).phase=(h-2)%11 from slotPhase _ _]; dsimp [q]; omega
  have height' : input j+1=2^(2+11*q+(table i).phase)*m := by rw [exactH]; exact height
  obtain ⟨ok,donor,buffer,fee⟩ := arithmeticBudget i q (by rw [exactH]; exact hh)
  apply payPreFive hp hw hm height' donor buffer fee _ below
  exact phaseDonor hp hw i q j m hm ok height' hit below

#print axioms agreementAt
/-- Make a nonnegative hit on an affine progression at any binary precision.
The common CRT representative may be raised before taking the two quotients. -/
private theorem liftCongruence (A D k r : ℕ) (odd : Odd D) :
    ∃ j v : ℕ, A+D*j=r+2^k*v := by
  let K := 2^k
  have cop : D.Coprime K := odd.coprime_two_right.pow_right k
  let z := Nat.chineseRemainder cop A r
  let pad := D*K*(A+r+1)
  let y := z.val+pad
  have hd : 0<D := odd.pos
  have hk : 0<K := by dsimp [K]; positivity
  have hp : 0<D*K := Nat.mul_pos hd hk
  have high : A+r+1 ≤ y := by
    exact (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_add_left _ _)
  have da : D∣pad := ⟨K*(A+r+1),by dsimp [pad]; ring⟩
  have dk : K∣pad := ⟨D*(A+r+1),by dsimp [pad]; ring⟩
  have modD : y ≡ A [MOD D] := by
    change (z.val+pad)%D=A%D
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd da,Nat.add_zero,Nat.mod_mod]; exact z.property.1
  have modK : y ≡ r [MOD K] := by
    change (z.val+pad)%K=r%K
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dk,Nat.add_zero,Nat.mod_mod]; exact z.property.2
  obtain ⟨j,hj⟩ := modD.symm.dvd'
  obtain ⟨v,hv⟩ := modK.symm.dvd'
  exact ⟨j,v,by change A+D*j=r+K*v; omega⟩

/-- Uniform arithmetic progression at an exact physical height, with a prescribed
odd multiplicative residue of the cofactor. -/
private theorem liftCrest {h k C r : ℕ} (height : 54 ≤ h) (bits : 1 ≤ k)
    (oddC : Odd C) (oddR : Odd r) :
    ∃ j₀ : ℕ, ∀ t : ℕ, ∃ m : ℕ, Odd m ∧
      2196667297+3486784401*(j₀+2^(h-54+k)*t)=2^(h-54)*m ∧
      (C*m)%2^k=r%2^k := by
  let H := h-54
  let D := 3486784401
  obtain ⟨u,v,cu⟩ := liftCongruence 0 C k r oddC
  rw [Nat.zero_add] at cu
  obtain ⟨j₀,z,ray⟩ := liftCongruence 2196667297 D (H+k) (2^H*u) (by decide)
  have even : 2∣2^k := Nat.pow_dvd_pow 2 bits
  have coOdd : u%2=1 := by
    have modTwo := congrArg (fun x : ℕ => x%2) cu
    simpa only [Nat.add_mod,Nat.mul_mod, Nat.odd_iff.mp oddC,Nat.odd_iff.mp oddR,
      Nat.mod_eq_zero_of_dvd even,Nat.zero_mul,Nat.zero_mod,Nat.one_mul,Nat.add_zero,Nat.mod_mod,Nat.one_mod] using modTwo
  refine ⟨j₀,fun t => ?_⟩
  let m := u+2^k*(z+D*t)
  refine ⟨m,Nat.odd_iff.mpr ?_,?_,?_⟩
  · dsimp [m]; rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd even,zero_mul,Nat.zero_mod,Nat.add_zero,coOdd]
  · change 2196667297+D*(j₀+2^(H+k)*t)=2^H*m
    calc 2196667297+D*(j₀+2^(H+k)*t) = (2196667297+D*j₀)+D*2^(H+k)*t := by ring
         _ = 2^H*m := by rw [ray,pow_add]; dsimp [m]; ring
  · change (C*(u+2^k*(z+D*t)))%2^k=r%2^k
    rw [show C*(u+2^k*(z+D*t)) = C*u+2^k*(C*(z+D*t)) by ring,cu,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]


private theorem powThree8 (e : ℕ) : (3:ℕ)^e ≡ 3^(e%2) [MOD 8] := by
  conv_lhs => rw [show e=e%2+2*(e/2) by omega,pow_add,pow_mul]
  simpa using (Nat.ModEq.refl (3^(e%2))).mul
    ((show (3:ℕ)^2 ≡ 1 [MOD 8] from by decide).pow (e/2))

theorem hardSide (h m : ℕ) (hh : 54 ≤ h)
    (hit : (coefficient h true*m)%2^(bits h true)=residue h true) : (3^(h-1)*m)%8=5 := by
  let s := slot h true
  let q := (h-2)/11
  let r := table s
  let n := 4+7*q+r.odds
  let band := 3^(1+r.phase)*3^(4+r.odds)
  have ht : ∀ i : Fin 22, 11 ≤ i.val → 8∣2^(table i).bits ∧
      (3^(1+(table i).phase)*3^(4+(table i).odds)*(table i).residue)%8=5 := by decide +kernel
  have ix : 11 ≤ s.val := by simp [s,slot]
  obtain ⟨div,tab⟩ := ht s ix
  have congr : 3^n*m ≡ r.residue [MOD 8] := Nat.ModEq.of_dvd div
    (show coefficient h true*m ≡ residue h true [MOD 2^(bits h true)] by
      change (coefficient h true*m)%2^(bits h true)=(residue h true)%2^(bits h true)
      rw [Nat.mod_eq_of_lt (width h true).2.2.2]; exact hit)
  have hh' : 2+11*q+r.phase=h := by
    rw [show r.phase=(h-2)%11 from slotPhase _ _]; dsimp [q]; omega
  have same : (h-1)%2=((1+r.phase)+(4+r.odds)+n)%2 := by dsimp [n]; omega
  have factor : 3^(h-1) ≡ band*3^n [MOD 8] := by
    change 3^(h-1) ≡ 3^(1+r.phase)*3^(4+r.odds)*3^n [MOD 8]
    rw [←pow_add,←pow_add]
    exact (powThree8 _).trans ((same ▸ (powThree8 _).symm))
  have chain : 3^(h-1)*m ≡ band*r.residue [MOD 8] := by
    exact (factor.mul_right m).trans (by simpa only [Nat.mul_assoc] using congr.mul_left band)
  exact Eq.trans (show (3^(h-1)*m)%8=(band*r.residue)%8 from chain) tab

theorem everyHeight (h : ℕ) (hh : 54 ≤ h) (hard : Bool) :
    ∃ j₀ : ℕ, ∀ t : ℕ, ∃ m : ℕ, Odd m ∧
      input (j₀+2^(h-54+bits h hard)*t)+1=2^h*m ∧
      (hard=true → (3^(h-1)*m)%8=5) ∧
      ∀ {P : ℕ→Prop} {W : ℕ→ℕ}, (∀ n,P n ↔ P (shortcutStep n)) →
        TriplingRaisedWeightCompatible W →
        TriplingAgreementBelowWith W P (residualParent13 (j₀+2^(h-54+bits h hard)*t)) →
        (P (residualParent13 (j₀+2^(h-54+bits h hard)*t)) ↔
         P (9*residualParent13 (j₀+2^(h-54+bits h hard)*t)-1)) := by
  have dim := width h hard
  have coeff : Odd (coefficient h hard) := (by decide : Odd 3).pow
  obtain ⟨j₀,family⟩ := liftCrest hh dim.1 coeff dim.2.2.1
  refine ⟨j₀,fun t => ?_⟩
  obtain ⟨m,hm,scaled,hit⟩ := family t
  rw [Nat.mod_eq_of_lt dim.2.2.2] at hit
  let j := j₀+2^(h-54+bits h hard)*t
  have eq : input j+1=2^h*m := by
    calc input j+1 = 2^54*(2196667297+3486784401*j) := by unfold input; omega
         _ = 2^54*(2^(h-54)*m) := congrArg (fun x => 2^54*x) scaled
         _ = 2^h*m := by rw [←Nat.mul_assoc,←pow_add,show 54+(h-54)=h by omega]
  refine ⟨m,hm,eq,?_,?_⟩
  · rintro rfl; exact hardSide h m hh hit
  · intro P W hp hw below
    exact agreementAt hp hw j h m hard hh hm.pos eq hit below

#print axioms everyHeight
end CollatzConjecture.TriplingClockThirteenFiniteWidth
