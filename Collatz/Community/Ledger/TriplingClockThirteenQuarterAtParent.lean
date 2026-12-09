import Mathlib
import Collatz.Community.Ledger.TriplingClockThirteenQuarterTariff
import Collatz.Community.Ledger.TriplingWholeClockThirteenJoint
import Collatz.Community.Ledger.TriplingIntervalChargedExcept

/-! The eight original-light low-clock contacts are settled at the already
landed joint rank V, directly at the outer parent. Its high helper need not be
cheaper than that parent. Each route ends within the genuine V interval.
Here V is TriplingClockThirteenJointRank.rank W, and R is the six-ray and
old-heavy extension TriplingClockThirteenQuarterTariff.rank W. Theorems atJoint
and onEight use V. Theorems contactAtSix and wholeClockAtSix use R and its
own Below at the physical parent. The theorem jointBelowOfSix transfers the
old V comparison bank by strong induction. The every-original-compatible-W
clock-thirteen count remains 70/80. -/
namespace CollatzConjecture.TriplingClockThirteenQuarterAtParent
open TriplingIntervalChargedExcept TriplingIncomingQuarterDescent
open private walk_label from Collatz.Community.Ledger.TriplingIntervalChargedExcept
open private seed dy digit linear from Collatz.Community.Ledger.TriplingClockThirteenQuarterTariff

private def site (h : ℕ) : Form := match h with
  | 1 => (46683493236735,56358560858112)
  | 2 => (33927440367615,169075682574336)
  | 3 => (268406884925439,507227047723008)
  | 4 => (873739575623679,1521681143169024)
  | 5 => (3303419754840063,4565043429507072)
  | 6 => (11512983453171711,13695130288521216)
  | 7 => (30674894144929791,41085390865563648)
  | _ => (100503151048130559,123256172596690944)

private def word (h : ℕ) : String := match h with
  | 1 => ""
  | 2 => ""
  | 3 => ""
  | 4 => "ODDDDIIDIIDDIIRHI"
  | 5 => "ODGOHHIDIIGHOHOOOOHODDIIIRHHHIII"
  | 6 => "ODDIDDDDDIDDIIIRHHHR"
  | 7 => "ODGOHHIDIIGHOHOOOOHOOOHHHOOOOHOHHORDIDIDIIDIIDIIDIIDIIDIIDDDIDROOHHOHHIDDDDDIIIIIDIDDIIRHI"
  | _ => "OOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIDDIIRHHOH"

private def ops (s : String) : List ℕ := s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private def step (h : ℕ) := 9*dy h
private def cheap (h : ℕ) (z : Form) :=
  lightS [] z && avoids z 2097152 0 && avoids z 147456 96787 &&
    decide (z.1 < seed h ∧ z.2 ≤ step h)

private def passes (h : ℕ) : Bool :=
  match walk (cheap h) (site h) (ops (word h)) with
  | none => false
  | some y => decide (0 < y.1 ∧ 38*y.1 < seed h ∧ 38*y.2 ≤ step h)

private def valid (h : ℕ) : Prop :=
  let K := 3^(h+1)
  let A := 2^(h+8)
  K*(81*seed h+258)+5*A = 32*A*(4*((site h).1+1)) ∧
  K*81*step h = 32*A*(4*(site h).2) ∧ passes h=true
private instance (h : ℕ) : Decidable (valid h) := by unfold valid;infer_instance
private theorem verified : ∀ i : Fin 8, valid (i.val+1) := by decide +kernel

private theorem resolve {h b c t U v : ℕ} (x : Contact h t b c) (dc : c=2^21*U)
    (cl : 3^24*U=1+8192*v) (od : Odd v) (hi : h ≤ 8) :
    ∃ j, b=seed h+step h*j ∧ c/4-1=value (site h) j ∧ passes h=true := by
  let i : Fin 8 := ⟨h-1,by omega⟩
  have eh : i.val+1=h := by have lo:=x.1;dsimp [i];omega
  obtain ⟨base,slope,ok⟩ := eh ▸ verified i
  let K := 3^(h+1)
  let A := 2^(h+8)
  let z := site h
  change K*(81*seed h+258)+5*A=32*A*(4*(z.1+1)) at base
  change K*81*step h=32*A*(4*z.2) at slope
  have residue : b%step h=seed h := digit x dc cl od hi
  let j := b/step h
  have repr : b=seed h+step h*j := by rw [←residue];exact (Nat.mod_add_div ..).symm
  have lin := linear x
  change K*(81*b+258)+5*A=32*A*c at lin
  have eq : 32*A*c=32*A*(4*(value z j+1)) := calc
    _ = K*(81*seed h+258)+5*A+(K*81*step h)*j := by rw [←lin,repr];ring
    _ = _ := by rw [base,slope];unfold value;ring
  have cr : c=4*(value z j+1) := Nat.eq_of_mul_eq_mul_left (by dsimp [A];positivity) eq
  refine ⟨j,repr,?_,ok⟩
  change c/4-1=value z j
  rw [cr,Nat.mul_div_cancel_left _ (by decide : 0 < 4),Nat.add_sub_cancel]

private theorem pricedWord {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {b h : ℕ} (j : ℕ) (repr : b=seed h+step h*j)
    (ok : passes h=true) (below : TriplingAgreementBelowWith (TriplingClockThirteenJointRank.rank W) P b) :
    P (value (site h) j) ↔ P 1 := by
  have floor := TriplingClockThirteenJointRank.floor hw b
  unfold passes at ok
  cases run : walk (cheap h) (site h) (ops (word h)) with
  | none => simp [run] at ok
  | some y =>
    rw [run] at ok
    obtain ⟨pos,bs,ss⟩ := of_decide_eq_true ok
    have bound : 38*value y j < b := by
      rw [repr];unfold value;rw [Nat.mul_add,←Nat.mul_assoc]
      exact Nat.add_lt_add_of_lt_of_le bs (Nat.mul_le_mul_right j ss)
    apply Iff.trans _ (TriplingClockThirteenJointRank.initial_interval hp hw below
      (pos.trans_le (Nat.le_add_right ..)) (bound.trans_le floor))
    apply walk_label hp _ _ _ _ run
    intro z zp za allow
    simp only [cheap,Bool.and_eq_true,decide_eq_true_eq] at allow
    obtain ⟨⟨⟨lit,hi⟩,lo⟩,bs,ss⟩ := allow
    have old := lightS_sound (compatibleExcept_of_compatible [] hw) lit j
    have nprice : TriplingClockThirteenJointRank.rank W (value z j) ≤ value z j := by
      unfold TriplingClockThirteenJointRank.rank TriplingClockThirteenJointRank.multiplier
      simp only [avoids_sound hi j,avoids_sound lo j,ite_false,one_mul]
      exact max_le old le_rfl
    have cost : value z j < b := by
      rw [repr];exact Nat.add_lt_add_of_lt_of_le bs (Nat.mul_le_mul_right j ss)
    exact below _ zp za (nprice.trans_lt (cost.trans_le floor))

private theorem strip {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (d u : ℕ) :
    P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

theorem onEight {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {h b c t U v : ℕ} (x : Contact h t b c)
    (dc : c=2^21*U) (cl : 3^24*U=1+8192*v) (od : Odd v) (hi : h ≤ 8) (small : c < b)
    (below : TriplingAgreementBelowWith (TriplingClockThirteenJointRank.rank W) P b) :
    P b ↔ P (9*b-1) := by
  obtain ⟨j,repr,siteEq,pass⟩ := resolve x dc cl od hi
  have right := pricedWord hp hw j repr pass below
  rw [←siteEq] at right
  have pos : 0 < U := by by_contra! bad; rw [show U=0 by omega,mul_zero] at cl;omega
  have label := TriplingClockThirteenParentBudget.upper_iff_quarter hp (d:=21)
    (by decide) pos od cl
  rw [←dc] at label
  have ratio : 38*U < c := by rw [dc];exact Nat.mul_lt_mul_of_pos_right (by decide : 38 < 2^21) pos
  have left := TriplingClockThirteenJointRank.initial_interval hp hw below pos
    ((ratio.trans small).trans_le (TriplingClockThirteenJointRank.floor hw b))
  have initial := strip hp 21 U
  rw [←dc] at initial
  exact (sameComparison hp x).mpr ((initial.trans left).trans (label.trans right).symm)

/-- Any originally heavy parent pays both of its own compared labels. -/
theorem heavy {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {b : ℕ} (pos : 0 < b) (marked : b < extendedTriplingWeight b)
    (below : TriplingAgreementBelowWith (TriplingClockThirteenJointRank.rank W) P b) :
    P b ↔ P (9*b-1) := by
  have dichotomy : extendedTriplingWeight b=b ∨ extendedTriplingWeight b=1048576*b := by
    unfold extendedTriplingWeight
    split_ifs <;> simp
  have large := dichotomy.resolve_left (ne_of_gt marked)
  have fund := (hw.1 b).trans (TriplingClockThirteenJointRank.dominates W b)
  rw [large] at fund
  exact (TriplingClockThirteenJointRank.initial_interval hp hw below pos
    (by clear * -fund pos;omega)).trans (TriplingClockThirteenJointRank.initial_interval hp hw below
      (n:=9*b-1) (by clear * -pos;omega) (by clear * -fund pos;omega)).symm

/-- The actual right-quarter caller, every height, under V at the outer parent. -/
theorem atJoint {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {h b c t U v : ℕ} (x : Contact h t b c)
    (dc : c=2^21*U) (cl : 3^24*U=1+8192*v) (od : Odd v) (fits : TriplingLowSecondaryQuarterFits b c)
    (below : TriplingAgreementBelowWith (TriplingClockThirteenJointRank.rank W) P b) :
    P b ↔ P (9*b-1) := by
  by_cases ex : b < extendedTriplingWeight b
  · exact heavy hp hw (by have e:=x.2.2.1;clear * -e;omega) ex below
  have less : c < extendedTriplingWeight b := fits.elim
    (fun p => (Nat.le_mul_of_pos_left _ (by decide : 0 < 1048576)).trans_lt p) (fun p => p.1)
  have sm := less.trans_le (Nat.le_of_not_gt ex)
  have hi : h ≤ 8 := by
    by_contra! bad
    have gt := priceAbove (N:=1) x (show 9 ≤ h by omega) (by decide)
    clear * -sm gt
    omega
  exact onEight hp hw x dc cl od hi sm below

#print axioms onEight
#print axioms atJoint
/-! Strong induction on the earlier price supplies every old comparison
below the new parent budget, provided each repriced base has an old-rank proof. -/
theorem recoverOld {P : ℕ→Prop} {U V : ℕ→ℕ} {B : ℕ}
    (closed : ∀ n,0 < n → n%9=1 → U n < V n → TriplingAgreementBelowWith U P n → (P n ↔ P (9*n-1)))
    (below : TriplingAgreementBelowWith V P B) :
    ∀ n, 0 < n → n%9=1 → U n < V B → (P n ↔ P (9*n-1)) := by
  have atPrice (k : ℕ) : ∀ n, U n=k → 0 < n → n%9=1 → k < V B → (P n ↔ P (9*n-1)) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro n repr pos adm affordable
      by_cases direct : V n < V B
      · exact below n pos adm direct
      have old := repr.le.trans_lt affordable
      apply closed n pos adm (old.trans_le (Nat.le_of_not_lt direct))
      intro c cp ca fee
      have ck := fee.trans_le repr.le
      exact ih (U c) ck c rfl cp ca (ck.trans affordable)
  exact fun n p a cost => atPrice (U n) n rfl p a cost

theorem transferOriginal {P : ℕ→Prop} {U V : ℕ→ℕ} {B : ℕ}
    (up : U B ≤ V B)
    (closed : ∀ n,0 < n → n%9=1 → U n < V n → TriplingAgreementBelowWith U P n → (P n ↔ P (9*n-1)))
    (below : TriplingAgreementBelowWith V P B) : TriplingAgreementBelowWith U P B :=
  fun c cp ca cost => recoverOld closed below c cp ca (cost.trans_le up)
open private feeAt from Collatz.Community.Ledger.TriplingClockThirteenQuarterTariff

private structure Lifts where
  t : Form
  u : Form
  v : Form

private def lifts : ℕ → Lifts
  | 1 => ⟨(663943014922467,801543976648704),(89041697,107495424),(3069824854881793,3706040377703682)⟩
  | 2 => ⟨(160841198779809,801543976648704),(64711457,322486272),(2231009131533223,11118121133111046)⟩
  | 3 => ⟨(424149151487115,801543976648704),(511945505,967458816),(17649967246176937,33354363399333138)⟩
  | 4 => ⟨(460241422550745,801543976648704),(1666525985,2902376448),(57455586117809077,100063090197999414)⟩
  | 5 => ⟨(580024319094003,801543976648704),(6300773153,8707129344),(217227104623256701,300189270593998242)⟩
  | 6 => ⟨(673828021036113,801543976648704),(21959273249,26121388032),(757073652975426379,900567811781994726)⟩
  | 7 => ⟨(598443293789211,801543976648704),(58507717409,78364164096),(2017127381394678259,2701703435345984178)⟩
  | _ => ⟨(653579400201225,801543976648704),(191694547745,235092492288),(6608911409369540257,8105110306037952534)⟩

private def liftTest (h : ℕ) : Prop :=
  let z := lifts h
  let A := 2^(h+8)
  let K := 3^(h+1)
  seed h%9=1 ∧ step h%9=0 ∧ z.t.1%2=1 ∧ z.t.2%2=0 ∧ z.v.1%2=1 ∧ z.v.2%2=0 ∧
  A*z.t.1=81*seed h+258 ∧ A*z.t.2=81*step h ∧
  32*(2^21*z.u.1)=K*z.t.1+5 ∧ 32*(2^21*z.u.2)=K*z.t.2 ∧
  3^24*z.u.1=1+8192*z.v.1 ∧ 3^24*z.u.2=8192*z.v.2 ∧
  2^21*z.u.1 < seed h ∧ 2^21*z.u.2 ≤ step h
private instance (h : ℕ) : Decidable (liftTest h) := by unfold liftTest;infer_instance
private theorem liftsChecked : ∀ i : Fin 8, liftTest (i.val+1) := by decide +kernel

private theorem fromRay {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {h b : ℕ} (lo : 1 ≤ h) (hi : h ≤ 8)
    (res : b%step h=seed h) (below : TriplingAgreementBelowWith (TriplingClockThirteenJointRank.rank W) P b) :
    P b ↔ P (9*b-1) := by
  let i : Fin 8 := ⟨h-1,by omega⟩
  have eq : i.val+1=h := by dsimp [i];omega
  obtain ⟨bd,bs,t₀,t₁,v₀,v₁,bt,bt',ct,ct',cl,cl',a,da⟩ := eq ▸ liftsChecked i
  let z := lifts h
  let A := 2^(h+8)
  let K := 3^(h+1)
  let j := b/step h
  have repr : b=seed h+step h*j := by rw [←res];exact (Nat.mod_add_div _ _).symm
  have modValue {y : Form} {m r : ℕ} (base : y.1%m=r) (slope : y.2%m=0) : value y j%m=r := by
    unfold value
    rw [Nat.add_mod,Nat.mul_mod,slope,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,base]
  have tc : Contact h (value z.t j) b (2^21*value z.u j) := by
    refine ⟨lo,Nat.odd_iff.mpr (modValue t₀ t₁),?_,?_,?_⟩
    · rw [repr];exact modValue (y:=(seed h,step h)) bd bs
    · change A*z.t.1=81*seed h+258 at bt
      change A*z.t.2=81*step h at bt'
      change 81*b+258=A*value z.t j
      rw [repr]; unfold value
      rw [Nat.mul_add A,←Nat.mul_assoc,bt,bt'];ring
    · change 32*(2^21*z.u.1)=K*z.t.1+5 at ct
      change 32*(2^21*z.u.2)=K*z.t.2 at ct'
      change 32*(2^21*value z.u j)=K*value z.t j+5
      calc
        _ = 32*(2^21*z.u.1)+(32*(2^21*z.u.2))*j := by unfold value;ring
        _ = _ := by rw [ct,ct']; unfold value;ring
  have phys : 3^24*value z.u j=1+8192*value z.v j := by
    change 3^24*z.u.1=1+8192*z.v.1 at cl
    change 3^24*z.u.2=8192*z.v.2 at cl'
    unfold value
    rw [Nat.mul_add (3^24),←Nat.mul_assoc,cl,cl'];ring
  have cheaper : 2^21*value z.u j < b := by
    rw [repr];unfold value;rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right j da)
  exact onEight hp hw tc rfl phys (Nat.odd_iff.mpr (modValue v₀ v₁)) hi cheaper below

private theorem raisedSites {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) (b : ℕ) (pos : 0 < b) (_ : b%9=1)
    (raised : TriplingClockThirteenJointRank.rank W b < TriplingClockThirteenQuarterTariff.rank W b)
    (below : TriplingAgreementBelowWith (TriplingClockThirteenJointRank.rank W) P b) : P b ↔ P (9*b-1) := by
  by_cases marked : b < extendedTriplingWeight b
  · exact heavy hp hw pos marked below
  have hit : 1 < TriplingClockThirteenQuarterTariff.tariff b := by
    by_contra! no
    have extra := (Nat.mul_le_mul_right b no).trans (by simpa only [one_mul] using TriplingClockThirteenJointRank.floor hw b)
    have off : ¬(b%4=2 ∧ b < extendedTriplingWeight b) := fun h => marked h.2
    unfold TriplingClockThirteenQuarterTariff.rank at raised
    rw [ite_eq_right off,max_eq_left extra,max_eq_left (Nat.zero_le _)] at raised
    exact (lt_irrefl _ raised)
  have atHeight {h : ℕ} (lo : 1 ≤ h) (hi : h ≤ 8) (p : 1 < feeAt b h) : P b ↔ P (9*b-1) := by
    by_cases eq : b%step h=seed h
    · exact fromRay hp hw lo hi eq below
    · change ¬ b%(9*dy h)=seed h at eq
      rw [feeAt,ite_eq_right eq] at p
      exact (lt_irrefl _ p).elim
  unfold TriplingClockThirteenQuarterTariff.tariff at hit
  simp only [lt_max_iff] at hit
  rcases hit with h|h|h|h|h|h <;> exact atHeight (by decide) (by decide) h

/-- Transport the complete original joint-rank induction data to the outer
six-ray parent. A second induction discharges exactly the comparisons whose
prices have increased. -/
theorem jointBelowOfSix {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {b : ℕ}
    (below : TriplingAgreementBelowWith (TriplingClockThirteenQuarterTariff.rank W) P b) :
    TriplingAgreementBelowWith (TriplingClockThirteenJointRank.rank W) P b :=
  transferOriginal (U:=TriplingClockThirteenJointRank.rank W) (V:=TriplingClockThirteenQuarterTariff.rank W) (B:=b)
    ((le_max_left ..).trans (le_max_left ..)) (raisedSites hp hw) below

theorem wholeClockAtSix {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {d D u v : ℕ} (phase : D=d+2 ∨ D=d+3)
    (adm : (2^d*u)%9=1) (odd : Odd v) (physical : 3^D*u=1+2^13*v)
    (below : TriplingAgreementBelowWith (TriplingClockThirteenQuarterTariff.rank W) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) :=
  TriplingWholeClockThirteenJoint.agreement hp hw phase adm odd physical (jointBelowOfSix hp hw below)

theorem contactAtSix {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {h b c t U v : ℕ} (x : Contact h t b c)
    (dc : c=2^21*U) (cl : 3^24*U=1+8192*v) (od : Odd v) (fits : TriplingLowSecondaryQuarterFits b c)
    (below : TriplingAgreementBelowWith (TriplingClockThirteenQuarterTariff.rank W) P b) :
    P b ↔ P (9*b-1) := atJoint hp hw x dc cl od fits (jointBelowOfSix hp hw below)

#print axioms recoverOld
#print axioms jointBelowOfSix
#print axioms wholeClockAtSix
#print axioms contactAtSix

open private checked_sound from Collatz.Community.Ledger.TriplingIntervalChargedExcept

/-- If the six-ray price has increased, the site is already solved under
the earlier order. At an unchanged parent the new lower set is contained in
the old one. Thus every single-parent comparison transfers in both directions. -/
theorem comparisonIff {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {B : ℕ} (pos : 0 < B) (adm : B%9=1) :
    (TriplingAgreementBelowWith (TriplingClockThirteenJointRank.rank W) P B → (P B ↔ P (9*B-1))) ↔
    (TriplingAgreementBelowWith (TriplingClockThirteenQuarterTariff.rank W) P B → (P B ↔ P (9*B-1))) := by
  have grows (n : ℕ) : TriplingClockThirteenJointRank.rank W n ≤ TriplingClockThirteenQuarterTariff.rank W n :=
    (le_max_left ..).trans (le_max_left ..)
  refine ⟨fun proved h => proved (jointBelowOfSix hp hw h),?_⟩
  intro proved earlier
  rcases (grows B).lt_or_eq with raised|same
  · exact raisedSites hp hw B pos adm raised earlier
  · apply proved
    intro c cp ca fee
    exact earlier c cp ca ((grows c).trans_lt (fee.trans_le same.ge))

/-- The original joint-rank tree supplies the full numeric factor-38 interval
at the new parent, including points between the old and new cutoffs. -/
theorem intervalAtSix {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {B n : ℕ}
    (below : TriplingAgreementBelowWith (TriplingClockThirteenQuarterTariff.rank W) P B)
    (pos : 0 < n) (room : 38*n < TriplingClockThirteenQuarterTariff.rank W B) : P n ↔ P 1 := by
  have available := recoverOld (raisedSites hp hw) below
  obtain ⟨tree,pass⟩ := TriplingClockThirteenJointTree.existsCertificate
  apply initial_segment_of_integer_descent (N:=n) ?_ n pos le_rfl
  intro x xgt small
  obtain ⟨a,s,k,w,repr,leaf⟩ := TriplingDescentWords.covers_tree tree 2 1 (x-2) pass
  have xe : x=a+s*k := by clear * -repr xgt;omega
  subst x
  apply checked_sound hp _ leaf
  intro z zp za acceptable
  obtain ⟨light,limits⟩ := Bool.and_eq_true_iff.mp acceptable
  let m := TriplingClockThirteenJointTree.cost z
  have fit : m*z.1 ≤ 38*a ∧ m*z.2 ≤ 38*s := of_decide_eq_true limits
  have price : m*value z k ≤ 38*(a+s*k) := by
    simp only [value,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add fit.1 (Nat.mul_le_mul_right k fit.2)
  have bare := lightS_sound (compatibleExcept_of_compatible [] hw) light k
  have one : 1 ≤ m := by unfold m TriplingClockThirteenJointTree.cost;split_ifs <;> decide
  apply available _ zp za
  apply lt_of_le_of_lt _ ((price.trans (Nat.mul_le_mul_left 38 small)).trans_lt room)
  exact max_le (bare.trans (Nat.le_mul_of_pos_left _ one))
    (Nat.mul_le_mul_right _ (TriplingClockThirteenJointRank.costCovers z k))

#print axioms comparisonIff
#print axioms intervalAtSix

end CollatzConjecture.TriplingClockThirteenQuarterAtParent
