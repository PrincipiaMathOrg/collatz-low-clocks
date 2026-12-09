import Mathlib
import Collatz.Community.Ledger.TriplingClockThirteenJointRank
import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.TriplingClockThirteenDepthZeroPhaseTwo
import Collatz.Community.Ledger.TriplingClockThirteenParentBudget
import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture.TriplingWholeClockThirteenJoint
open TriplingAffineRoute TriplingTowerForkRoute TriplingClockThirteenJointRank TriplingClockThirteenJointTree
open private follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute

def safePay (A S : ℕ) (x : Form) : Bool := light x && small A S (cost x) x

def safePlain (a s F den : ℕ) (word : String) : Bool :=
  finish (F*a) (F*s) den (follow (safePay (F*a) (F*s)) (a,s) (digits word))

def safeFork (a s F den : ℕ) (pre left right : String) : Bool :=
  let fee := safePay (F*a) (F*s)
  let doneWord := fun x w => finish (F*a) (F*s) den (follow fee x (digits w))
  match follow fee (a,s) (digits pre) with
  | none => false
  | some x => decide (x.1%2=1 ∧ x.2%2=0) &&
      doneWord ((x.1-1)/2,x.2/2) left && doneWord (2*x.1+1,2*x.2) right

def safe (F den : ℕ) : Cover → ℕ → ℕ → Bool
  | .word w, a, s => safePlain a s F den w
  | .fork p l r, a, s => safeFork a s F den p l r
  | .two l r, a, s => safe F den l a (2*s) && safe F den r (a+s) (2*s)
  | .three l m r, a, s =>
      safe F den l a (3*s) && safe F den m (a+s) (3*s) && safe F den r (a+2*s) (3*s)

open private small_sound finish_sound walk_label test_mod from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem safeFollow_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B Ab Sb k : ℕ}
    (budget : Ab+Sb*k ≤ rank W B) (below : TriplingAgreementBelowWith (rank W) P B)
    {x y : Form} {w : List ℕ} (h : follow (safePay Ab Sb) x w=some y) :
    P (value x k) ↔ P (value y k) := by
  apply walk_label hp _ w x y h
  intro c hc hm paid
  obtain ⟨lc,sz⟩ := Bool.and_eq_true_iff.mp paid
  have strict : cost c*value c k < Ab+Sb*k := small_sound sz k
  have one : 1≤cost c := by unfold cost; split_ifs <;> decide
  apply below _ hc hm
  apply lt_of_le_of_lt _ (strict.trans_le budget)
  apply max_le
  · exact (light_sound hw lc k).trans (Nat.le_mul_of_pos_left _ one)
  · exact Nat.mul_le_mul_right _ (costCovers c k)

private theorem safePlain_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B a s F den k : ℕ} {w : String}
    (h : safePlain a s F den w=true) (budget : F*(a+s*k) ≤ rank W B)
    (below : TriplingAgreementBelowWith (rank W) P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  obtain ⟨x,hx,pos,fee⟩ := finish_sound h k
  exact ⟨value x k,pos,fee,safeFollow_label hp hw budget below hx⟩

private theorem safeFork_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B a s F den k : ℕ}
    {pre wa wb : String}
    (h : safeFork a s F den pre wa wb=true) (budget : F*(a+s*k) ≤ rank W B)
    (below : TriplingAgreementBelowWith (rank W) P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  unfold safeFork at h
  cases hx : follow (safePay (F*a) (F*s)) (a,s) (digits pre) with
  | none => simp [hx] at h
  | some x =>
    simp only [hx,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨odd,even⟩,fa⟩,fb⟩ := h
    have first : P (a+s*k) ↔ P (value x k) := safeFollow_label hp hw budget below hx
    have vodd : value x k%2=1 := test_mod x.1 x.2 k 2 1 odd even
    obtain ⟨ya,hya,posa,feea⟩ := finish_sound fa k
    obtain ⟨yb,hyb,posb,feeb⟩ := finish_sound fb k
    have la := safeFollow_label hp hw budget below hya
    have lb := safeFollow_label hp hw budget below hyb
    have va : value ((x.1-1)/2,x.2/2) k=(value x k-1)/2 := by
      change (x.1-1)/2+x.2/2*k=(x.1+x.2*k-1)/2
      have hs : x.2*k=2*(x.2/2*k) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]
      rw [hs]; omega
    have vb : value (2*x.1+1,2*x.2) k=2*value x k+1 := by
      change 2*x.1+1+2*x.2*k=2*(x.1+x.2*k)+1
      ring
    rw [va] at la
    rw [vb] at lb
    rcases tower_fork hp vodd with t|t
    · exact ⟨value ya k,posa,feea,first.trans (t.trans la)⟩
    · exact ⟨value yb k,posb,feeb,first.trans (t.trans lb)⟩

theorem safeCover_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B F den : ℕ}
    (below : TriplingAgreementBelowWith (rank W) P B)
    (t : Cover) (a s k : ℕ) (h : safe F den t a s=true) (budget : F*(a+s*k) ≤ rank W B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  induction t generalizing a s k with
  | word w =>
    simp only [safe] at h
    exact safePlain_sound hp hw h budget below
  | fork p wa wb =>
    simp only [safe] at h
    exact safeFork_sound hp hw h budget below
  | two l r hl hr =>
    simp only [safe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
    rcases e with e|e
    · have eq : a+s*k=a+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1 budget
    · have eq : a+s*k=a+s+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget
  | three l m r hl hm hr =>
    simp only [safe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1.1 budget
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hm _ _ _ h.1.2 budget
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget


private structure Arm where
  site : EarlySignedAffine
  times : ℕ × ℕ
  fee : ℕ
  cover : Cover

private structure Row where
  d : ℕ
  D : ℕ
  seed : ℕ
  low : Arm
  up : Arm

private def row (i : Fin 40) : Row := match i.val with
  | 0 => ⟨1,3,113171,⟨⟨113171,147456⟩,(1,0),2,.two (.two (.word "OOHHOOHOHOHOHGOHHIDIDDIDDDDIIIIRHHHH") (.word "OOHHOOHOHOHODDIDDIDROOHHHOHGIDDIDIRHOR")) (.word "OOHHOOHOHOHODDIDDIDROOHHHOHGIDDIDIRHOR")⟩,⟨⟨373,486⟩,(14,0),39,.word ""⟩⟩
  | 1 => ⟨1,4,125105,⟨⟨5567,6561⟩,(15,0),39,.word ""⟩,⟨⟨4948,5832⟩,(12,0),39,.word ""⟩⟩
  | 2 => ⟨2,4,59569,⟨⟨59569,147456⟩,(2,0),4,.word "OHOHHHOHOOHOH"⟩,⟨⟨59568,147456⟩,(16,14),4,.word "HHHH"⟩⟩
  | 3 => ⟨2,5,63547,⟨⟨5655,13122⟩,(16,1),39,.word ""⟩,⟨⟨3770,8748⟩,(14,0),39,.word ""⟩⟩
  | 4 => ⟨3,5,30779,⟨⟨4109,19683⟩,(17,0),39,.word ""⟩,⟨⟨3652,17496⟩,(14,0),39,.word ""⟩⟩
  | 5 => ⟨3,6,130409,⟨⟨17408,19683⟩,(17,0),39,.word ""⟩,⟨⟨23210,26244⟩,(15,0),39,.word ""⟩⟩
  | 6 => ⟨4,6,114025,⟨⟨27059,34992⟩,(14,0),39,.word ""⟩,⟨⟨10147,13122⟩,(17,0),39,.word ""⟩⟩
  | 7 => ⟨4,7,147235,⟨⟨147235,147456⟩,(4,0),16,.word "OOHHH"⟩,⟨⟨1177879,1179648⟩,(18,17),2,.word "OOOHHHHOR"⟩⟩
  | 8 => ⟨5,7,65315,⟨⟨65315,147456⟩,(5,0),32,.word "I"⟩,⟨⟨522519,1179648⟩,(19,17),4,.word "OOOHHHHOOHOHH"⟩⟩
  | 9 => ⟨5,8,76385,⟨⟨76385,147456⟩,(5,0),32,.word "I"⟩,⟨⟨1222159,2359296⟩,(19,18),2,.word "OOOOHHHHORH"⟩⟩
  | 10 => ⟨6,8,109153,⟨⟨109153,147456⟩,(6,0),64,.word ""⟩,⟨⟨1746447,2359296⟩,(20,18),4,.word "OOOOHHHHOOHOHHI"⟩⟩
  | 11 => ⟨6,9,112843,⟨⟨112843,147456⟩,(6,0),39,.word ""⟩,⟨⟨169263,221184⟩,(18,11),39,.word ""⟩⟩
  | 12 => ⟨7,9,129227,⟨⟨129227,147456⟩,(7,0),128,.word ""⟩,⟨⟨4135263,4718592⟩,(21,19),4,.word "OOOOOHHHHOR"⟩⟩
  | 13 => ⟨7,10,32153,⟨⟨32153,147456⟩,(7,0),64,.word ""⟩,⟨⟨1028895,4718592⟩,(21,19),4,.word "OOOOOHOHHORHI"⟩⟩
  | 14 => ⟨8,10,114073,⟨⟨456292,589824⟩,(6,0),39,.word ""⟩,⟨⟨730891,944784⟩,(20,2),39,.word ""⟩⟩
  | 15 => ⟨8,11,130867,⟨⟨130867,147456⟩,(8,0),64,.word ""⟩,⟨⟨8375487,9437184⟩,(22,20),4,.word "OOOOOOHOHHORHOHOH"⟩⟩
  | 16 => ⟨9,11,98099,⟨⟨98099,147456⟩,(9,0),64,.word ""⟩,⟨⟨6278335,9437184⟩,(23,20),8,.word "OOOOOOHOHHORH"⟩⟩
  | 17 => ⟨9,12,103697,⟨⟨103697,147456⟩,(9,0),64,.word ""⟩,⟨⟨13273215,18874368⟩,(23,21),4,.word "OOOOOOOHOHHORHOHOHODDIDDIDIDIIRHH"⟩⟩
  | 18 => ⟨10,12,87313,⟨⟨87313,147456⟩,(10,0),64,.word ""⟩,⟨⟨11176063,18874368⟩,(24,21),8,.word "OOOOOOOHOHHORHI"⟩⟩
  | 19 => ⟨10,13,40027,⟨⟨40027,147456⟩,(10,0),64,.word ""⟩,⟨⟨10246911,37748736⟩,(24,22),4,.word "OOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHH"⟩⟩
  | 20 => ⟨11,13,105563,⟨⟨105563,147456⟩,(11,0),64,.word ""⟩,⟨⟨27024127,37748736⟩,(25,22),8,.word "OOOOOOOOHOHHORHOHOHODDIDDIDIDIIRH"⟩⟩
  | 21 => ⟨11,14,138953,⟨⟨138953,147456⟩,(11,0),64,.word ""⟩,⟨⟨71143935,75497472⟩,(25,23),4,.word "OOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHHOOHH"⟩⟩
  | 22 => ⟨12,14,24265,⟨⟨24265,147456⟩,(12,0),64,.word ""⟩,⟨⟨12423679,75497472⟩,(26,23),8,.word "OOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHH"⟩⟩
  | 23 => ⟨12,15,84547,⟨⟨84547,147456⟩,(12,0),64,.word ""⟩,⟨⟨86576127,150994944⟩,(26,24),4,.word "OOOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHHOOHH"⟩⟩
  | 24 => ⟨13,15,100931,⟨⟨100931,147456⟩,(13,0),64,.word ""⟩,⟨⟨103353343,150994944⟩,(27,24),8,.word "OOOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHH"⟩⟩
  | 25 => ⟨13,16,22721,⟨⟨22721,147456⟩,(13,0),64,.word ""⟩,⟨⟨46532607,301989888⟩,(27,25),4,.word "ODGOHHOHOOHOOHHOOOOHHIDIIRHH"⟩⟩
  | 26 => ⟨14,16,104641,⟨⟨104641,147456⟩,(14,0),64,.word ""⟩,⟨⟨214304767,301989888⟩,(28,25),8,.word "OOOOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHHOOHH"⟩⟩
  | 27 => ⟨14,17,29419,⟨⟨29419,147456⟩,(14,0),64,.word ""⟩,⟨⟨120500223,603979776⟩,(28,26),4,.word "ODGOHHOHOOHOOHOHHORHHOOHH"⟩⟩
  | 28 => ⟨15,17,144107,⟨⟨144107,147456⟩,(15,0),64,.word ""⟩,⟨⟨1180524543,1207959552⟩,(29,27),4,.word "ODGOHHOHOOHOOHOOOOOOOHHHHORDIDIDIIRHH"⟩⟩
  | 29 => ⟨15,18,119033,⟨⟨119033,147456⟩,(15,0),64,.word ""⟩,⟨⟨975118335,1207959552⟩,(29,27),4,.word "OOOOOOOOOOOOOHOHHOOHOHHOOHHIDIIDIDIDIIRHHOOHHI"⟩⟩
  | 30 => ⟨16,18,102649,⟨⟨102649,147456⟩,(16,0),64,.word ""⟩,⟨⟨1681801215,2415919104⟩,(30,28),4,.word "ODGOHHOHOOHOOHOOHHOOOOHHIDIIRHHOOHH"⟩⟩
  | 31 => ⟨16,19,45139,⟨⟨45139,147456⟩,(16,0),64,.word ""⟩,⟨⟨739557375,2415919104⟩,(30,28),4,.word "ODGOHHOHOOHOOHOOHHHOOOHHHHHHI"⟩⟩
  | 32 => ⟨17,19,110675,⟨⟨110675,147456⟩,(17,0),64,.word ""⟩,⟨⟨3626598399,4831838208⟩,(31,29),4,.word "ODGOHHOHOOHOOHOOHOHHORHHOOHH"⟩⟩
  | 33 => ⟨17,20,91505,⟨⟨91505,147456⟩,(17,0),64,.word ""⟩,⟨⟨2998435839,4831838208⟩,(31,29),4,.word "ODGOHHOHOOHOOHOOHOHOHHOHOHHHHII"⟩⟩
  | 34 => ⟨18,20,124273,⟨⟨124273,147456⟩,(18,0),64,.word ""⟩,⟨⟨8144355327,9663676416⟩,(32,30),4,.word "OOOOOOOOOOOOOOOOHHHHOOHOHHOOHHIDIIDIDIDIIRHHOOHHI"⟩⟩
  | 35 => ⟨18,21,117883,⟨⟨117883,147456⟩,(18,0),64,.word ""⟩,⟨⟨7725580287,9663676416⟩,(32,30),4,.word "OOOOOOOOOOOOOOOOHOHHOOHOHHOOHHIDIIDIDIDIIRHHOOHHIDDDIDROOHHOHH"⟩⟩
  | 36 => ⟨19,21,134267,⟨⟨134267,147456⟩,(19,0),64,.word ""⟩,⟨⟨17598644223,19327352832⟩,(33,31),4,.word "ODGOHHOHOOHOOHOOHOOHHHOOOHHHHHHII"⟩⟩
  | 37 => ⟨19,22,82985,⟨⟨82985,147456⟩,(19,0),64,.word ""⟩,⟨⟨10877009919,19327352832⟩,(33,31),4,.word "ODGOHHOHOOHOOHOOHOOHHOOHHIDROOHHOHHH"⟩⟩
  | 38 => ⟨20,22,17449,⟨⟨17449,147456⟩,(20,0),64,.word ""⟩,⟨⟨4574150655,38654705664⟩,(34,32),4,.word "ODGOHHOHOOHOOHOOHOOHOHOHHOHOHHHHIDGOHHIDIIDDDIIDIDIDDDIIIDIIIIGHOOHHOHHHHHHHH"⟩⟩
  | _ => ⟨20,23,49507,⟨⟨49507,147456⟩,(20,0),64,.word ""⟩,⟨⟨12977963007,38654705664⟩,(34,32),4,.word "ODGOHHOHOOHOOHOOHOOHOHHOROOHHOHHH"⟩⟩

private def start (r : Row) : EarlySignedAffine := ⟨2^r.d*r.seed,2^r.d*147456⟩
private def finishArm (r : Row) : EarlySignedAffine := ⟨9*(start r).seed-1,9*(start r).stride⟩
private def armGood (b x : EarlySignedAffine) (a : Arm) : Prop :=
  earlySignedCheck b a.site 0 a.times x []=true ∧
  a.fee*a.site.seed≤b.seed ∧ a.fee*a.site.stride≤b.stride ∧
  safe a.fee 38 a.cover a.site.seed a.site.stride=true

private instance (b x : EarlySignedAffine) (a : Arm) : Decidable (armGood b x a) := by
  unfold armGood; infer_instance

private def good (i : Fin 40) : Prop :=
  let r := row i
  r.d=i.val/2+1 ∧ r.D=r.d+2+i.val%2 ∧
  0<r.seed ∧ r.seed<147456 ∧ (3^r.D*r.seed)%16384=8193 ∧
  Nat.gcd 16384 (3^r.D)=1 ∧ (2^r.d*r.seed)%9=1 ∧ Nat.gcd 9 (2^r.d)=1 ∧
  armGood (start r) (start r) r.low ∧ armGood (start r) (finishArm r) r.up
private instance (i : Fin 40) : Decidable (good i) := by unfold good; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4800000 in
private theorem allGood : ∀ i : Fin 40, good i := by decide +kernel

open private EarlySignedAffine.join_label from Collatz.Ledger.TriplingEarlySignedCutoff

private theorem labelArm {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {b x : EarlySignedAffine} {a : Arm} (goodArm : armGood b x a) (k : ℕ) {B : ℕ}
    (atB : b.value k=B) (below : TriplingAgreementBelowWith (rank W) P B) :
    P (x.value k) ↔ P 1 := by
  obtain ⟨joint,seedFee,strideFee,paid⟩ := goodArm
  have cap : a.fee*(a.site.seed+a.site.stride*k)≤b.value k := by
    unfold EarlySignedAffine.value
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact Nat.add_le_add seedFee (Nat.mul_le_mul_right _ strideFee)
  have budget := cap.trans (atB.le.trans (floor hw B))
  obtain ⟨y,pos,small,label⟩ := safeCover_sound hp hw below _ _ _ k paid budget
  have joined : P (x.value k) ↔ P (a.site.value k) :=
    EarlySignedAffine.join_label hp (i:=a.times.1) (j:=a.times.2) (of_decide_eq_true joint) k
  exact joined.trans (label.trans (initial_interval hp hw below pos (small.trans_le budget)))

theorem shallowDepths {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (lo : 1≤d) (hi : d≤20) (phase : D=d+2 ∨ D=d+3)
    (adm : (2^d*u)%9=1) (odd : Odd v) (physical : 3^D*u=1+2^13*v)
    (below : TriplingAgreementBelowWith (rank W) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  let i : Fin 40 := ⟨2*(d-1)+(D-(d+2)),by omega⟩
  obtain ⟨dep,ph,positive,small,r₂,g₂,r₉,g₉,left,right⟩ := allGood i
  have hid : (row i).d=d := by change (row i).d=(2*(d-1)+(D-(d+2)))/2+1 at dep; omega
  have hiD : (row i).D=D := by change (row i).D=(row i).d+2+(2*(d-1)+(D-(d+2)))%2 at ph; omega
  rw [hiD] at r₂ g₂
  rw [hid] at r₉ g₉
  have h₂ : 3^D*u ≡ 3^D*(row i).seed [MOD 16384] := by
    change (3^D*u)%16384=(3^D*(row i).seed)%16384
    rw [physical,r₂]
    obtain ⟨v',hv'⟩ := odd
    change (1+8192*v)%16384=8193
    omega
  have hu₂ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<16384) h₂
  rw [g₂,Nat.div_one] at hu₂
  have h₉ : 2^d*u ≡ 2^d*(row i).seed [MOD 9] := adm.trans r₉.symm
  have hu₉ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<9) h₉
  rw [g₉,Nat.div_one] at hu₉
  have crt := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 16384)).mp ⟨hu₉,hu₂⟩
  change u%147456=(row i).seed%147456 at crt
  rw [Nat.mod_eq_of_lt small] at crt
  have raw : (row i).seed+147456*(u/147456)=u := by rw [←crt, Nat.mod_add_div]
  have atB : (start (row i)).value (u/147456)=2^d*u := by
    simp only [start, EarlySignedAffine.value,hid,Nat.mul_assoc,←Nat.mul_add,raw]
  have positiveB : 0<(start (row i)).seed := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have atH : (finishArm (row i)).value (u/147456)=9*(2^d*u)-1 := by
    rw [←atB]; simp only [finishArm,EarlySignedAffine.value,Nat.mul_add,Nat.mul_assoc]; omega
  have l := labelArm hp hw left (u/147456) atB below
  have r := labelArm hp hw right (u/147456) atB below
  rw [atB] at l
  rw [atH] at r
  exact l.trans r.symm

namespace Two
open TriplingClockThirteenDepthZeroPhaseTwo (Chain)
open private tree heavy cofactor posOf smallOf bigOf from Collatz.Community.Ledger.TriplingClockThirteenDepthZeroPhaseTwo
def ok (F den : ℕ) : Chain → ℕ → ℕ → Bool
  | .leaf c, a, s => safe F den c a s
  | .charged, a, s => decide (a%4782969=1 ∧ s%4782969=0)
  | .three l m r, a, s => ok F den l a (3*s) && ok F den m (a+s) (3*s) && ok F den r (a+2*s) (3*s)

private theorem form_mod (a s k m r : ℕ) (ha : a%m=r) (hs : s%m=0) : (a+s*k)%m=r := by
  rw [Nat.add_mod, Nat.mul_mod, hs, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, ha]

/-- Each point of an accepted chain tree either descends under the budget or is
in the charged class. -/
theorem chain_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B F den : ℕ}
    (below : TriplingAgreementBelowWith (rank W) P B)
    (t : Chain) (a s k : ℕ) (h : ok F den t a s=true) (budget : F*(a+s*k) ≤ rank W B) :
    (∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y)) ∨ (a+s*k)%4782969=1 := by
  induction t generalizing a s k with
  | leaf c =>
    simp only [ok] at h
    exact Or.inl (safeCover_sound hp hw below c a s k h budget)
  | charged =>
    simp only [ok, decide_eq_true_eq] at h
    exact Or.inr (form_mod a s k _ _ h.1 h.2)
  | three l m r hl hm hr =>
    simp only [ok,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1.1 budget
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hm _ _ _ h.1.2 budget
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget


set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem passes : ok 1 38 tree 60985 147456=true := by decide +kernel

theorem compare {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v : ℕ} (adm : u%9=1) (hv : Odd v) (physical : 9*u=1+8192*v)
    (below : TriplingAgreementBelowWith (rank W) P u) : P u ↔ P (9*u-1) := by
  have upper : P (9*u-1) ↔ P v := by
    simpa using (triplingUpperHalving_upperLabel hp (h:=0) (u:=u) (v:=v) (by omega)
      (by decide : 2≤13) (by decide : 2=0+2 ∨ 2=0+3) (by norm_num; omega))
  obtain ⟨k,rfl⟩ : ∃ k, u=60985+147456*k := ⟨u/147456,(cofactor adm hv physical).symm⟩
  have fund := floor hw (60985+147456*k)
  have vPay := initial_interval hp hw below hv.pos ((smallOf physical).trans_le fund)
  have budget := (one_mul (60985+147456*k)).le.trans fund
  rcases chain_sound hp hw below tree 60985 147456 k passes budget with ⟨z,zPos,zFee,zLab⟩ | charged
  · exact (zLab.trans (initial_interval hp hw below zPos (zFee.trans_le budget))).trans (upper.trans vPay).symm
  · have big := bigOf (posOf adm) (((heavy charged).trans (hw.1 _)).trans (dominates W _))
    exact (initial_interval hp hw below (posOf adm) big).trans (upper.trans vPay).symm
end Two

/-- At every depth and in either phase, every admitted clock-13 parent has
the tripling comparison under the single modified induction rank at that parent. -/
theorem agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (phase : D=d+2 ∨ D=d+3) (adm : (2^d*u)%9=1) (odd : Odd v)
    (physical : 3^D*u=1+2^13*v) (below : TriplingAgreementBelowWith (rank W) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  by_cases big : 21≤d
  · have hu : 0<u := by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at adm
    have div := (pow_dvd_pow 2 big).trans (dvd_mul_right (2^d) u)
    have fund := highFund (W:=W) (show (2^d*u)%2097152=0 from Nat.mod_eq_zero_of_dvd div)
    apply TriplingClockThirteenParentBudget.agreement_of_interval hp
      (fun _ pos fee => initial_interval hp hw below pos fee) (by omega) hu odd physical
    rcases phase with p|p
    · exact Or.inl ⟨p, (show 5*(2^d*u)≤10*(2^d*u) by omega).trans fund⟩
    · exact Or.inr ⟨p,fund⟩
  by_cases positive : 1≤d
  · exact shallowDepths hp hw positive (by omega) phase adm odd physical below
  have zero : d=0 := by omega
  subst d
  simp only [pow_zero,one_mul] at adm below ⊢
  rcases phase with rfl|rfl
  · exact Two.compare hp hw adm odd (by simpa using physical) below
  · exact wholeShallow hp adm odd (by simpa using physical)
      (fun _ pos fee => initial_interval hp hw below pos fee)

#print axioms agreement
end CollatzConjecture.TriplingWholeClockThirteenJoint
