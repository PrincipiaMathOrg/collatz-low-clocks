import Collatz.Community.Ledger.PowerAnchor
import Collatz.Community.Ledger.Row314PhaseGraph
import Collatz.Community.Ledger.Row314SignLadder

/-!
# Two high signed comparisons from height one alone

For every positive w the unit given by the anchor works simultaneously
for every permitted exponent and both signs.
-/
namespace CollatzConjecture.PowerAnchorSigns
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (L)
open Row314CostedPointed (K)
open Row314PositiveFloor (Pool)
open Row314TowerZero (minus_line)
open Row314SignLadder (stretch)
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Hop chain_sound)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
set_option maxRecDepth 92000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R w i j : ℕ} {x y : Form} {hs : List Hop}

def Own (f : Form) : Prop := f.constant%576=82 ∧ f.slope%576=0

instance (f : Form) : Decidable (Own f) := by unfold Own;infer_instance

def Checks (x y : Form) (hs : List Hop) : Prop :=
  Row314PhaseGraph.Valid 44 x y hs ∧ (hs.all fun h => decide (Own h.form))=true

instance (x y : Form) (hs : List Hop) : Decidable (Checks x y hs) := by
  unfold Checks
  infer_instance

theorem walk (inv : Inv P) (pool : Pool P R) (t : ℕ) (a : Checks x y hs)
    (cash : K*(2^396*(t+1)) ≤ R) : P (value x t) ↔ P (value y t) := by
  obtain ⟨⟨ok,fit,e⟩,b⟩:=a
  refine chain_sound inv t hs x y ok e ?_
  intro h mem
  obtain ⟨_,l,r⟩:=of_decide_eq_true (List.all_eq_true.mp fit h mem)
  obtain ⟨c,d⟩:=of_decide_eq_true (List.all_eq_true.mp b h mem)
  have row:=mod_val h.form t _ _ c d
  apply pool _ (by omega) (by omega)
  apply (Row314SignedClock.cap row).trans_lt
  refine lt_of_lt_of_le ?_ cash
  have s : value h.form t < 2^44*(t+1) := by
    rw [value,Nat.mul_succ,Nat.add_comm (2^44*t)]
    exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right t r)
  rw [show 396=352+44 by decide,pow_add,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left s (Nat.two_pow_pos _))
    (show 0 < K from Nat.succ_pos _)

def neg11 : List Hop := [
  ⟨⟨9663619474,9663676416⟩,false,30,30⟩,
  ⟨⟨1565506354834,1565515579392⟩,false,31,31⟩,
  ⟨⟨521835451282,521838526464⟩,false,31,31⟩,
  ⟨⟨5566244813650,5566277615616⟩,true,36,36⟩,
  ⟨⟨19327238866,19327352832⟩,true,31,31⟩,
  ⟨⟨36691555474,36691771392⟩,true,24,24⟩,
  ⟨⟨38654478226,38654705664⟩,true,32,32⟩,
  ⟨⟨1236943077778,1236950581248⟩,false,37,37⟩,
  ⟨⟨587064780946,587068342272⟩,false,28,28⟩,
  ⟨⟨73383097618,73383542784⟩,true,25,25⟩,
  ⟨⟨9663617746,9663676416⟩,false,30,30⟩,
  ⟨⟨1207952146,1207959552⟩,false,27,27⟩,
  ⟨⟨5435784658,5435817984⟩,true,26,26⟩,
  ⟨⟨3623856274,3623878656⟩,false,27,27⟩,
  ⟨⟨28990850194,28991029248⟩,false,30,30⟩,
  ⟨⟨452982034,452984832⟩,true,24,24⟩,
  ⟨⟨38654462098,38654705664⟩,true,32,32⟩,
  ⟨⟨57981692818,57982058496⟩,false,31,31⟩,
  ⟨⟨2087340941458,2087354105856⟩,true,33,33⟩,
  ⟨⟨463853542546,463856467968⟩,true,34,34⟩,
  ⟨⟨115963352722,115964116992⟩,false,32,32⟩,
  ⟨⟨927706821778,927712935936⟩,true,35,35⟩,
  ⟨⟨21743128594,21743271936⟩,false,28,28⟩,
  ⟨⟨1391560230034,1391569403904⟩,true,34,34⟩,
  ⟨⟨4947769652626,4947802324992⟩,false,39,39⟩,
  ⟨⟨4174680644434,4174708211712⟩,true,34,34⟩,
  ⟨⟨2783120429458,2783138807808⟩,false,35,35⟩,
  ⟨⟨463853404882,463856467968⟩,true,34,34⟩,
  ⟨⟨2348257875346,2348273369088⟩,false,30,30⟩,
  ⟨⟨927706814290,927712935936⟩,false,35,35⟩,
  ⟨⟨38654450578,38654705664⟩,true,32,32⟩,
  ⟨⟨2717891218,2717908992⟩,false,25,25⟩,
  ⟨⟨339736402,339738624⟩,true,22,22⟩,
  ⟨⟨75496978,75497472⟩,true,23,23⟩,
  ⟨⟨77308917202,77309411328⟩,false,33,33⟩,
  ⟨⟨2087340768082,2087354105856⟩,false,33,33⟩,
  ⟨⟨195688197010,195689447424⟩,true,28,28⟩,
  ⟨⟨7739621074,7739670528⟩,false,17,17⟩,
  ⟨⟨61916968594,61917364224⟩,true,20,20⟩,
  ⟨⟨220149221842,220150628352⟩,true,25,25⟩,
  ⟨⟨1236942665362,1236950581248⟩,false,37,37⟩,
  ⟨⟨154617833170,154618822656⟩,true,34,34⟩,
  ⟨⟨260917593490,260919263232⟩,true,30,30⟩,
  ⟨⟨1236942663058,1236950581248⟩,false,37,37⟩,
  ⟨⟨19327229074,19327352832⟩,false,31,31⟩,
  ⟨⟨2415903634,2415919104⟩,true,28,28⟩]

theorem neg11_ok : Checks ⟨177146,177147⟩ ⟨531440,531441⟩ neg11 := by decide +kernel

def pos11 : List Hop := [
  ⟨⟨19327429522,19327352832⟩,false,31,31⟩,
  ⟨⟨55037875474,55037657088⟩,false,23,23⟩,
  ⟨⟨3522424030354,3522410053632⟩,true,29,29⟩,
  ⟨⟨7421732936722,7421703487488⟩,true,38,38⟩,
  ⟨⟨4696565374162,4696546738176⟩,true,31,31⟩,
  ⟨⟨9895643915986,9895604649984⟩,true,40,40⟩,
  ⟨⟨6115319506,6115295232⟩,true,23,23⟩,
  ⟨⟨1236955494034,1236950581248⟩,true,37,37⟩,
  ⟨⟨7421732966098,7421703487488⟩,true,38,38⟩,
  ⟨⟨347893732882,347892350976⟩,false,32,32⟩,
  ⟨⟨169869970,169869312⟩,false,21,21⟩,
  ⟨⟨1358959762,1358954496⟩,true,24,24⟩,
  ⟨⟨28991138194,28991029248⟩,false,30,30⟩,
  ⟨⟨231929105554,231928233984⟩,true,33,33⟩,
  ⟨⟨2473910460370,2473901162496⟩,false,38,38⟩,
  ⟨⟨618477616018,618475290624⟩,true,36,36⟩,
  ⟨⟨1565521466770,1565515579392⟩,false,31,31⟩,
  ⟨⟨309238799122,309237645312⟩,false,35,35⟩,
  ⟨⟨1565521420690,1565515579392⟩,true,31,31⟩,
  ⟨⟨19327424914,19327352832⟩,true,31,31⟩,
  ⟨⟨38654782354,38654705664⟩,false,32,32⟩,
  ⟨⟨110075532562,110075314176⟩,false,24,24⟩,
  ⟨⟨7044834083986,7044820107264⟩,true,30,30⟩,
  ⟨⟨521839561618,521838526464⟩,false,31,31⟩,
  ⟨⟨463857387922,463856467968⟩,false,34,34⟩,
  ⟨⟨7421718207250,7421703487488⟩,true,38,38⟩,
  ⟨⟨12230614738,12230590464⟩,true,24,24⟩,
  ⟨⟨2473906075282,2473901162496⟩,true,38,38⟩,
  ⟨⟨14843436453586,14843406974976⟩,true,39,39⟩,
  ⟨⟨695786083858,695784701952⟩,false,33,33⟩,
  ⟨⟨339739282,339738624⟩,false,22,22⟩,
  ⟨⟨2717914258,2717908992⟩,true,25,25⟩,
  ⟨⟨57982167442,57982058496⟩,false,31,31⟩,
  ⟨⟨463857339538,463856467968⟩,true,34,34⟩,
  ⟨⟨4947811622866,4947802324992⟩,false,39,39⟩,
  ⟨⟨1236952906642,1236950581248⟩,true,37,37⟩,
  ⟨⟨3131037046162,3131031158784⟩,false,32,32⟩,
  ⟨⟨618476444434,618475290624⟩,false,36,36⟩,
  ⟨⟨3131037000082,3131031158784⟩,true,32,32⟩,
  ⟨⟨38654777746,38654705664⟩,true,32,32⟩]

theorem pos11_ok : Checks ⟨177148,177147⟩ ⟨531442,531441⟩ pos11 := by decide +kernel


theorem step (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : K*(2^396*w) ≤ R) :
    (P (177147*w-1) ↔ P (531441*w-1)) ∧ (P (1+177147*w) ↔ P (1+531441*w)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt wp)
  have a:=walk inv pool t neg11_ok cash
  have b:=walk inv pool t pos11_ok cash
  dsimp [value] at a b
  rw [show 177147*(t+1)-1=177146+177147*t by omega,show 531441*(t+1)-1=531440+531441*t by omega,
    show 1+177147*(t+1)=177148+177147*t by omega,show 1+531441*(t+1)=531442+531441*t by omega]
  exact ⟨a,b⟩

theorem ladder (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : K*(2^602*w) ≤ R) (lo : 11 ≤ j) (hi : j ≤ 141) :
    (P (177147*w-1) ↔ P (3^j*w-1)) ∧ (P (1+177147*w) ↔ P (1+3^j*w)) := by
  by_cases base : j=11
  · rw [base,show (3:ℕ)^11=177147 by decide]
    exact ⟨Iff.rfl,Iff.rfl⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ j by omega)
  have room : 2^0*(3^d*w) ≤ 3^129*w := by
    rw [pow_zero,one_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have use (v : ℕ) (p : 0 < v) (b : 2^0*v ≤ 3^129*w) :
      (P (177147*v-1) ↔ P (531441*v-1)) ∧ (P (1+177147*v) ↔ P (1+531441*v)) := by
    rw [pow_zero,one_mul] at b
    apply step inv pool p
    apply le_trans _ cash
    apply Nat.mul_le_mul_left
    apply le_trans (Nat.mul_le_mul_left _ b)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have m:=stretch (A:=fun z => P (z-1)) (m:=177147) (d:=0)
    (fun v p b => (use v p b).1) wp room
  have h:=stretch (A:=fun z => P (1+z)) (m:=177147) (d:=0)
    (fun v p b => (use v p b).2) wp room
  rw [pow_add,Nat.mul_assoc]
  exact ⟨m,h⟩

theorem eleven (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : K*(2^602*w) ≤ R) :
    ∃ v, 0 < v ∧ v%3≠0 ∧ v ≤ w ∧
      (P (177147*w-1) ↔ P v) ∧ (P (1+177147*w) ↔ P v) := by
  obtain ⟨v,p,u,l,m,h⟩:=PowerAnchor.both inv pool wp cash
  have a:=(ladder inv pool wp cash (by decide : 11 ≤ 86) (by decide)).1
  have b:=(ladder inv pool wp cash (by decide : 11 ≤ 65) (by decide)).2
  exact ⟨v,p,u,l,a.trans m,b.trans h⟩

/-- The two exponents can be chosen independently even after the
common unit v has been fixed. -/
theorem uniform (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : K*(2^602*w) ≤ R) :
    ∃ v, 0 < v ∧ v%3≠0 ∧ v ≤ w ∧
      (∀ j, 11 ≤ j → K*(2^68*(2^j*w)) ≤ R →
        (P (3^j*w-1) ↔ P v) ∧ (P (2^j*w-1) ↔ P v)) ∧
      (∀ j, 11 ≤ j → L*(3^j*w) ≤ R → (P (1+3^j*w) ↔ P v)) := by
  obtain ⟨v,p,u,l,m,h⟩:=PowerAnchor.both inv pool wp cash
  have a:=((ladder inv pool wp cash (by decide : 11 ≤ 86) (by decide)).1).trans m
  have b:=((ladder inv pool wp cash (by decide : 11 ≤ 65) (by decide)).2).trans h
  refine ⟨v,p,u,l,?_,?_⟩
  · intro j lo room
    have q : P (3^j*w-1) ↔ P v := by
      rcases le_total j 86 with small|big
      · exact (ladder inv pool wp cash lo (by omega)).1.symm.trans a
      have t:=Row314MinusSpan.descend inv pool wp big room
      exact (minus_line inv _ w wp).symm.trans (t.trans ((minus_line inv 86 w wp).trans m))
    exact ⟨q,(minus_line inv j w wp).trans q⟩
  intro j lo room
  rcases le_total j 65 with small|big
  · exact (ladder inv pool wp cash lo (by omega)).2.symm.trans b
  exact (Row314PositiveFloor.descend inv pool wp big room).1.trans h

theorem bounded (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : K*(2^602*w) ≤ R) :
    ∃ v, 0 < v ∧ v%3≠0 ∧ v ≤ w ∧
      (∀ j, 11 ≤ j → j ≤ 534 → (P (3^j*w-1) ↔ P v) ∧ (P (2^j*w-1) ↔ P v)) ∧
      (∀ j, 11 ≤ j → j ≤ 360 → (P (1+3^j*w) ↔ P v)) := by
  obtain ⟨v,p,u,l,m,h⟩:=uniform inv pool wp cash
  refine ⟨v,p,u,l,fun j lo hi => m j lo (PowerAnchor.subcost cash (by omega)),?_⟩
  intro j lo hi
  apply h j lo
  apply le_trans _ cash
  rw [←Nat.mul_assoc L,←Nat.mul_assoc K]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide) hi)).trans (by decide +kernel)

#print axioms walk
#print axioms neg11_ok
#print axioms pos11_ok
#print axioms step
#print axioms ladder
#print axioms eleven
#print axioms uniform
#print axioms bounded
end CollatzConjecture.PowerAnchorSigns
