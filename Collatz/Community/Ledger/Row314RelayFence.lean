import Collatz.Community.Ledger.Row314RankCut
import Collatz.Community.Ledger.Row314FirstMeet
import Collatz.Community.Ledger.Row314DirectRank
import Collatz.Community.Ledger.Row314CommonSparse

namespace CollatzConjecture.Row314RelayFence
open Row314CriticalTransfer (Inv Active Valid Distinct Link exists_link)
open Row314CommonRank (Below)
open Row314MinimumRank (Paid paid_iff)
open Row314RankCut (Side mix together one_side both)
open ThreeLowPairRank (Q)

set_option maxRecDepth 54000
set_option maxHeartbeats 36000000

variable {U : ℕ → ℕ} {b c d x y k : ℕ} {P : ℕ → Prop}

/-- A strictly increasing majorant of the old prices through a given
physical address. There is no monotonicity assumption on the prices. -/
def peak (U : ℕ → ℕ) : ℕ → ℕ
  | 0 => U 0
  | n+1 => max (peak U n) (U (n+1))

def cap (U : ℕ → ℕ) (k : ℕ) := k + peak U k

theorem rises (U : ℕ → ℕ) : StrictMono (cap U) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have t : peak U n ≤ peak U (n+1) := le_max_left (peak U n) (U (n+1))
  unfold cap
  omega

theorem size (U : ℕ → ℕ) (k : ℕ) : k ≤ cap U k := Nat.le_add_right _ _

theorem upper (U : ℕ → ℕ) (k : ℕ) : U k ≤ cap U k := by
  have le : U k ≤ peak U k := by
    cases k with
    | zero => exact le_rfl
    | succ n => exact le_max_right (peak U n) (U (n+1))
  exact le.trans (Nat.le_add_left _ _)

/-- Keep the original active comparisons outside a specified selection.
At a selected caller, in addition to its old strict lower set, permit
retained comparisons inside the envelope and offers within the bill.
Nothing is assumed about the activity of the helpers. -/
structure Plan (U : ℕ → ℕ) where
  remove : ℕ → Prop
  offer : ℕ → Prop
  bill : ℕ → ℕ
  budget : ℕ → ℕ
  covers : ∀ n, n ≤ budget n
  ascending : Monotone budget
  separate : ∀ d, offer d → ¬remove d
  valid : ∀ d, offer d → Valid d
  large : ∀ d, offer d → d ≤ bill d
  inject : ∀ c d, offer c → offer d → bill c=bill d → c=d
  step : ∀ b, Active U b → remove b → ∀ P : ℕ → Prop, Inv P → Below U P b →
    (∀ y, Active U y → ¬remove y → U y ≤ cap U (budget (U b)) → Q P y) →
    (∀ d, offer d → bill d ≤ budget (U b) → Q P d) → Q P b

variable (A : Plan U)

def Kept (y : ℕ) : Prop := Active U y ∧ ¬A.remove y
def Fresh (d : ℕ) : Prop := A.offer d ∧ ¬Active U d

noncomputable def rank (y : ℕ) : ℕ := by
  classical
  exact if Kept A y then 3*U y else if A.offer y then 3*cap U (A.bill y)+1
    else 3*cap U (A.budget (U y))+2

variable {A}

theorem retained (h : Kept A y) : rank A y=3*U y := by rw [rank,if_pos h]

theorem ticket (h : Fresh A y) : rank A y=3*cap U (A.bill y)+1 := by
  rw [rank,if_neg (show ¬Kept A y from fun z => h.2 z.1),if_pos h.1]

theorem delayed (h : ¬Kept A y) (t : ¬A.offer y) :
    rank A y=3*cap U (A.budget (U y))+2 := by rw [rank,if_neg h,if_neg t]

theorem offered (h : A.offer y) : rank A y ≤ 3*cap U (A.bill y)+1 := by
  by_cases a : Active U y
  · rw [retained (show Kept A y from ⟨a,A.separate y h⟩)]
    have e := (upper U y).trans ((rises U).monotone (A.large y h))
    omega
  exact (ticket (show Fresh A y from ⟨h,a⟩)).le

theorem floor (A : Plan U) (y : ℕ) : 3*U y ≤ rank A y := by
  by_cases k : Kept A y
  · exact (retained k).ge
  by_cases o : A.offer y
  · have f : Fresh A y := ⟨o,fun a => k ⟨a,A.separate y o⟩⟩
    rw [ticket f]
    have e := (upper U y).trans ((rises U).monotone (A.large y o))
    omega
  rw [delayed k o]
  have t := (A.covers (U y)).trans (size U _)
  omega

theorem still (h : Kept A y) : Link U y (rank A) y := by
  obtain ⟨P,i,l,no⟩ := h.1.2
  refine ⟨h.1.1,h.1.1,⟨P,i,l,?_,no⟩,.inl ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩
  intro c p u t
  have g := floor A c
  rw [retained h] at t
  exact l c p u (by omega)

/-- Recover all comparisons at old prices through k. The input is just
the two classes of admissible earlier comparisons. -/
theorem fund (A : Plan U) (i : Inv P) (k : ℕ)
    (held : ∀ y, Kept A y → U y ≤ cap U (A.budget k) → Q P y)
    (cash : ∀ y, A.offer y → A.bill y ≤ A.budget k → Q P y) :
    ∀ y, Valid y → U y ≤ k → Q P y := by
  classical
  intro x vx tx
  by_contra nx
  have ex : ∃ j, ∃ y, Valid y ∧ U y=j ∧ j≤k ∧ ¬Q P y :=
    ⟨_,x,vx,rfl,tx,nx⟩
  obtain ⟨y,v,e,t,no⟩ := Nat.find_spec ex
  have l : Below U P y := by
    intro d p u lt
    by_contra bad
    have less := lt.trans_eq e
    exact Nat.find_min ex less ⟨d,⟨p,u⟩,rfl,less.le.trans t,bad⟩
  have a : Active U y := ⟨v,P,i,l,no⟩
  have le : U y≤k := e.trans_le t
  by_cases r : A.remove y
  · have up := A.ascending le
    exact no (A.step y a r P i l
      (fun d ad nr h => held d ⟨ad,nr⟩ (h.trans ((rises U).monotone up)))
      (fun d o h => cash d o (h.trans up)))
  exact no (held y ⟨a,r⟩ (le.trans ((A.covers k).trans (size U _))))

theorem classify (a : Active (rank A) y) : Kept A y ∨ Fresh A y := by
  by_cases h : Kept A y
  · exact .inl h
  by_cases o : A.offer y
  · exact .inr ⟨o,fun q => h ⟨q,A.separate y o⟩⟩
  obtain ⟨v,P,i,l,no⟩ := a
  have e := delayed h o
  exfalso
  apply no
  refine fund A i (U y) ?_ ?_ y v le_rfl
  · intro d k t
    exact l d k.1.1.1 k.1.1.2 (by rw [retained k,e];omega)
  intro d q t
  have step := (rises U).monotone t
  have fee := offered q
  exact l d (A.valid d q).1 (A.valid d q).2 (by omega)

theorem distinct (A : Plan U) (s : Distinct U) : Distinct (rank A) := by
  intro c d a b e
  rcases classify a with h|h <;> rcases classify b with j|j
  · rw [retained h,retained j] at e
    exact s h.1 j.1 (by omega)
  · rw [retained h,ticket j] at e
    omega
  · rw [ticket h,retained j] at e
    omega
  rw [ticket h,ticket j] at e
  exact A.inject c d h.1 j.1 ((rises U).injective (by omega))

theorem paid (r : A.remove y) (v : Valid y) : Paid (rank A) y := by
  apply (paid_iff v).mpr
  intro a
  rcases classify a with k|f
  · exact k.2 r
  exact A.separate _ f.1 r

theorem unchanged (nr : ¬A.remove y) (no : ¬A.offer y) (v : Valid y) :
    Paid (rank A) y ↔ Paid U y := by
  rw [paid_iff v,paid_iff v]
  constructor
  · exact fun f a => f (still (show Kept A y from ⟨a,nr⟩)).flip.active
  intro f a
  rcases classify a with h|h
  · exact f h.1
  exact no h.1

theorem fresh_of (s : Distinct U) (l : Link U b (rank A) d) (r : A.remove b) :
    Fresh A d := by
  rcases classify l.flip.active with h|h
  · have eq := l.flip.unique (still h).flip s
    exact (h.2 (eq ▸ r)).elim
  exact h

theorem removed_of (s : Distinct U) (l : Link U b (rank A) d) (h : Fresh A d) :
    A.remove b := by
  by_contra no
  have e := l.unique (still (show Kept A b from ⟨l.active,no⟩)) (distinct A s)
  exact h.2 (e.symm ▸ l.active)

/-- Strictly more expensive in the old order, licensed by the new
budget of this particular displaced comparison. -/
theorem receipt (l : Link U b (rank A) d) (f : Fresh A d) (r : A.remove b) :
    U b<U d ∧ A.bill d ≤ A.budget (U b) := by
  obtain ⟨P,i,left,right,no⟩ := l.separated
  constructor
  · refine lt_of_le_of_ne l.first_cost ?_
    intro e
    exact f.2 ⟨l.second,P,i,fun c p u t => left c p u (t.trans_eq e.symm),
      fun h => no ((l.agreement i left right).mpr h)⟩
  by_contra! high
  have less := rises U high
  have fee := ticket f
  apply no
  apply A.step b l.active r P i left
  · intro y a nr t
    have eq := retained (show Kept A y from ⟨a,nr⟩)
    exact right _ a.1.1 a.1.2 (by omega)
  intro y o t
  have le := (rises U).monotone t
  have cost := offered o
  exact right _ (A.valid y o).1 (A.valid y o).2 (by omega)

def Match (A : Plan U) (b d : ℕ) : Prop :=
  Link U b (rank A) d ∧ A.remove b ∧ Fresh A d ∧ U b<U d ∧ A.bill d ≤ A.budget (U b)

theorem pair (s : Distinct U) (a : Active U b) (r : A.remove b) :
    ∃! d, Match A b d := by
  obtain ⟨d,l,un⟩ := exists_link a (distinct A s)
  have f := fresh_of s l r
  exact ⟨d,⟨l,r,f,receipt l f r⟩,fun _ m => un _ m.1⟩

theorem back (s : Distinct U) (a : Active (rank A) d) (na : ¬Active U d) :
    ∃! b, Match A b d := by
  have f : Fresh A d := (classify a).resolve_left (fun h => na h.1)
  obtain ⟨b,l,un⟩ := exists_link a s
  have r := removed_of s l.flip f
  exact ⟨b,⟨l.flip,r,f,receipt l.flip f r⟩,fun _ m => un _ m.1.flip⟩

/-- Exact lower set at a fresh address for invariant predicates. -/
theorem budget_iff (f : Fresh A d) (i : Inv P) :
    Below (rank A) P d ↔
      (∀ y, Kept A y → U y ≤ cap U (A.bill d) → Q P y) ∧
      (∀ y, A.offer y → A.bill y < A.bill d → Q P y) := by
  have e := ticket f
  constructor
  · intro l
    constructor
    · intro y h t
      have fee := retained h
      exact l _ h.1.1.1 h.1.1.2 (by omega)
    intro y o t
    have cost := offered o
    have lt := rises U t
    exact l _ (A.valid y o).1 (A.valid y o).2 (by omega)
  rintro ⟨held,cash⟩ y p u t
  by_cases h : Kept A y
  · have fee := retained h
    exact held y h (by omega)
  by_cases o : A.offer y
  · have j : Fresh A y := ⟨o,fun a => h ⟨a,A.separate y o⟩⟩
    rw [ticket j,e] at t
    exact cash y o ((rises U).lt_iff_lt.mp (by omega))
  rw [delayed h o,e] at t
  have lt : A.budget (U y) < A.bill d := (rises U).lt_iff_lt.mp (by omega)
  exact fund A i _ (fun z g k => held z g (k.trans (rises U lt).le))
    (fun z q k => cash z q (k.trans_lt lt)) y ⟨p,u⟩ le_rfl

/-- A disagreement on any valid edge must involve at least one old
active disagreement whose individual cut separates that edge. -/
theorem crosses (s : Distinct U) (v : Valid d) (i : Inv P) (no : ¬Q P d) :
    ∃ b, Active U b ∧ U b ≤ U d ∧ ¬Q P b ∧ ¬Q (Side U b) d := by
  classical
  by_contra none
  have extend (k : ℕ) : ∃ R : ℕ → Prop, Inv R ∧ ¬Q R d ∧
      (∀ c, Active U c → Q P c → Q R c) ∧ (∀ c, Valid c → U c<k → Q R c) := by
    induction k with
    | zero => exact ⟨P,i,no,fun _ _ h => h,fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩
    | succ k ih =>
      obtain ⟨R,j,fail,keep,low⟩ := ih
      have le : k ≤ U d := le_of_not_gt (fun t => fail (low d v t))
      by_cases hit : ∃ c, Valid c ∧ U c=k ∧ ¬Q R c
      · obtain ⟨c,w,e,nc⟩ := hit
        have a : Active U c := ⟨w,R,j,fun z p u t => low _ ⟨p,u⟩ (t.trans_eq e),nc⟩
        have pc : ¬Q P c := fun h => nc (keep c a h)
        have side : Q (Side U c) d := Classical.byContradiction
          (fun bad => none ⟨c,a,e.trans_le le,pc,bad⟩)
        refine ⟨mix R (Side U c),fun z => iff_congr (j z) (Row314RankCut.invariant U c z),
          one_side fail side,?_,?_⟩
        · intro x ax px
          have ne : x≠c := by intro h;subst x;exact pc px
          exact together (keep x ax px) (Row314RankCut.outside ax ne)
        have past : Below U (mix R (Side U c)) c := by
          intro z p u t
          exact together (low z ⟨p,u⟩ (t.trans_eq e)) (Row314RankCut.below U c z p u t)
        intro z vz hz
        rcases (Nat.lt_succ_iff.mp hz).eq_or_lt with same|lt
        · by_contra disagree
          have eq := same.trans e.symm
          have az : Active U z :=
            ⟨vz,mix R (Side U c),fun t => iff_congr (j t) (Row314RankCut.invariant U c t),
              fun x p u l => past x p u (l.trans_eq eq),disagree⟩
          have zc := s az a eq
          subst z
          exact disagree (both nc (Row314RankCut.separated s a))
        exact past _ vz.1 vz.2 (lt.trans_eq e.symm)
      refine ⟨R,j,fail,keep,?_⟩
      intro z vz hz
      rcases (Nat.lt_succ_iff.mp hz).eq_or_lt with same|lt
      · exact Classical.byContradiction (fun bad => hit ⟨z,vz,same,bad⟩)
      exact low _ vz lt
  obtain ⟨_,_,bad,_,done⟩ := extend (U d+1)
  exact bad (done _ v (Nat.lt_succ_self _))

/-- At a fresh comparison a separator sees a removed cut, even when
the cut is different from its unique partner under Link. -/
theorem touch (s : Distinct U) (f : Fresh A d) (i : Inv P)
    (l : Below (rank A) P d) (no : ¬Q P d) :
    ∃ b, Active U b ∧ A.remove b ∧ U b<U d ∧ ¬Q P b ∧ ¬Q (Side U b) d := by
  have v := A.valid _ f.1
  obtain ⟨b,a,le,nb,t⟩ := crosses s v i no
  have r : A.remove b := by
    by_contra nr
    exact nb (((budget_iff f i).mp l).1 b ⟨a,nr⟩ (le.trans
      ((upper U d).trans ((rises U).monotone (A.large d f.1)))))
  refine ⟨b,a,r,lt_of_le_of_ne le ?_,nb,t⟩
  intro e
  exact f.2 ⟨v,Side U b,Row314RankCut.invariant U b,
    fun z p u k => Row314RankCut.below U b z p u (k.trans_eq e.symm),t⟩

def Need (A : Plan U) (d : ℕ) : Prop :=
  Kept A d ∨ ((∃! b, Match A b d) ∧ ∃ c, Active U c ∧ A.remove c ∧ U c<U d ∧ ¬Q (Side U c) d)

theorem need (s : Distinct U) (a : Active (rank A) d) : Need A d := by
  rcases classify a with h|f
  · exact .inl h
  refine .inr ⟨back s a f.2,?_⟩
  obtain ⟨_,P,i,l,no⟩ := a
  obtain ⟨c,w,r,t,_,hit⟩ := touch s f i l no
  exact ⟨c,w,r,t,hit⟩

theorem open_steps_iff (A : Plan U) (s : Distinct U) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314FirstMeet.Remaining (rank A) (Need A) :=
  Row314FirstMeet.criterion (fun _ a => need s a)

#print axioms rises
#print axioms upper
#print axioms floor
#print axioms still
#print axioms fund
#print axioms classify
#print axioms distinct
#print axioms paid
#print axioms unchanged
#print axioms fresh_of
#print axioms removed_of
#print axioms receipt
#print axioms pair
#print axioms back
#print axioms budget_iff
#print axioms crosses
#print axioms touch
#print axioms need
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayFence

namespace CollatzConjecture.Row314RelayReserve
open Row314CriticalTransfer (Valid Inv Active Distinct Link)
open Row314CriticalOriginal (old original_distinct)
open Row314CommonRank (Below)
open Row314RelayFence (Plan Kept Fresh Match cap rank)
open Row314RepriceLower (DirectImages)
open Row314DirectPaths (fifth exceptional checked tariff Offer safe)
open Row314PhysicalCore (leg check)
open Row314FourIntervalCore (Gate clock_label)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeLowPairRank (Q)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 80000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 8192

structure Entry where
  f : Form
  clock : ℕ
  gates : List Gate
  gain : ℕ

/-- Keep the actual lists of gates, including the caller's parameter. -/
inductive Book : Entry → Prop where
  | ray0 : Book ⟨⟨169400530,143327232⟩,16,[⟨⟨95287798,80621568⟩,12,false⟩,⟨⟨160798159,136048896⟩,8,false⟩],1⟩
  | ray1 : Book ⟨⟨217176274,143327232⟩,16,[⟨⟨122161654,80621568⟩,12,false⟩,⟨⟨206147791,136048896⟩,8,false⟩],1⟩
  | ray2 : Book ⟨⟨301156498,254803968⟩,20,[⟨⟨25096375,21233664⟩,18,true⟩,⟨⟨50192749,42467328⟩,19,false⟩,⟨⟨66923641,56623104⟩,21,true⟩],4⟩
  | ray3 : Book ⟨⟨386091154,254803968⟩,20,[⟨⟨32174263,21233664⟩,18,true⟩,⟨⟨64348525,42467328⟩,19,false⟩,⟨⟨57198664,37748736⟩,22,false⟩],6⟩
  | ray4 : Book ⟨⟨5086988434,4831838208⟩,29,[⟨⟨119226286,113246208⟩,22,true⟩],42⟩
  | ray5 : Book ⟨⟨5144340754,2579890176⟩,17,[⟨⟨3429560503,1719926784⟩,18,false⟩,⟨⟨13021612534,6530347008⟩,12,false⟩],0⟩
  | ray6 : Book ⟨⟨23149533394,11609505792⟩,16,[⟨⟨13021612534,6530347008⟩,12,false⟩,⟨⟨21973971151,11019960576⟩,8,false⟩],1⟩
  | ray7 : Book ⟨⟨41154726034,20639121408⟩,20,[⟨⟨38539039285,19327352832⟩,31,true⟩,⟨⟨6096996424,3057647616⟩,22,false⟩],1⟩
  | ray8 : Book ⟨⟨94931992018,77309411328⟩,33,[⟨⟨6674905675,5435817984⟩,26,false⟩],14⟩
  | ray9 : Book ⟨⟨136744552594,77309411328⟩,33,[⟨⟨570412324,322486272⟩,14,true⟩],239⟩
  | ray10 : Book ⟨⟨154156157074,77309411328⟩,33,[⟨⟨101731348,51018336⟩,5,true⟩],1515⟩
  | ray11 : Book ⟨⟨161728380370,154618822656⟩,34,[⟨⟨11371526740,10871635968⟩,27,false⟩],14⟩
  | ray12 : Book ⟨⟨173067324562,97844723712⟩,27,[⟨⟨38459405476,21743271936⟩,28,false⟩],4⟩
  | ray13 : Book ⟨⟨200822465746,173946175488⟩,31,[⟨⟨112962636982,97844723712⟩,27,false⟩,⟨⟨10052461225,8707129344⟩,14,false⟩],1⟩
  | ray14 : Book ⟨⟨280554874066,173946175488⟩,31,[⟨⟨157812116662,97844723712⟩,27,false⟩,⟨⟨14043583135,8707129344⟩,14,false⟩],1⟩
  | ray15 : Book ⟨⟨357017716882,309237645312⟩,35,[⟨⟨112962636982,97844723712⟩,27,false⟩,⟨⟨3769672960,3265173504⟩,11,true⟩],3⟩
  | ray16 : Book ⟨⟨498764220562,309237645312⟩,35,[⟨⟨157812116662,97844723712⟩,27,false⟩,⟨⟨7021791568,4353564672⟩,13,true⟩],3⟩
  | ray17 : Book ⟨⟨1112012375698,660451885056⟩,25,[⟨⟨65971437328,39182082048⟩,13,false⟩,⟨⟨791657247934,470184984576⟩,15,false⟩],1⟩
  | ray18 : Book ⟨⟨1387729143442,1174136684544⟩,29,[⟨⟨82328657680,69657034752⟩,17,false⟩,⟨⟨351665574895,297538935552⟩,8,false⟩],3⟩
  | ray19 : Book ⟨⟨1451960903314,1391569403904⟩,34,[⟨⟨3589136749,3439853568⟩,19,true⟩],404⟩
  | ray20 : Book ⟨⟨1471344879250,1391569403904⟩,34,[⟨⟨5455578700,5159780352⟩,18,false⟩],269⟩
  | ray21 : Book ⟨⟨1625963701906,1391569403904⟩,34,[⟨⟨6028887628,5159780352⟩,18,false⟩],269⟩
  | ray22 : Book ⟨⟨1761198548626,1391569403904⟩,34,[⟨⟨4353548653,3439853568⟩,19,true⟩],404⟩
  | ray23 : Book ⟨⟨1779108038290,1174136684544⟩,29,[⟨⟨105547669264,69657034752⟩,17,false⟩,⟨⟨450845220079,297538935552⟩,8,false⟩],3⟩
  | ray24 : Book ⟨⟨1779342873490,1391569403904⟩,34,[⟨⟨52780800565,41278242816⟩,21,false⟩,⟨⟨26390400283,20639121408⟩,20,true⟩],33⟩
  | ray25 : Book ⟨⟨2089820169874,1391569403904⟩,34,[⟨⟨7748814412,5159780352⟩,18,false⟩],269⟩
  | ray26 : Book ⟨⟨2225055016594,1391569403904⟩,34,[⟨⟨5500166509,3439853568⟩,19,true⟩],404⟩
  | ray27 : Book ⟨⟨2379673839250,1391569403904⟩,34,[⟨⟨4131378190,2415919104⟩,28,false⟩],576⟩
  | ray28 : Book ⟨⟨2399057815186,1391569403904⟩,34,[⟨⟨8895432268,5159780352⟩,18,false⟩],269⟩
  | ray29 : Book ⟨⟨5004055690642,2972033482752⟩,24,[⟨⟨988455445048,587068342272⟩,28,false⟩],5⟩
  | ray30 : Book ⟨⟨6005282197906,4696546738176⟩,31,[⟨⟨166813394383,130459631616⟩,29,true⟩],36⟩
  | ray31 : Book ⟨⟨6244781145490,5283615080448⟩,28,[⟨⟨616768508188,521838526464⟩,31,false⟩],10⟩
  | ray32 : Book ⟨⟨6728384849554,4174708211712⟩,34,[⟨⟨24948082252,15479341056⟩,18,false⟩],269⟩
  | ray33 : Book ⟨⟨7346860140178,4174708211712⟩,34,[⟨⟨27241317964,15479341056⟩,18,false⟩],269⟩
  | ray34 : Book ⟨⟨7482094986898,4174708211712⟩,34,[⟨⟨8659832158,4831838208⟩,29,false⟩],864⟩
  | ray35 : Book ⟨⟨8005986172306,5283615080448⟩,28,[⟨⟨790714683676,521838526464⟩,31,false⟩],10⟩
  | ray36 : Book ⟨⟨8100570277522,4174708211712⟩,34,[⟨⟨10547617546,5435817984⟩,26,false⟩],768⟩
  | ray37 : Book ⟨⟨8896099005586,5283615080448⟩,28,[⟨⟨791657247934,470184984576⟩,15,false⟩],11⟩
  | ray38 : Book ⟨⟨11101833147538,9393093476352⟩,32,[⟨⟨351665574895,297538935552⟩,8,false⟩],31⟩
  | ray39 : Book ⟨⟨14232864306322,9393093476352⟩,32,[⟨⟨450845220079,297538935552⟩,8,false⟩],31⟩
  | ray40 : Book ⟨⟨27023769890578,21134460321792⟩,30,[⟨⟨17833634335,13947137604⟩,2,false⟩],1515⟩
  | ray41 : Book ⟨⟨189640977565330,95105071448064⟩,29,[⟨⟨11250673229584,5642219814912⟩,17,false⟩,⟨⟨48057074908399,24100653779712⟩,8,false⟩],3⟩
  | ray42 : Book ⟨⟨853384399043986,427972821516288⟩,28,[⟨⟨84284878917916,42268920643584⟩,31,false⟩],10⟩
  | ray43 : Book ⟨⟨1517127820522642,760840571584512⟩,32,[⟨⟨48057074908399,24100653779712⟩,8,false⟩],31⟩

def audit (e : Entry) : Bool := checked e.f e.clock e.gates &&
  e.gates.all (fun g => decide (e.gain*g.atIndex.constant < e.f.constant ∧
    e.gain*g.atIndex.slope ≤ e.f.slope))

variable {b c d t y k : ℕ} {P G : ℕ → Prop} {U : ℕ → ℕ} {e : Entry} {g : Gate}

theorem sound (r : Book e) : audit e=true := by cases r <;> decide +kernel

theorem catalogue (h : DirectImages b) : ∃ e, Book e ∧ ∃ t, b=value e.f t := by
  cases h with
  | ray0 t => exact ⟨_,.ray0,t,rfl⟩
  | ray1 t => exact ⟨_,.ray1,t,rfl⟩
  | ray2 t => exact ⟨_,.ray2,t,rfl⟩
  | ray3 t => exact ⟨_,.ray3,t,rfl⟩
  | ray4 t => exact ⟨_,.ray4,t,rfl⟩
  | ray5 t => exact ⟨_,.ray5,t,rfl⟩
  | ray6 t => exact ⟨_,.ray6,t,rfl⟩
  | ray7 t => exact ⟨_,.ray7,t,rfl⟩
  | ray8 t => exact ⟨_,.ray8,t,rfl⟩
  | ray9 t => exact ⟨_,.ray9,t,rfl⟩
  | ray10 t => exact ⟨_,.ray10,t,rfl⟩
  | ray11 t => exact ⟨_,.ray11,t,rfl⟩
  | ray12 t => exact ⟨_,.ray12,t,rfl⟩
  | ray13 t => exact ⟨_,.ray13,t,rfl⟩
  | ray14 t => exact ⟨_,.ray14,t,rfl⟩
  | ray15 t => exact ⟨_,.ray15,t,rfl⟩
  | ray16 t => exact ⟨_,.ray16,t,rfl⟩
  | ray17 t => exact ⟨_,.ray17,t,rfl⟩
  | ray18 t => exact ⟨_,.ray18,t,rfl⟩
  | ray19 t => exact ⟨_,.ray19,t,rfl⟩
  | ray20 t => exact ⟨_,.ray20,t,rfl⟩
  | ray21 t => exact ⟨_,.ray21,t,rfl⟩
  | ray22 t => exact ⟨_,.ray22,t,rfl⟩
  | ray23 t => exact ⟨_,.ray23,t,rfl⟩
  | ray24 t => exact ⟨_,.ray24,t,rfl⟩
  | ray25 t => exact ⟨_,.ray25,t,rfl⟩
  | ray26 t => exact ⟨_,.ray26,t,rfl⟩
  | ray27 t => exact ⟨_,.ray27,t,rfl⟩
  | ray28 t => exact ⟨_,.ray28,t,rfl⟩
  | ray29 t => exact ⟨_,.ray29,t,rfl⟩
  | ray30 t => exact ⟨_,.ray30,t,rfl⟩
  | ray31 t => exact ⟨_,.ray31,t,rfl⟩
  | ray32 t => exact ⟨_,.ray32,t,rfl⟩
  | ray33 t => exact ⟨_,.ray33,t,rfl⟩
  | ray34 t => exact ⟨_,.ray34,t,rfl⟩
  | ray35 t => exact ⟨_,.ray35,t,rfl⟩
  | ray36 t => exact ⟨_,.ray36,t,rfl⟩
  | ray37 t => exact ⟨_,.ray37,t,rfl⟩
  | ray38 t => exact ⟨_,.ray38,t,rfl⟩
  | ray39 t => exact ⟨_,.ray39,t,rfl⟩
  | ray40 t => exact ⟨_,.ray40,t,rfl⟩
  | ray41 t => exact ⟨_,.ray41,t,rfl⟩
  | ray42 t => exact ⟨_,.ray42,t,rfl⟩
  | ray43 t => exact ⟨_,.ray43,t,rfl⟩

theorem gates (r : Book e) (m : g∈e.gates) (t : ℕ) :
    Offer (value g.atIndex t) ∧ e.gain*value g.atIndex t < value e.f t ∧
    (256*value g.atIndex t<243*value e.f t ∨
      (value e.f t=value fifth t ∧ 32*value g.atIndex t=81*value e.f t+14)) := by
  obtain ⟨v,gs⟩ := Bool.and_eq_true_iff.mp (sound r)
  obtain ⟨_,fees⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨inside,ok⟩ := of_decide_eq_true (List.all_eq_true.mp fees _ m)
  obtain ⟨c,s⟩ := of_decide_eq_true (List.all_eq_true.mp gs _ m)
  refine ⟨⟨_,inside,t,rfl⟩,?_,?_⟩
  · have h := Nat.mul_le_mul_right t s
    unfold value
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le c h
  rcases ok with ⟨p,q⟩|⟨a,z⟩
  · left
    have h := Nat.mul_le_mul_right t q
    unfold value
    rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le p h
  right
  rw [a,z]
  refine ⟨rfl,?_⟩
  change 32*(13021612534+6530347008*t)=81*(5144340754+2579890176*t)+14
  omega

theorem walk {x y : Form} {gs : List Gate} (i : Inv P)
    (pass : check y x gs=true) (pay : ∀ g∈gs, Q P (value g.atIndex t)) :
    P (value x t) ↔ P (value y t) := by
  induction gs generalizing x with
  | nil =>
    have eq : x=y := of_decide_eq_true pass
    rw [eq]
  | cons g gs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨p,u,rfl⟩ := of_decide_eq_true first
    exact (leg i p u (pay g (List.mem_cons_self ..))).trans
      (ih rest (fun d m => pay _ (List.mem_cons_of_mem _ m)))

theorem path (r : Book e) (h : b=value e.f t) (i : Inv P)
    (pay : ∀ g∈e.gates, Q P (value g.atIndex t)) : Q P b := by
  obtain ⟨v,_⟩ := Bool.and_eq_true_iff.mp (sound r)
  obtain ⟨all,_⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨sz,links⟩ := Bool.and_eq_true_iff.mp all
  obtain ⟨pos,dvd⟩ := of_decide_eq_true sz
  have l := clock_label i e.f e.clock t dvd
  have u := clock_label i (upper e.f) e.clock t (dvd_mul_of_dvd_right dvd 9)
  rw [upper_value e.f t pos] at u
  rw [h]
  exact l.trans ((walk i links pay).trans u.symm)

def Selected (G : ℕ → Prop) (b : ℕ) := DirectImages b ∧ G b

def Used (b y : ℕ) : Prop :=
  ∃ e, Book e ∧ ∃ t, b=value e.f t ∧ ∃ g∈e.gates, y=value g.atIndex t

def Scale (U : ℕ → ℕ) : Prop := ∀ b, Active U b → DirectImages b → b≤U b

def Slot (U : ℕ → ℕ) (G : ℕ → Prop) (d : ℕ) : Prop :=
  ¬Active U d ∧ ∃ b, Active U b ∧ Selected G b ∧ Used b d ∧ U b<U d

theorem allowed (u : Used b y) : Offer y ∧ y≤3*b := by
  obtain ⟨a,r,t,rfl,g,m,rfl⟩ := u
  obtain ⟨o,_,q⟩ := gates r m t
  have p := (safe o).1.1
  exact ⟨o,by rcases q with z|⟨_,z⟩ <;> omega⟩

theorem off (o : Offer d) (h : DirectImages b) : d≠b := by
  have p := (safe o).2
  have q := Row314DirectRank.one h
  omega

theorem sell (h : Slot U G d) : Offer d := by
  obtain ⟨_,_,_,_,u,_⟩ := h
  exact (allowed u).1

theorem more (s : Distinct U) (a : Active U b) (sel : Selected G b)
    (u : Used b y) (i : Inv P) (l : Below U P b) (no : ¬Q P y) : U b < U y := by
  have o := (allowed u).1
  have v := (safe o).1
  rcases lt_trichotomy (U b) (U y) with lt|eq|lt
  · exact lt
  · have y' : Active U y := ⟨v,P,i,fun z p r t => l z p r (t.trans_eq eq.symm),no⟩
    exact (off o sel.1 (s y' a eq.symm)).elim
  exact (no (l _ v.1 v.2 lt)).elim

/-- Order offers physically. Leave room between them for every retained
gate of an old-cheaper source, including the exceptional gate of ray 5. -/
def fee (U : ℕ → ℕ) (d : ℕ) := 3*cap U d
theorem ordered (U : ℕ → ℕ) : StrictMono (fee U) :=
  fun _ _ lt => Nat.mul_lt_mul_of_pos_left (Row314RelayFence.rises U lt) (by decide : 0<3)

theorem large (U : ℕ → ℕ) (k : ℕ) : k ≤ fee U k := by
  have h := Row314RelayFence.size U k
  unfold fee
  omega

noncomputable def plan (s : Distinct U) (z : Scale U) (G : ℕ → Prop) : Plan U where
  remove := Selected G
  offer := Slot U G
  bill := fee U
  budget := fun k => fee U (3*k)
  covers := fun k => le_trans (show k ≤ 3*k by omega) (large _ _)
  ascending := fun _ _ l => (ordered U).monotone (Nat.mul_le_mul_left _ l)
  separate := fun d h r => off (sell h) r.1 rfl
  valid := fun d h => (safe (sell h)).1
  large := fun _ _ => large U _
  inject := fun _ _ _ _ e => (ordered U).injective e
  step := by
    intro b a sel P i l held cash
    obtain ⟨e,r,t,h⟩ := catalogue sel.1
    apply path r h i
    intro g m
    let y := value g.atIndex t
    have u : Used b y := ⟨e,r,t,h,g,m,rfl⟩
    obtain ⟨o,q⟩ := allowed u
    have k := q.trans (Nat.mul_le_mul_left 3 (z b a sel.1))
    by_cases ay : Active U y
    · exact held y ay (fun j => off o j.1 rfl)
        ((Row314RelayFence.upper U y).trans ((Row314RelayFence.rises U).monotone (k.trans (large U _))))
    by_contra no
    have v : Slot U G y := ⟨ay,b,a,sel,u,more s a sel u i l no⟩
    exact no (cash y v ((ordered U).monotone k))

variable {s : Distinct U} {z : Scale U}

/-- Every checked occurrence of a replaced buyer has an actual failing gate
at least as large as the new address. This need not be the address itself. -/
theorem witness (m : Match (plan s z G) b d) (r : Book e) (h : b=value e.f t) :
    ∃ g∈e.gates, d≤value g.atIndex t ∧ ¬Active U (value g.atIndex t) ∧
      U b<U (value g.atIndex t) := by
  obtain ⟨P,i,l,q,no⟩ := m.1.separated
  have a := m.1.active
  have sel : Selected G b := m.2.1
  obtain ⟨held,cash⟩ := (Row314RelayFence.budget_iff m.2.2.1 i).mp q
  have high := m.2.2.2.1
  by_contra none
  apply no
  apply path r h i
  intro g mem
  let y := value g.atIndex t
  have u : Used b y := ⟨e,r,t,h,g,mem,rfl⟩
  obtain ⟨o,v⟩ := allowed u
  by_cases ay : Active U y
  · have le := (z b a sel.1).trans (high.le.trans (Row314RelayFence.upper U d))
    have bound : y ≤ fee U d := v.trans (Nat.mul_le_mul_left 3 le)
    exact held y ⟨ay,fun j => off o (show Selected G y from j).1 rfl⟩
      ((Row314RelayFence.upper U y).trans ((Row314RelayFence.rises U).monotone bound))
  by_contra ny
  have late := more s a sel u i l ny
  have v' : Slot U G y := ⟨ay,b,a,sel,u,late⟩
  have le : d ≤ y := le_of_not_gt (fun lt => ny (cash y v' (ordered U lt)))
  exact none ⟨g,mem,le,ay,late⟩

def Limit (b d : ℕ) : Prop :=
  ∀ e, Book e → ∀ t, b=value e.f t →
    (∃ g∈e.gates, d≤value g.atIndex t) ∧ e.gain*d<b ∧
    (256*d<243*b ∨ (b=value fifth t ∧ 32*d≤81*b+14))

theorem limit (m : Match (plan s z G) b d) : Limit b d := by
  intro e r t h
  obtain ⟨g,mem,le,_⟩ := witness m r h
  obtain ⟨_,lt,case'⟩ := gates r mem t
  rw [h]
  exact ⟨⟨_,mem,le⟩,(Nat.mul_le_mul_left _ le).trans_lt lt,
    case'.imp (fun _ => by omega) (fun f => ⟨f.1,by have := f.2;omega⟩)⟩

def Bound (b d : ℕ) : Prop :=
  (256*d<243*b ∧ 20*d<19*b) ∨ (∃ t, b=value fifth t ∧ 32*d≤81*b+14)

theorem bound (m : Match (plan s z G) b d) : Bound b d := by
  obtain ⟨e,r,t,h⟩ := catalogue (show Selected G b from m.2.1).1
  rcases (limit m e r t h).2.2 with lt|u
  · exact .inl ⟨lt,by omega⟩
  exact .inr ⟨t,u⟩

def Receipt (s : Distinct U) (z : Scale U) (G : ℕ → Prop) (b d : ℕ) : Prop :=
  Match (plan s z G) b d ∧ Slot U G d ∧ Limit b d ∧ Bound b d

theorem exchange (s : Distinct U) (z : Scale U) (a : Active U b) (h : Selected G b) :
    ∃! d, Receipt s z G b d := by
  obtain ⟨d,m,un⟩ := Row314RelayFence.pair (A:=plan s z G) s a h
  exact ⟨d,⟨m,m.2.2.1.1,limit m,bound m⟩,fun _ k => un _ k.1⟩

theorem reverse (a : Active (rank (plan s z G)) d) (na : ¬Active U d) :
    ∃! b, Receipt s z G b d := by
  obtain ⟨b,m,un⟩ := Row314RelayFence.back s a na
  exact ⟨b,⟨m,m.2.2.1.1,limit m,bound m⟩,fun _ k => un _ k.1⟩

theorem no_selected (a : Active (rank (plan s z G)) d) : ¬Selected G d :=
  fun h => (Row314MinimumRank.paid_iff a.1).mp
    (Row314RelayFence.paid (A:=plan s z G) h a.1) a

theorem keep (s : Distinct U) (z : Scale U) (a : Active U b) (nr : ¬Selected G b) :
    Link U b (rank (plan s z G)) b :=
  Row314RelayFence.still ⟨a,nr⟩

theorem same (s : Distinct U) (z : Scale U) (v : Valid d)
    (nr : ¬Selected G d) (off : ¬Slot U G d) :
    Row314MinimumRank.Paid (rank (plan s z G)) d ↔ Row314MinimumRank.Paid U d :=
  Row314RelayFence.unchanged nr off v

theorem price (s : Distinct U) (z : Scale U) (h : Slot U G d) (i : Inv P) :
    Below (rank (plan s z G)) P d ↔
      (∀ y, Active U y → ¬Selected G y → U y ≤ cap U (fee U d) → Q P y) ∧
      (∀ y, Slot U G y → y < d → Q P y) := by
  rw [Row314RelayFence.budget_iff (show Fresh (plan s z G) d from ⟨h,h.1⟩) i]
  exact ⟨fun k => ⟨fun y a n => k.1 y ⟨a,n⟩,fun y o l => k.2 y o (ordered U l)⟩,
    fun k => ⟨fun y a => k.1 y a.1 a.2,fun y o l => k.2 y o ((ordered U).lt_iff_lt.mp l)⟩⟩

theorem original : Scale old := fun _ _ h => Row314DirectRank.floor h

theorem common : Scale Row314CommonSparse.cost := by
  intro b _ h
  have ph := Row314DirectRank.one h
  rw [Row314CommonSparse.protected_at (by omega : b%144≠10)]
  have le := Row314DirectRank.floor h
  omega

abbrev allRows : ℕ → Prop := fun _ => True

theorem direct (a : Active old b) (h : DirectImages b) :
    ∃! d, Receipt original_distinct original allRows b d :=
  exchange original_distinct original a ⟨h,trivial⟩

theorem sparse (a : Active Row314CommonSparse.cost b) (h : DirectImages b) :
    ∃! d, Receipt Row314CommonSparse.distinct common allRows b d :=
  exchange Row314CommonSparse.distinct common a ⟨h,trivial⟩

def Need (s : Distinct U) (z : Scale U) (prior : ℕ → Prop) (d : ℕ) :=
  ¬DirectImages d ∧ (prior d ∨
    ((∃! b, Receipt s z allRows b d) ∧
      ∃ c, Active U c ∧ DirectImages c ∧ U c<U d ∧ ¬Q (Row314RankCut.Side U c) d))

theorem needed {prior : ℕ → Prop} (past : ∀ y, Active U y → prior y)
    (a : Active (rank (plan s z allRows)) d) : Need s z prior d := by
  refine ⟨fun h => no_selected a ⟨h,trivial⟩,?_⟩
  by_cases old' : Active U d
  · exact .inl (past _ old')
  refine .inr ⟨reverse a old',?_⟩
  have f := (Row314RelayFence.classify a).resolve_left (fun k => old' k.1)
  obtain ⟨_,P,i,l,no⟩ := a
  obtain ⟨c,y,r,t,_,hit⟩ := Row314RelayFence.touch s f i l no
  exact ⟨c,y,(show Selected allRows c from r).1,t,hit⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314FirstMeet.Remaining (rank (plan original_distinct original allRows))
      (Need original_distinct original Row314DirectRank.Guarded) :=
  Row314FirstMeet.criterion (fun _ a => needed (fun _ h => Row314DirectRank.guarded h) a)

theorem sparse_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314FirstMeet.Remaining (rank (plan Row314CommonSparse.distinct common allRows))
      (Need Row314CommonSparse.distinct common Row314CommonSparse.Needed) :=
  Row314FirstMeet.criterion (fun _ a => needed (fun _ h => Row314CommonSparse.needed h) a)

#print axioms sound
#print axioms catalogue
#print axioms gates
#print axioms path
#print axioms allowed
#print axioms more
#print axioms witness
#print axioms limit
#print axioms bound
#print axioms exchange
#print axioms reverse
#print axioms no_selected
#print axioms keep
#print axioms same
#print axioms price
#print axioms direct
#print axioms sparse
#print axioms needed
#print axioms open_steps_iff
#print axioms sparse_iff
end CollatzConjecture.Row314RelayReserve
