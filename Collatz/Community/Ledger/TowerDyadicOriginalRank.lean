import Collatz.Community.Ledger.TowerReturnOriginalRank
import Collatz.Community.Ledger.TowerDyadicDiscount
import Collatz.Community.Ledger.TowerDyadicPhysical

namespace CollatzConjecture.TowerDyadicOriginalRank
open Function PhysicalBinaryRank AdjacentTowerPayments RankedTowerClockMeetings
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open TowerReturnWords (ReturnPrice Active)
open TowerDyadicSkew (exponent crest)
open TowerDyadicPhysical (index unit parent)

def Small (B n : ℕ) := 0<n ∧ 196609*n<B

def Cash (B s v : ℕ) : Prop := ∃ j : ℕ,
  Small B (shortcutStep^[j] (3^(s+2)*v-1)) ∧
  Small B (shortcutStep^[j] (3*(3^(s+2)*v)-1)) ∧
  Small B (shortcutStep^[j] (9*(3^(s+2)*v)-1))

def Paid (B u : ℕ) : Prop := ∃ s v : ℕ, Odd v ∧ u=2^s*v ∧ Cash B s v

theorem dyadic_cash {B s v m z : ℕ} (time : 64+4*s ≤ m) (pz : 0<z)
    (form : 3^(s+2)*v=1+2^(exponent m)*z) (fee : 2^s*v ≤ 2*B) : Cash B s v := by
  obtain ⟨a,b,c⟩:=TowerDyadicDiscount.endpoints (by omega : 0 < m) form
  have money:=TowerDyadicDiscount.affordable time pz form fee
  have unit_le : z ≤ 3^(m+1)*z := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨exponent m,?_,?_,?_⟩ <;> unfold Small <;> first
    | rw [a];exact ⟨pz,by omega⟩
    | rw [b];exact ⟨by omega,money⟩
    | rw [c];exact ⟨by omega,money⟩

theorem pay {B s v : ℕ} (cash : Cash B s v) {P : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (wallet : ∀ n, Small B n → (P n ↔ P 1)) :
    Tower P s v ∧ SameCofactorTowerGap.Gap P (s+2) 2 v := by
  obtain ⟨j,a,b,c⟩:=cash
  have label (x : ℕ) (small : Small B (shortcutStep^[j] x)) : P x ↔ P 1 :=
    (OneFamilyChainEndToEnd.label_iterate inv j x).trans (wallet _ small)
  have mid : 3^(s+3)*v=3*(3^(s+2)*v) := by rw [show s+3=(s+2)+1 by omega,pow_succ];ring
  have top : 3^((s+2)+2)*v=9*(3^(s+2)*v) := by rw [pow_add (3:ℕ) (s+2) 2];ring
  change (P _ ↔ P (3^(s+3)*v-1)) ∧ (P _ ↔ P (3^((s+2)+2)*v-1))
  rw [mid,top]
  exact ⟨(label _ a).trans (label _ b).symm,(label _ a).trans (label _ c).symm⟩

private theorem remove_paid {P : ℕ→Prop} {B d cap : ℕ} {covered payFn : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (wallet : ∀ n, Small B n → (P n ↔ P 1)) :
    OddWindow P d cap covered payFn ↔ OddWindow P d cap (fun u => covered u ∨ Paid B u) payFn := by
  constructor
  · intro bank s v odd unit3 phase wall fee off earlier fresh upper
    exact bank s v odd unit3 phase wall fee (fun h => off (Or.inl h)) earlier fresh upper
  · intro bank s v odd unit3 phase wall fee off earlier fresh upper
    by_cases hit : Paid B (2^s*v)
    · obtain ⟨t,w,ow,eq,cash⟩:=hit
      obtain ⟨rfl,rfl⟩:=TowerReturnWords.odd_coordinates odd ow eq
      exact (pay cash inv wallet).1
    · exact bank s v odd unit3 phase wall fee (fun h => h.elim off hit) earlier fresh upper

def SparseRemaining : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B →
    OddWindow P 2 B (fun u => (((196609*(8*u-1) ≤ B ∨ EarlierSparse B u) ∨ ChartPrice u) ∨ ReturnPrice u) ∨ Paid B u)
      (fun n => 196609*n ≤ B)

def ThreeRemaining : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
    OddWindow P (threeDen B) (threeCap B) (fun u => ((threeCovered B u ∨ ChartPrice u) ∨ ReturnPrice u) ∨ Paid B u)
      (fun n => 1024*n<B)

private theorem sparse_wallet {P : ℕ→Prop} {B : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) (sp : S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) :
    ∀ n, Small B n → (P n ↔ P 1) :=
  fun _ h => OneFamilyStepBridge.labels_of_sparse_below inv sp below h.1 h.2.le

private theorem three_wallet {P : ℕ→Prop} {B : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (bot : TriplingNineStackedThree.Bottom B) (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B) :
    ∀ n, Small B n → (P n ↔ P 1) := by
  intro n h
  obtain ⟨pos,fee⟩:=h
  apply NativeBottom1024.native_interval inv below pos
  rw [ThreeOriginalPrices.rank_bottom B bot]
  omega

theorem original_ranks :
    ((∀ n, 0<n → ReachesOne n) ↔ SparseRemaining) ∧
    ((∀ n, 0<n → ReachesOne n) ↔ ThreeRemaining) := by
  constructor
  · rw [TowerReturnWords.original_ranks.1]
    constructor
    · intro bank P inv B bp sp res below
      exact (remove_paid inv (sparse_wallet inv sp below)).mp (bank P inv B bp sp res below)
    · intro bank P inv B bp sp res below
      exact (remove_paid inv (sparse_wallet inv sp below)).mpr (bank P inv B bp sp res below)
  · rw [TowerReturnWords.original_ranks.2]
    constructor
    · intro bank P inv B bot below
      exact (remove_paid inv (three_wallet inv bot below)).mp (bank P inv B bot below)
    · intro bank P inv B bot below
      exact (remove_paid inv (three_wallet inv bot below)).mpr (bank P inv B bot below)

set_option maxHeartbeats 3000000 in
private theorem prior {B v k : ℕ} (eq : 81*v=1+1024*k) (mod3 : v%3=1)
    (bot : B%144=91) (lo : 16*v ≤ B) (hi : B<32*v) :
    Active B 2 v ∧ ¬ReturnPrice (2^2*v) := by
  have odd : Odd v := Nat.odd_iff.mpr (by omega)
  have old:=TowerReturnWords.off_chart_of_crest (s:=2) odd (by change (81*v)%8=1;omega)
  have fresh : ¬ReturnPrice (2^2*v) := by
    rintro ⟨s,y,w,oy,form,h⟩
    obtain ⟨rfl,rfl⟩:=TowerReturnWords.odd_coordinates odd oy form
    have h':=(TowerReturnWords.named_facts h).1
    change (81*v)%1024=841 at h'
    omega
  have early : ¬EarlierSparse B (2^2*v) := fun h => TowerClockUnpaid.no_sparse_double (by decide : 1 ≤ 2) h.1
  let r:=1+1152*k
  have mass : 729*v=1+8*r := by dsimp [r];omega
  have big : B<r := by omega
  have upper (wallet : ℕ→Prop) (no : ¬wallet r) : UpperUnpaid wallet 2 v := by
    intro _
    refine ⟨3,r,by decide,⟨576*k,by dsimp [r];omega⟩,mass,?_,no,by decide,by decide⟩
    change 9*(4*v) ≤ 8*(r+1);omega
  have bank (wallet : ℕ→Prop) : ¬Funded wallet 2 v := by
    rintro ⟨q,y,rec,_,_⟩
    have bad:=rec.2.2
    change 729*v=1+32*(4^q*y) at bad
    omega
  refine ⟨⟨odd,by omega,?_,?_,?_,?_,?_,?_,bank,upper _ (by omega),upper _ (by omega)⟩,fresh⟩
  · change (9*v)%4=1;omega
  · change ¬2097152 ∣ 729*v-1
    intro bad
    have small:=dvd_trans (by decide : 16 ∣ 2097152) bad
    obtain ⟨q,hq⟩:=small
    clear bad
    omega
  · change 2*(4*v) ≤ B;omega
  · simp [threeDen,threeCap,bot];omega
  · exact fun h => h.elim (fun h' => h'.elim (by change ¬196609*(8*(4*v)-1) ≤ B;omega) early) old
  · exact fun h => h.elim (by change ¬1024*(8*(4*v)-1)<B;omega) old

/-- For every skew budget K there is a real, previously active bottom-row
price. The original rank pays it even though every ordinary meeting above
the terminal cycle requires strictly more than K steps of skew. -/
theorem paid_beyond_any_skew (K : ℕ) :
    ∃ t, TriplingNineStackedThree.Bottom (parent t) ∧ Active (parent t) 2 (unit t) ∧
      ¬ReturnPrice (2^2*unit t) ∧ Cash (parent t) 2 (unit t) ∧
      ∀ i j : ℕ, 2<shortcutStep^[i] (81*unit t-1) →
        (shortcutStep^[i] (81*unit t-1)=shortcutStep^[j] (3*(81*unit t)-1) ∨
         shortcutStep^[i] (81*unit t-1)=shortcutStep^[j] (9*(81*unit t)-1)) → i+K<j := by
  let t:=K+1
  obtain ⟨form,mod3,⟨k,phase⟩,bot,lo,hi⟩:=TowerDyadicPhysical.location t
  obtain ⟨act,fresh⟩:=prior (form.trans phase) mod3 bot lo hi
  have big : 64+4*2 ≤ index t := by dsimp [t,index];omega
  have cash : Cash (parent t) 2 (unit t) := by
    apply dyadic_cash (m:=index t) (z:=1) big (by decide)
    · change 81*unit t=1+2^(exponent (index t))*1
      rw [form,crest];omega
    · change 4*unit t ≤ 2*parent t;omega
  refine ⟨t,Or.inr (Or.inl bot),act,fresh,cash,?_⟩
  rw [form]
  intro i j above hit
  have lag:=TowerDyadicSkew.both (index t) i j (by omega) above hit
  have hk : K ≤ index t := by dsimp [t,index];omega
  omega

#print axioms dyadic_cash
#print axioms pay
#print axioms original_ranks
#print axioms paid_beyond_any_skew
end CollatzConjecture.TowerDyadicOriginalRank


namespace CollatzConjecture.TowerDyadicExactLag
open Function TowerMeetingOffsets TowerDyadicSkew
open private split_time before from Collatz.Community.Ledger.TowerMeetingOffsets

private theorem append_first {y r a b : ℕ} (reach : shortcutStep^[a] y=r) (large : 2<r)
    (h : First r b) : First y (a+b) := by
  refine ⟨by rw [split_time,reach];exact h.1,?_⟩
  intro k early one
  by_cases le : a ≤ k
  · obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le le
    rw [split_time,reach] at one
    exact h.2 l (by omega) one
  obtain ⟨l,e⟩:=Nat.exists_eq_add_of_le (show k ≤ a by omega)
  rw [e,split_time,one,cycle] at reach
  split at reach <;> omega

/-- The signed offset of a preterminal meeting is *exactly* the first-one
time of the smaller exponential target. If that target does not reach one,
no such meeting exists. Either outcome is allowed. -/
theorem exact_lag {x y r a d : ℕ} (hx : First x a) (left : 3 ≤ a)
    (reach : shortcutStep^[a] y=r) (large : 2<r) :
    (∃ i : ℕ, shortcutStep^[i] x=shortcutStep^[i+d] y ∧ 2<shortcutStep^[i] x) ↔ First r d := by
  constructor
  · rintro ⟨i,eq,above⟩
    have small:=before hx above
    have residual:=(remaining hx small.le).1
    rw [eq] at residual
    have end_y : ∃ n : ℕ, shortcutStep^[n] y=1 :=
      ⟨(i+d)+(a-i),(split_time y (i+d) _).trans residual⟩
    let b:=Nat.find end_y
    have first : First y b := ⟨Nat.find_spec end_y,fun k hk => Nat.find_min end_y hk⟩
    have fixed:=offset_forced hx first eq above
    have out:=remaining first (by omega : a ≤ b)
    rw [reach,show b-a=d by omega] at out
    exact out
  · intro target_hit
    have yr:=append_first reach large target_hit
    have yy:=at_eight yr (by omega)
    have xx:=at_eight hx left
    refine ⟨a-3,?_,by rw [xx];decide⟩
    rw [xx,show a-3+d=a+d-3 by omega,yy]

theorem tower_lag (m d : ℕ) (pos : 0 < m) :
    ((∃ i : ℕ, shortcutStep^[i] (crest m-1)=shortcutStep^[i+d] (3*crest m-1) ∧
        2<shortcutStep^[i] (crest m-1)) ↔ First (target m) d) ∧
    ((∃ i : ℕ, shortcutStep^[i] (crest m-1)=shortcutStep^[i+d] (9*crest m-1) ∧
        2<shortcutStep^[i] (crest m-1)) ↔ First (target m) d) := by
  have big : 2 < target m := by
    have h : 0 < (3:ℕ)^m := by positivity
    unfold target;rw [pow_succ];omega
  have time : 3 ≤ exponent m := by unfold exponent;omega
  exact ⟨exact_lag (arm_prefix m).1 time (arm_prefix m).2 big,
         exact_lag (arm_prefix m).1 time (top_prefix m pos) big⟩
#print axioms tower_lag
end CollatzConjecture.TowerDyadicExactLag
