import Collatz.Community.Ledger.PowerThreadPair
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314BatchMixedPrice

/-!
# Unit offers and the exact minimum threshold at r14

Based on the PowerDirectBid proof by @jackrichardson (f8c9dd7a),
recovered by @jtsonis. The aggregate already contains the Community
copy of Row314BatchSiblingCircuits. Use that dependency throughout.

The namespace below spells out the same predicates as PowerTariffPaths,
PowerOwnerTariff and PowerOwnerRelease using the Community primitives.
The private reduction uses the corresponding PowerOwnerTariff proof.
There is no external price, coverage, activity or exclusion hypothesis.
The final theorem keeps the one-unit discount on a competing bid.
-/
namespace CollatzConjecture.PowerOfferPriceCases
open Row314CommonRank (Guard parent Below)
open Row314CostedPointed (K terminal cap)
open Row314CriticalOriginal (old L lp)
open Row314CriticalTransfer (Valid Active Distinct Link)
open Row314BatchRetainedShield (stock)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314NestedSiblingRule (Base)
open PowerThreadPair (Marked)
open ThreeLowPairRank (Q)
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private Callback Extra purchases from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private oldPaid five from Collatz.Community.Ledger.Row314CostedPointed
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
set_option maxHeartbeats 48000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

def Funded (c : ℕ) := ∀ W : ℕ → ℕ, (∀ d, W d≤K*stock d) → L*c ≤ W c →
   ∀ P : ℕ → Prop, Row314CriticalTransfer.Inv P → Below W P c → Q P c

section
variable {X : ℕ → Prop} {h b c d : ℕ} {P : ℕ → Prop}

def Affordable (X : ℕ → Prop) : Prop :=
  ∀ h b, Guard h → Base Extra h → h%8=7 → terminal h b → X b →
    2^30*b < stock (parent h)

def Covered (X : ℕ → Prop) : Prop :=
  ∀ b, X b → Marked b → Funded b

def Changed (X : ℕ → Prop) (b : ℕ) : Prop := X b ∧ Marked b

noncomputable def weight (X : ℕ → Prop) (b : ℕ) : ℕ := by
  classical
  exact if Changed X b then L*b else old b

private theorem raised (q : Changed X b) : weight X b=L*b := by
  unfold weight
  exact ite_eq_left q

private theorem kept (q : ¬Changed X b) : weight X b=old b := by
  unfold weight
  exact ite_eq_right q

private theorem unit (m : Marked b) : old b=b := by
  classical
  exact Row314CostlyTerminalLift.at_discount m

private theorem unchanged (m : ¬Marked b) : weight X b=K*stock b := by
  classical
  rw [kept (fun q => m q.2)]
  exact Row314CostlyTerminalLift.at_retained m

private theorem ceiling (X : ℕ → Prop) (c : ℕ) : weight X c ≤ K*stock c := by
  by_cases q : Changed X c
  · rw [raised q,L,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (oneLower c q.2.1.1)
  rw [kept q]
  exact Row314BatchMixedPrice.ceiling Extra _

private theorem lower (off : ¬Marked b) (below : Below (weight X) P b) : Below stock P b := by
  intro c cp ca lt
  apply below c cp ca
  rw [unchanged off]
  exact (ceiling X c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos _))

private theorem valid_mark (m : Marked c) : Valid c := by
  have a:=m.1.1
  unfold Valid
  omega

private theorem owner_price (a : Affordable X)
    (gd : Guard h) (res : Base Extra h) (branch : h%8=7)
    (edge : terminal h c) (mark : Marked c) (le : c≤cap*parent h) :
    weight X c < K*stock (parent h) := by
  by_cases chosen : X c
  · rw [raised ⟨chosen,mark⟩,L,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (a h c gd res branch edge chosen) (Nat.succ_pos _)
  rw [kept (fun q => chosen q.1),unit mark]
  have big : parent h ≤ stock (parent h) := by
    have live : ThreeRow224Price.Live (parent h) :=
      ⟨.inr (.inr ⟨h,rfl,gd⟩),.inr (by unfold parent;omega)⟩
    have val : stock (parent h)=fee (parent h)*parent h :=
      ThreeRow314Price.at_open314 live (by unfold parent;omega)
    rw [val]
    exact Nat.le_mul_of_pos_left _ (positive _)
  exact le.trans_lt ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self cap)
    (show 0<parent h by unfold parent;omega)).trans_le (Nat.mul_le_mul_left K big))

private theorem callback (a : Affordable X) (act : Active (weight X) b) :
    ∃ h, b=parent h ∧ Guard h ∧ Callback h := by
  classical
  by_cases marked : Marked b
  · obtain ⟨h,eq,gd⟩:=ownOne_admissible b marked.1
    exact ⟨h,eq,gd,.inr (eq ▸ marked)⟩
  obtain ⟨⟨pb,ab⟩,P,inv,below,bad⟩:=act
  have low:=lower marked below
  obtain ⟨h,rfl,gd⟩:=Row314LocalPayment.guarded_step inv
    ((positive 0).trans_le (tariff.bounded 0)) tariff.bounded pb ab low bad
  refine ⟨h,rfl,gd,?_⟩
  by_cases res : Base Extra h
  · rcases Row314CostedPointed.classify gd res with one|branch
    · exact .inl ⟨res,one⟩
    exfalso
    apply bad
    apply five inv branch
    intro c edge own size
    by_cases small : stock c < stock (parent h)
    · have x:=own.1
      exact low c (by omega) (by omega) small
    have m : Marked c := ⟨own,h,gd,res,branch,edge,le_of_not_gt small⟩
    have v := valid_mark m
    apply below c v.1 v.2
    rw [unchanged marked]
    exact owner_price a gd res branch edge m size
  exact (bad (oldPaid inv tariff (purchases inv) gd res low)).elim

private theorem class_price (a : Affordable X) (act : Active (weight X) b) :
    Row314CriticalOriginal.Two (weight X) b := by
  obtain ⟨h,rfl,_,cb⟩:=callback a act
  have one := (Row314CostedPointed.only_height_one cb).1
  refine ⟨one,?_⟩
  by_cases changed : Changed X (parent h)
  · exact .inr (raised changed)
  rw [kept changed]
  by_cases m : Marked (parent h)
  · exact .inl (unit m)
  have sh : Shield (parent h) := by
    rcases (cb.resolve_right m).1.1 with ⟨_,held⟩|⟨five,_⟩
    · exact held
    unfold parent at one
    omega
  exact .inr (Row314CriticalOriginal.at_shield one sh m)

private theorem paid (cov : Covered X) (q : Changed X b)
    (inv : Row314CriticalTransfer.Inv P) : Below (weight X) P b → Q P b :=
  cov b q.1 q.2 _ (ceiling X) (raised q).ge P inv

private theorem off (cov : Covered X) (act : Active (weight X) b) : ¬Changed X b := by
  obtain ⟨_,P,inv,l,bad⟩:=act
  exact fun q => bad (paid cov q inv l)

def Fits (b : ℕ) : Prop :=
  ∀ h, Guard h → Base Extra h → h%8=7 → terminal h b → 2^30*b<stock (parent h)

def Eligible (b : ℕ) := Fits b ∧ Funded b
noncomputable abbrev price := weight Eligible

private theorem affordable : Affordable Eligible := fun h _ gd base five term ok =>
  ok.1 h gd base five term

private theorem covered : Covered Eligible := fun _ ok _ => ok.2

theorem largest (a : Affordable X) (c : Covered X) (m : Marked b) (x : X b) :
    Eligible b := ⟨fun h gd base five term => a h b gd base five term x,c b x m⟩

end

abbrev M : ℕ := 2^72
def Offer (R : ℕ → ℕ → Prop) (v d : ℕ) :=
  Active price v ∧ R v d ∧ Row314OwnTwoLift.OwnOne d ∧ d < M*v

def Bid (R : ℕ → ℕ → Prop) (d k : ℕ) :=
  k=M*price d ∨ ∃ v, Offer R v d ∧ k=M*price v-1

private theorem exists_bid (R : ℕ → ℕ → Prop) (d : ℕ) : ∃ k, Bid R d k :=
  ⟨_,.inl rfl⟩

noncomputable def key (R : ℕ → ℕ → Prop) (d : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_bid R d)

variable {R : ℕ → ℕ → Prop} {v d : ℕ}

theorem two_pow_49_le_K : 2 ^ 49 ≤ K := by decide

theorem two_pow_49_le_L : 2 ^ 49 ≤ L := by decide

open private off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private old_floor from Collatz.Community.Ledger.ThreeLowPairRank

private theorem scale_pos : 0 < ThreeRow224Closed.scale := by decide +kernel
private theorem ceiling_pos : 0 < Row314TariffBottom.ceiling Row314FootRank.high := by
  decide +kernel

private theorem le_rank (b : ℕ) : b ≤ TriplingNineStackedThree.rank b := by
  unfold TriplingNineStackedThree.rank
  split
  · have w : 0 < TriplingNineStackedThree.weight (TriplingNineStackedThree.tier b) := by
      unfold TriplingNineStackedThree.tier
      split_ifs <;> decide +kernel
    exact Nat.le_mul_of_pos_left _ w
  · have w : 0 < TriplingNineStackedThree.weight 5 := by decide +kernel
    exact (Nat.le_mul_of_pos_left b (by decide : 0 < 152)).trans
      (Nat.le_mul_of_pos_left _ w)

private theorem le_six (b : ℕ) : b ≤ ThreeHeightSixRank.W b := by
  by_cases hb : TriplingNineStackedThree.Bottom b
  · exact old_floor b hb
  · rw [off_price b hb]
    exact (le_rank b).trans (Nat.le_mul_of_pos_left _ (by decide +kernel))

private theorem le_303 (b : ℕ) : b ≤ ThreeRow303Closed.weight b := by
  have fpos : 0 < ThreeLowPairRank.factor ThreeRow303Closed.budget b := by
    classical
    unfold ThreeLowPairRank.factor
    split_ifs <;> decide
  show b ≤ ThreeLowPairRank.factor ThreeRow303Closed.budget b * ThreeHeightSixRank.W b
  exact (le_six b).trans (Nat.le_mul_of_pos_left _ fpos)

private theorem le_W224 {price : ℕ → ℕ} {ceiling : ℕ} (pp : ∀ b, 0 < price b)
    (cp : 0 < ceiling) (b : ℕ) : b ≤ ThreeRow224Price.W price ceiling b := by
  by_cases live : ThreeRow224Price.Live b
  · rw [ThreeRow224Price.at_live live]
    exact Nat.le_mul_of_pos_left _ (pp b)
  · have e : ThreeRow224Price.W price ceiling b =
        ceiling * ThreeRow303Closed.weight b := by
      unfold ThreeRow224Price.W
      exact ite_eq_right live
    rw [e]
    exact (le_303 b).trans (Nat.le_mul_of_pos_left _ cp)

private theorem le_price314 {L : ℕ} {price : ℕ → ℕ} {multiplier : ℕ} (lp : 0 < L)
    (mp : 0 < multiplier) (pp : ∀ b, 0 < price b) (b : ℕ) :
    b ≤ ThreeRow314Price.weight L price multiplier b := by
  apply le_W224 _ (Nat.mul_pos mp (Nat.pow_pos lp))
  intro c
  unfold ThreeRow314Price.coefficient
  split
  · exact pp c
  · exact Nat.mul_pos mp (Nat.pow_pos lp)

theorem le_stock (v : ℕ) : v ≤ stock v :=
  le_price314 scale_pos ceiling_pos positive v

/-- An Offer bidder: height-one residue, price `v` or `L * v`, not Changed. -/
theorem offer_price_cases (o : Offer R v d) :
    v % 576 = 82 ∧ (price v = v ∨ price v = L * v) ∧ ¬Changed Eligible v := by
  obtain ⟨one, cases⟩ :=
    class_price affordable o.1
  exact ⟨one, cases, off covered o.1⟩

/-- A unit-price Offer bidder is Marked and not Eligible. -/
theorem unit_offer_marked_not_eligible (o : Offer R v d)
    (unit : price v = v) : Marked v ∧ ¬Eligible v := by
  obtain ⟨one, -, not_changed⟩ := offer_price_cases o
  have hv : 0 < v := by omega
  constructor
  · by_contra not_marked
    have hprice : price v = K * stock v :=
      unchanged not_marked
    have hge : 2 ^ 49 * v ≤ K * stock v :=
      Nat.mul_le_mul two_pow_49_le_K (le_stock v)
    omega
  · intro eligible
    by_cases marked : Marked v
    · exact not_changed ⟨eligible, marked⟩
    · have hprice : price v = K * stock v :=
        unchanged marked
      have hge : 2 ^ 49 * v ≤ K * stock v :=
        Nat.mul_le_mul two_pow_49_le_K (le_stock v)
      omega

/-- Marked and not Eligible points have unit price. -/
theorem price_eq_of_marked_not_eligible (marked : Marked v)
    (not_eligible : ¬Eligible v) : price v = v := by
  have not_changed : ¬Changed Eligible v := fun q => not_eligible q.1
  rw [show price v = weight Eligible v from rfl,
    kept not_changed]
  exact unit marked

/-- For `v % 288 = 82`, the `2^49` price threshold holds iff `v` is not
a unit (`Marked ∧ ¬Eligible`) point. -/
theorem price_ge_iff (hv : v % 288 = 82) :
    2 ^ 49 * v ≤ price v ↔ ¬(Marked v ∧ ¬Eligible v) := by
  have hvpos : 0 < v := by omega
  constructor
  · intro hge unit_case
    rw [price_eq_of_marked_not_eligible unit_case.1 unit_case.2] at hge
    have : v < 2 ^ 49 * v := by
      calc v = 1 * v := (one_mul v).symm
        _ < 2 ^ 49 * v := Nat.mul_lt_mul_of_pos_right (by decide) hvpos
    omega
  · intro not_unit
    by_cases marked : Marked v
    · have eligible : Eligible v := by
        by_contra not_eligible
        exact not_unit ⟨marked, not_eligible⟩
      have hprice : price v = L * v :=
        raised ⟨eligible, marked⟩
      rw [hprice]
      exact Nat.mul_le_mul_right v two_pow_49_le_L
    · have hprice : price v = K * stock v :=
        unchanged marked
      rw [hprice]
      exact Nat.mul_le_mul two_pow_49_le_K (le_stock v)

/-- Offer form of the threshold: a unit Offer bidder is the only way the
`2^49` threshold fails for an Offer bidder. -/
theorem offer_price_ge_iff (o : Offer R v d) :
    2 ^ 49 * v ≤ price v ↔ ¬(Marked v ∧ ¬Eligible v) := by
  obtain ⟨one, -, -⟩ := offer_price_cases o
  exact price_ge_iff (by omega)

/-- No admissible cover can change a Marked, not-Eligible point:
any Affordable/Covered `X` containing it would make it Eligible
(`largest`). -/
theorem not_changed_of_marked_not_eligible {X : ℕ → Prop}
    (a : Affordable X) (c : Covered X)
    (marked : Marked v) (not_eligible : ¬Eligible v) :
    ¬Changed X v :=
  fun q => not_eligible (largest a c marked q.1)


/-- Exact threshold for the minimum, including ties. A unit-price
    buyer may equal p. A unit-price competing bidder must exceed p
    because its bid receives the one-unit discount. -/
theorem key_ge_iff {p : ℕ} (hp : 0 < p) (hd : d % 288 = 82)
    (buyer : p ≤ 2^49*d) (others : ∀ v, Offer R v d → p < 2^49*v) :
    M*p ≤ key R d ↔
      ((Marked d ∧ ¬Eligible d) → p ≤ d) ∧
      ∀ v, Offer R v d → (Marked v ∧ ¬Eligible v) → p < v := by
  classical
  have mp : 0 < M := by decide
  have kp : 0 < M*p := Nat.mul_pos mp hp
  have best {k : ℕ} (h : Bid R d k) : key R d ≤ k :=
    Nat.find_min' (exists_bid R d) h
  constructor
  · intro h
    constructor
    · rintro ⟨a,b⟩
      have e := h.trans (best (.inl rfl))
      rw [price_eq_of_marked_not_eligible a b] at e
      exact Nat.le_of_mul_le_mul_left e mp
    · rintro w o ⟨a,b⟩
      have e := h.trans (best (.inr ⟨w,o,rfl⟩))
      rw [price_eq_of_marked_not_eligible a b] at e
      have lt : M*p < M*w := by omega
      exact Nat.lt_of_mul_lt_mul_left lt
  · rintro ⟨first,second⟩
    have ch : Bid R d (key R d) := Nat.find_spec (exists_bid R d)
    rcases ch with e|⟨w,o,e⟩
    · rw [e]
      apply Nat.mul_le_mul_left
      by_cases h : Marked d ∧ ¬Eligible d
      · rw [price_eq_of_marked_not_eligible h.1 h.2]
        exact first h
      exact buyer.trans ((price_ge_iff hd).mpr h)
    · have less : p < price w := by
        by_cases h : Marked w ∧ ¬Eligible w
        · rw [price_eq_of_marked_not_eligible h.1 h.2]
          exact second w o h
        exact (others w o).trans_le ((offer_price_ge_iff o).mpr h)
      have bound := Nat.mul_lt_mul_of_pos_left less mp
      rw [e]
      omega
#print axioms offer_price_cases
#print axioms unit_offer_marked_not_eligible
#print axioms price_eq_of_marked_not_eligible
#print axioms price_ge_iff
#print axioms offer_price_ge_iff
#print axioms not_changed_of_marked_not_eligible

#print axioms key_ge_iff
end CollatzConjecture.PowerOfferPriceCases
