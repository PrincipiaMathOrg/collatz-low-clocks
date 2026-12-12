import Collatz.Community.Ledger.Ray40PricedSelectorFork
import Collatz.Community.Ledger.Row314Ray40SmallOdd

namespace CollatzConjecture.Ray40OddAbsoluteBudget
open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old A row_fee buyer_fee coefficient_pos)
open Row314CostedPointed (K)
open Row314CertifiedBudgetRank (Supports)
open Row314ExternalBudget (previous)
open ThreeHeightSixGateCertificates (Form endpoint value)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open Row314Ray40Expanded (caller)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_old from Collatz.Community.Ledger.ThreeLowPairRank
open private bottom_left from Collatz.Community.Ledger.TriplingNineStackedThree
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private labels_of_meet buyer_chart_eq a_le_mul from Collatz.Community.Ledger.Ray40PricedSelectorFork

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

abbrev c (v : ℕ) := value Row314Ray40SmallOdd.helper (1+8*v)

private theorem caller_equation (v : ℕ) : value caller (1+8*v)=buyer v := by
  simp only [value,caller,buyer]
  ring

theorem helper_equation (v : ℕ) : c v=31780771939+111577100832*v := by
  simp only [c,value,Row314Ray40SmallOdd.helper]
  ring

theorem scale_equation (v : ℕ) : 9*c v=32*terminal v-5 := by
  rw [helper_equation]
  unfold terminal
  omega

theorem size (v : ℕ) : 1515*c v<buyer v ∧ buyer v<1516*c v := by
  rw [helper_equation]
  unfold buyer
  omega

private theorem residues (v : ℕ) : 0<c v ∧ c v%9=1 ∧ c v%144=19 ∧ c v%4=3 := by
  rw [helper_equation]
  omega

private abbrev Mark := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
private noncomputable abbrev stock := ThreeRow314Price.weight scale fee
  (Row314TariffBottom.ceiling Row314FootRank.high)

private theorem roof : Row314TariffBottom.ceiling Row314FootRank.high * scale^4 = 2^1119 := by
  decide +kernel

private theorem stock_odd (v : ℕ) : stock (c v)=152*A*c v := by
  classical
  obtain ⟨_,unit,phase,_⟩ := residues v
  have off : ¬TriplingNineStackedThree.Bottom (c v) := by
    rintro (r|r|r) <;> omega
  have cheap : ¬ThreeCompanionSevenRank.Cheap7 (c v) := by
    rintro (⟨r,_⟩ | ⟨r,_,_,_⟩ | ⟨r,_,_,_⟩)
    · exact off (.inl r)
    · exact off (.inr (.inl r))
    · exact off (.inr (.inr r))
  have live : ¬ThreeRow224Price.Live (c v) := by
    rintro ⟨_,r|r⟩ <;> omega
  have tier : TriplingNineStackedThree.tier (c v)=0 := by
    unfold TriplingNineStackedThree.tier
    split_ifs <;> omega
  have charged : ¬TriplingNineStackedThree.Free (c v) := fun free =>
    off (bottom_left (c v) free unit tier)
  change ThreeRow224Price.W
      (ThreeRow314Price.coefficient scale fee (Row314TariffBottom.ceiling Row314FootRank.high))
      (Row314TariffBottom.ceiling Row314FootRank.high * scale^4) (c v) = _
  rw [ThreeRow224Price.W,ite_eq_right live,roof]
  change 2^1119*ThreeLowPairRank.W ThreeRow303Closed.budget (c v)=152*A*c v
  rw [ThreeLowPairRank.W,factor_old ThreeRow303Closed.budget (c v) (Or.inl cheap),off_price (c v) off,
    TriplingNineStackedThree.rank,ite_eq_right charged]
  have capValue : cap = 324518553658426726783156020576256 *
      221464253713733114084818657377881155357234379651943905422706614710235088513393768792064 := by
    decide +kernel
  rw [capValue]
  simp only [A,ThreeLowPairRank.step,ThreeLowPairRank.tariff,ThreeRow303Closed.budget,
    TriplingNineStackedThree.weight,pow_two]
  ac_rfl

theorem odd_fee (v : ℕ) : old (c v)=K*152*A*c v := by
  classical
  have off : ¬Mark (c v) := by
    intro hit
    have phase := (residues v).2.2.1
    have row := hit.1.1
    omega
  have priced : old (c v)=K*stock (c v) := Row314CostlyTerminalLift.at_retained off
  rw [priced,stock_odd]
  ac_rfl

private theorem old_buyer (v : ℕ) : old (buyer v)=K*(2^30*buyer v) := by
  rw [buyer_chart_eq,buyer_fee]

private theorem odd_floor (v : ℕ) : c v≤old (c v) := by
  rw [odd_fee]
  exact Nat.le_mul_of_pos_left _ (by decide +kernel)

private theorem buyer_floor (v : ℕ) : buyer v≤old (buyer v) := by
  rw [old_buyer]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0<(2:ℕ)^30)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem denied_old (v : ℕ) : old (buyer v)<old (c v) := by
  rw [old_buyer,odd_fee]
  have smaller := Nat.mul_lt_mul_of_pos_left (size v).2 (by decide : 0<(2:ℕ)^30)
  have cap_lt : (2:ℕ)^30 * 1516 < 152 * A := by decide +kernel
  have cp := (residues v).1
  calc
    K*(2^30*buyer v) < K*(2^30*(1516*c v)) := Nat.mul_lt_mul_of_pos_left smaller (Nat.succ_pos _)
    _ = K*((2^30*1516)*c v) := by ac_rfl
    _ < K*((152*A)*c v) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right cap_lt cp) (Nat.succ_pos _)
    _ = K*152*A*c v := by ac_rfl

private theorem support_bridge (v n : ℕ) : Supports old (buyer v) n ↔ Supports old (c v) n := by
  rw [←caller_equation v]
  exact Row314Ray40SmallOdd.support_iff old n (1+8*v)

private theorem transfer (v : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Q P (c v) → Q P (buyer v) := by
  rw [←caller_equation v]
  exact (Row314Ray40SmallOdd.comparison inv (1+8*v)).mpr

theorem prepaid_fixed {v : ℕ} (cert : Supports old (c v) (c v)) :
    previous (c v)=c v ∧ previous (c v)<previous (buyer v) ∧
    Row314PrepaidFrontier.NewPurchase (buyer v) := by
  have eq : previous (c v)=c v := Row314PrepaidRank.at_prepaid (odd_floor v) cert
  have lt : previous (c v)<previous (buyer v) := by
    rw [eq]
    have smaller := (size v).1
    have cp := (residues v).1
    exact (show c v<buyer v by omega).trans_le (Row314PrepaidRank.physical (buyer_floor v))
  exact ⟨eq,lt,⟨c v,(residues v).1,(residues v).2.1,(denied_old v).not_gt,lt,
    fun _ inv => transfer v inv⟩⟩

private theorem support_at_previous {v : ℕ} (paid : Supports old (buyer v) (old (buyer v))) :
    Supports old (buyer v) (previous (buyer v)) := by
  classical
  by_cases cert : Row314PrepaidRank.Certificate old (buyer v)
  · have eq : previous (buyer v)=buyer v := Row314PrepaidRank.at_prepaid (buyer_floor v) cert
    rw [eq]
    exact cert
  · have eq : previous (buyer v)=old (buyer v) := by
      change Row314PrepaidRank.weight old (buyer v)=_
      simp only [Row314PrepaidRank.weight,cert,and_false,ite_false]
    rw [eq]
    exact paid

theorem external_fixed {v : ℕ} (paid : Supports old (buyer v) (old (buyer v)))
    (absent : ¬Supports old (c v) (c v)) :
    previous (c v)=old (c v) ∧ ¬previous (c v)<previous (buyer v) ∧
    Row314ExternalBudget.rank (c v)<Row314ExternalBudget.rank (buyer v) ∧
    Row314ExternalBudget.Purchased (buyer v) := by
  have eq : previous (c v)=old (c v) := by
    classical
    change Row314PrepaidRank.weight old (c v)=_
    change ¬Row314PrepaidRank.Certificate old (c v) at absent
    simp only [Row314PrepaidRank.weight,absent,and_false,ite_false]
  have dear : ¬previous (c v)<previous (buyer v) := by
    rw [eq]
    exact ((Row314PrepaidRank.le_old old (buyer v)).trans_lt (denied_old v)).not_gt
  have extC : Row314ExternalBudget.External (c v) := by
    unfold Row314ExternalBudget.External
    have := (residues v).2.2.2
    omega
  have extB : ¬Row314ExternalBudget.External (buyer v) := by
    unfold Row314ExternalBudget.External buyer
    omega
  have supply : Supports previous (c v) (previous (buyer v)) :=
    Row314OriginalWallet.supports_iff.mpr ((support_bridge v _).mp (support_at_previous paid))
  have edge : Row314ExternalBudget.rank (c v)<Row314ExternalBudget.rank (buyer v) :=
    (Row314CertifiedBudgetRank.purchase_iff extB extC dear).mpr supply
  exact ⟨eq,dear,edge,⟨c v,(residues v).1,(residues v).2.1,extC,dear,edge,
    fun _ inv => transfer v inv⟩⟩

private theorem bound5106 : 9*K*152*A*(3^5106+1) ≤ 32*4^5106 := by decide +kernel
private theorem bound5130 : 9*K*A*196609*(3^5130+1) ≤ 32*4^5130 := by decide +kernel
private theorem bound3485 : 9*K*2^1119*(3^3485+1) ≤ 32*4^3485 := by decide +kernel

theorem cutoffs :
    9*K*152*A*(3^5106+1) ≤ 32*4^5106 ∧
    32*4^5105 < 9*K*152*A*(3^5105+1) ∧
    9*K*A*196609*(3^5130+1) ≤ 32*4^5130 ∧
    32*4^5129 < 9*K*A*196609*(3^5129+1) :=
  ⟨bound5106,by decide +kernel,bound5130,by decide +kernel⟩

private theorem wallet_chart {k v w : ℕ} (addr : terminal v=1+4^k*w) :
    9*c v=27+32*(4^k*w) := by
  rw [scale_equation,addr]
  omega

private theorem unit_a {k w : ℕ} (hk : 2≤k) : (1+3^k*w)%9=1 := by
  have ninth : 9∣3^k := by
    simpa only [show (3:ℕ)^2=9 by decide] using Nat.pow_dvd_pow 3 hk
  obtain ⟨n,eq⟩ := ninth
  rw [eq,Nat.mul_assoc]
  omega

private theorem support_one_of_fee {B k v w e m : ℕ} (hk : 0<k)
    (addr : terminal v=1+4^k*w) (ha : 1+3^k*w=2^e*m) (hm : 0 < m)
    (selector : (3^e*m)%4=1) (unit : (1+3^k*w)%9=1)
    (cost : old (1+3^k*w)<B) : Supports old (buyer v) B := by
  intro P inv below
  obtain ⟨lo,hi⟩ := Ray40IntervalGeometry.deep_endpoints hk addr
  let a := 1+3^k*w
  have hb : 2+3^(k+1)*w=3*a-1 := by
    have sum : 2+3^(k+1)*w+1=3*a := by dsimp only [a]; rw [pow_succ']; ring
    omega
  have lhs : P (buyer v) ↔ P a := labels_of_meet inv (j:=0) lo
  have rhs : P (9*buyer v-1) ↔ P (3*a-1) := labels_of_meet inv (j:=0) (hi.trans hb)
  have fork : P (3*a-1) ↔ P (9*a-1) :=
    labels_of_meet inv (Ray40PricedSelectorFork.fork_mod_one ha hm selector)
  exact lhs.trans ((below a (by dsimp only [a]; positivity) unit cost).trans (fork.symm.trans rhs.symm))

private theorem support_three_of_room {B k v w e m : ℕ} (hk : 0<k) (wp : 0<w)
    (addr : terminal v=1+4^k*w) (ha : 1+3^k*w=2^e*m) (hm : 0 < m)
    (selector : (3^e*m)%4=3) (room : K*A*(196609*(1+3^k*w))≤B) :
    Supports old (buyer v) B := by
  intro P inv below
  obtain ⟨lo,hi⟩ := Ray40IntervalGeometry.deep_endpoints hk addr
  let q := 3^k*w
  let a := 1+q
  have hq : 0<q := by dsimp only [q]; positivity
  have hb : 2+3^(k+1)*w=3*a-1 := by
    have sum : 2+3^(k+1)*w+1=3*a := by dsimp only [a,q]; rw [pow_succ']; ring
    omega
  have labels := EvenCoverCert.invariant_below_of_low0 inv a (fun j address =>
    below _ (by omega) (by omega) (by
      rw [row_fee]
      exact (Nat.mul_lt_mul_of_pos_left address coefficient_pos).trans_le room))
  have ha1 : P a ↔ P 1 := labels a (by dsimp only [a]; positivity) le_rfl
  have hq1 : P q ↔ P 1 := labels q hq (by dsimp only [a]; omega)
  have lhs : P (buyer v) ↔ P a := labels_of_meet inv (j:=0) lo
  have rhs : P (9*buyer v-1) ↔ P (3*a-1) := labels_of_meet inv (j:=0) (hi.trans hb)
  have fork : P (3*a-1) ↔ P q := by
    have heq : a-1=q := by dsimp only [a]; omega
    exact labels_of_meet inv (heq ▸ Ray40PricedSelectorFork.fork_mod_three ha hm selector)
  exact lhs.trans (ha1.trans (hq1.symm.trans (fork.symm.trans rhs.symm)))

private theorem fee_fits {D n k v w : ℕ} (wp : 0<w)
    (addr : terminal v=1+4^k*w) (metric : n≤D*(1+3^k*w))
    (bound : 9*D*(3^k+1)≤32*4^k) : n<c v := by
  have product := calc
    9*n ≤ 9*(D*(1+3^k*w)) := Nat.mul_le_mul_left _ metric
    _ ≤ 9*(D*((3^k+1)*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (a_le_mul wp))
    _ = (9*D*(3^k+1))*w := by ac_rfl
    _ ≤ (32*4^k)*w := Nat.mul_le_mul_right w bound
    _ = 32*(4^k*w) := by ac_rfl
  have exactWallet := wallet_chart addr
  omega

theorem certificate_one {k v w e m : ℕ} (hk : 5106≤k) (wp : 0<w)
    (addr : terminal v=1+4^k*w) (ha : 1+3^k*w=2^e*m) (hm : 0 < m)
    (selector : (3^e*m)%4=1) : Supports old (c v) (c v) := by
  have cap : 9*(K*152*A)*(3^5106+1) ≤ 32*4^5106 := by
    simpa only [Nat.mul_assoc] using bound5106
  have cost := fee_fits wp addr (Ray40PricedSelectorFork.old_le (1+3^k*w))
    (Ray40PricedSelectorFork.monotone_pow_bound cap hk)
  exact (support_bridge v _).mp (support_one_of_fee (by omega) addr ha hm selector (unit_a (by omega)) cost)

theorem certificate_three {k v w e m : ℕ} (hk : 5130≤k) (wp : 0<w)
    (addr : terminal v=1+4^k*w) (ha : 1+3^k*w=2^e*m) (hm : 0 < m)
    (selector : (3^e*m)%4=3) : Supports old (c v) (c v) := by
  have cap : 9*(K*A*196609)*(3^5130+1) ≤ 32*4^5130 := by
    simpa only [Nat.mul_assoc] using bound5130
  have size : K*A*(196609*(1+3^k*w)) ≤ (K*A*196609)*(1+3^k*w) :=
    le_of_eq (by ac_rfl)
  have room := (fee_fits wp addr size (Ray40PricedSelectorFork.monotone_pow_bound cap hk)).le
  exact (support_bridge v _).mp (support_three_of_room (by omega) wp addr ha hm selector room)

private theorem open_row224 {n : ℕ} (phase : n%576=244) : ThreeRow224Price.Live n := by
  have row : n%288=244 := by omega
  have address : n=244+288*(n/288) := by omega
  have even : (n/288)%2=0 := by omega
  refine ⟨Or.inl ⟨n/288,address,?_⟩,Or.inl row⟩
  rintro ⟨r,h⟩
  change 56+72*(n/288)=256*r at h
  omega

private theorem open_fee {n : ℕ} (phase : n%576=244) : old n≤K*2^1119*n := by
  classical
  have off : ¬Mark n := fun hit => by have row := hit.1.1; omega
  have stockLe : stock n≤2^1119*n := by
    change ThreeRow224Price.W
      (ThreeRow314Price.coefficient scale fee (Row314TariffBottom.ceiling Row314FootRank.high))
      (Row314TariffBottom.ceiling Row314FootRank.high * scale^4) n≤2^1119*n
    rw [ThreeRow224Price.at_live (open_row224 phase)]
    change (if n%288=82 then fee n else Row314TariffBottom.ceiling Row314FootRank.high *
      scale^Row224FourHeights.grade n)*n≤2^1119*n
    have not314 : n%288≠82 := by omega
    rw [if_neg not314,←roof]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Row224FourHeights.grade_le n)))
  have eq : old n = K*stock n := Row314CostlyTerminalLift.at_retained off
  rw [eq]
  exact (Nat.mul_le_mul_left _ stockLe).trans_eq (by ac_rfl)

private theorem phase243_data {q : ℕ} (phase : q%576=243) :
    let a := 1+q
    a%576=244 ∧ 0<a/4 ∧ a=4*(a/4) ∧ (9*(a/4))%4=1 := by
  dsimp only
  omega

theorem exact_one_certificate {v w : ℕ} (wp : 0<w) (addr : terminal v=1+4^4240*w)
    (phase : (3^4240*w)%576=243) : Supports old (c v) (c v) := by
  let a := 1+3^4240*w
  obtain ⟨a_phase,m_pos,eq,select⟩ := phase243_data phase
  have bound : 9*(K*2^1119)*(3^3485+1) ≤ 32*4^3485 := by
    simpa only [Nat.mul_assoc] using bound3485
  have fee : old a<c v := fee_fits wp addr (open_fee a_phase)
    (Ray40PricedSelectorFork.monotone_pow_bound bound (by decide : 3485≤4240))
  exact (support_bridge v _).mp (support_one_of_fee (e:=2) (by decide) addr eq m_pos select (unit_a (by decide)) fee)

theorem seven_tails (u : ℕ) : shortcutStep^[7] (50+128*u)=11+27*u ∧
    shortcutStep^[7] (149+384*u)=11+27*u := by
  have left := endpoint_value (⟨50,128⟩ : Form) 7 u (by decide)
  have right := endpoint_value (⟨149,384⟩ : Form) 7 u (by decide)
  rw [show endpoint ⟨50,128⟩ 7 = ⟨11,27⟩ by decide +kernel] at left
  rw [show endpoint ⟨149,384⟩ 7 = ⟨11,27⟩ by decide +kernel] at right
  exact ⟨left,right⟩

theorem exact_three_merges {v w : ℕ} (addr : terminal v=1+4^4240*w)
    (phase : (3^4240*w)%128=49) : OriginalPaidRayResidual.Merged (buyer v) := by
  let q := 3^4240*w
  let u := q/128
  have eq : q=49+128*u := by
    exact (Nat.mod_add_div q 128).symm.trans (congrArg (fun r => r+128*u) phase)
  obtain ⟨lo,hi⟩ := Ray40IntervalGeometry.deep_endpoints (by decide : 0<4240) addr
  have bform : 2+3^(4240+1)*w=149+384*u := by
    calc
      _ = 2+3*q := by rw [pow_succ',Nat.mul_assoc]
      _ = 2+3*(49+128*u) := congrArg (fun n : ℕ => 2+3*n) eq
      _ = _ := by ring
  have aform : 1+3^4240*w=50+128*u := by
    calc
      _ = 1+(49+128*u) := congrArg (fun n : ℕ => 1+n) eq
      _ = _ := by ring
  refine ⟨7+(33+2*4240),?_⟩
  rw [iterate_add_apply shortcutStep 7 (33+2*4240) (buyer v),
    iterate_add_apply shortcutStep 7 (33+2*4240) (9*buyer v-1),
    lo,hi,aform,bform,(seven_tails u).1,(seven_tails u).2]

theorem exact_three_certificate {v w : ℕ} (addr : terminal v=1+4^4240*w)
    (phase : (3^4240*w)%128=49) : Supports old (c v) (c v) := by
  obtain ⟨t,meet⟩ := exact_three_merges addr phase
  exact (support_bridge v _).mp (fun _ inv _ => labels_of_meet inv meet)

private theorem cofinal_chart (p4 p3 N m w0 modulus residue : ℕ)
    (p4p : 0<p4)
    (mp : 0 < m) (wp : 0<w0) (odd : w0%2=1) (even : m%2=0)
    (large : 8938342108≤1+p4*w0)
    (fits : (1+p4*w0-8938342108)%31381059609=0)
    (base : (p3*w0)%modulus=residue)
    (flat : (p3*(m*31381059609))%modulus=0) :
    ∃ v w : ℕ, N≤v ∧ 0<w ∧ terminal v=1+p4*w ∧ w%2=1 ∧
      (p3*w)%modulus=residue := by
  let v0 := (1+p4*w0-8938342108)/31381059609
  let v := v0+(p4*m)*N
  let w := w0+(m*31381059609)*N
  have base_eq : 8938342108+31381059609*v0=1+p4*w0 := by
    have d := Nat.mod_add_div (1+p4*w0-8938342108) 31381059609
    rw [fits,zero_add] at d
    change 31381059609*v0=1+p4*w0-8938342108 at d
    omega
  have growing : N≤(p4*m)*N := Nat.le_mul_of_pos_left _ (Nat.mul_pos p4p mp)
  refine ⟨v,w,by dsimp only [v]; omega,by dsimp only [w]; omega,?_,?_,?_⟩
  · change 8938342108+31381059609*(v0+(p4*m)*N)=1+p4*(w0+(m*31381059609)*N)
    calc
      _ = (8938342108+31381059609*v0)+p4*((m*31381059609)*N) := by ring
      _ = _ := by rw [base_eq]; ring
  · change (w0+(m*31381059609)*N)%2=1
    rw [Nat.mul_assoc,Nat.add_mod,Nat.mul_mod,even,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,odd]
  · change (p3*(w0+(m*31381059609)*N))%modulus=residue
    obtain ⟨a,div⟩ := Nat.dvd_of_mod_eq_zero flat
    rw [Nat.mul_add,←Nat.mul_assoc,div,Nat.mul_assoc,Nat.add_mul_mod_self_left,base]

theorem cofinal_one (N : ℕ) : ∃ v w : ℕ, N≤v ∧ 0<w ∧ terminal v=1+4^4240*w ∧
    w%2=1 ∧ (3^4240*w)%576=243 ∧ Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨v,w,large,wp,addr,odd,phase⟩ := cofinal_chart (4^4240) (3^4240) N 64 1858409899443 576 243
    (by positivity) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨v,w,large,wp,addr,odd,phase,(prepaid_fixed (exact_one_certificate wp addr phase)).2.2⟩

theorem cofinal_three (N : ℕ) : ∃ v w : ℕ, N≤v ∧ 0<w ∧ terminal v=1+4^4240*w ∧
    w%2=1 ∧ (3^4240*w)%128=49 ∧ OriginalPaidRayResidual.Merged (buyer v) ∧
      Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨v,w,large,wp,addr,odd,phase⟩ := cofinal_chart (4^4240) (3^4240) N 128 1293550826481 128 49
    (by positivity) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨v,w,large,wp,addr,odd,phase,exact_three_merges addr phase,
    (prepaid_fixed (exact_three_certificate addr phase)).2.2⟩

#print axioms odd_fee
#print axioms size
#print axioms denied_old
#print axioms prepaid_fixed
#print axioms external_fixed
#print axioms cutoffs
#print axioms certificate_one
#print axioms certificate_three
#print axioms exact_one_certificate
#print axioms seven_tails
#print axioms exact_three_merges
#print axioms exact_three_certificate
#print axioms cofinal_one
#print axioms cofinal_three
end CollatzConjecture.Ray40OddAbsoluteBudget
