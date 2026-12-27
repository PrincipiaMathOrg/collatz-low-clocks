import Collatz.Community.Ledger.Ray40IntervalGeometry
import Collatz.Community.Ledger.Ray40FeeOneContacts
import Collatz.Community.Ledger.Ray40FeeOneChain
import Collatz.Community.Ledger.Ray40FeeOneMargins
import Collatz.Community.Ledger.Ray40FeeOneRayCharts
import Collatz.Community.Ledger.Row314Ray40SmallOdd
import Collatz.Community.Ledger.RayFortyPredecessorWall
import Collatz.Community.Ledger.RayFortyTwoTerminal

namespace CollatzConjecture.Ray40FeeOneReceipts

open Function
open DirectFortyReceipts (buyer helper ix tOf)
open Ray40FeeOneChain (feeBase feeStride)
open Ray40FeeOneMargins (c)
open Row314Word (Runs clock)
open Row314Word.Letter (G)
open RayFortyPredecessorWall (Same same_iff)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open Row314CostedPointed (K)
open Row314CommonRank (parent)
open RayFortyTwoTerminal (old)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

def Contact (x y : ℕ) : Prop :=
  (Meets x y ∧ Meets (9*x-1) (9*y-1)) ∨
  (Meets x (9*y-1) ∧ Meets (9*x-1) y)

private theorem meet_trans {a b c : ℕ} (ab : Meets a b) (bc : Meets b c) : Meets a c := by
  apply (same_iff _ _).mp
  intro P inv
  exact ((same_iff _ _).mpr ab P inv).trans ((same_iff _ _).mpr bc P inv)

theorem normalized_arms {v k w : ℕ} (positive : 0<k) (addr : helper v=1+4^k*w)
    (odd : (3^k*w)%2=1) :
    let p := (3^k*w+1)/2
    shortcutStep^[1+(2*k+33)] (buyer (tOf v)) = p ∧
    shortcutStep^[1+(2*k+33)] (9*buyer (tOf v)-1) = 9*p-1 := by
  obtain ⟨lo, hi⟩ := DirectFortyReceipts.second v
  obtain ⟨left, right⟩ := Ray40IntervalGeometry.terminal_arms positive w
  obtain ⟨even, oddStep⟩ := Ray40FeeOneContacts.normalize (3^k*w) odd
  have rightAddress : 2+3^(k+1)*w = 3*(3^k*w+1)-1 := by
    rw [pow_succ', Nat.mul_assoc]
    omega
  dsimp only
  constructor
  · rw [Function.iterate_add_apply, Function.iterate_one, Function.iterate_add_apply, lo, addr, left]
    simpa only [Nat.add_comm 1 (3^k*w)] using even
  · rw [Function.iterate_add_apply, Function.iterate_one, Function.iterate_add_apply, hi, addr, right, rightAddress]
    exact oddStep

theorem terminal_contact {v k w n D E : ℕ} (positive : 0<k) (addr : helper v=1+4^k*w)
    (odd : (3^k*w)%2=1) (chart : Contact ((3^k*w+1)/2) D) (run : Runs (List.replicate n G) D E) :
    Contact (buyer (tOf v)) E := by
  have arms := normalized_arms positive addr odd
  obtain ⟨last, lastUp⟩ := Row314Word.arms run
  have lo : Meets (buyer (tOf v)) ((3^k*w+1)/2) := ⟨_,0,arms.1⟩
  have hi : Meets (9*buyer (tOf v)-1) (9*((3^k*w+1)/2)-1) := ⟨_,0,arms.2⟩
  have d : Meets D E := ⟨_,0,last⟩
  have dUp : Meets (9*D-1) (9*E-1) := ⟨_,0,lastUp⟩
  rcases chart with ⟨lo', hi'⟩ | ⟨lo', hi'⟩
  · exact .inl ⟨meet_trans lo (meet_trans lo' d), meet_trans hi (meet_trans hi' dUp)⟩
  · exact .inr ⟨meet_trans lo (meet_trans lo' dUp), meet_trans hi (meet_trans hi' d)⟩

theorem fee_one (z : ℕ) : old (feeBase+feeStride*z) ≤ K*(feeBase+feeStride*z) := by
  have stock : FifthBatchPhysical.stock (feeBase+feeStride*z) = feeBase+feeStride*z :=
    (DirectInteriorWalletPrice.prices 0 z).2
  exact (Row314BatchMixedPrice.ceiling Extra _).trans_eq (congrArg (K*·) stock)

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b d : ℕ}
    (contacts : Contact b d) (qd : Q P d) : Q P b := by
  rcases contacts with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact ((same_iff _ _).mpr lo P inv).trans (qd.trans ((same_iff _ _).mpr hi P inv).symm)
  · exact ((same_iff _ _).mpr lo P inv).trans (qd.symm.trans ((same_iff _ _).mpr hi P inv).symm)

theorem certificates {v z : ℕ} (contacts : Contact (buyer (tOf v)) (feeBase+feeStride*z))
    (budget : K*(feeBase+feeStride*z) < c v) :
    Row314PaidCrossed.PaidCrossed old (ix (tOf v)) ∧ Row314PrepaidRank.Certificate old (c v) := by
  let E := feeBase+feeStride*z
  let B := buyer (tOf v)
  have address : parent (ix (tOf v)) = B := by
    unfold B ix buyer tOf parent
    omega
  have dp : 0<E := by unfold E feeBase feeStride; omega
  have unit : E%9=1 := by unfold E feeBase feeStride; omega
  have fee : old E < c v := (fee_one z).trans_lt budget
  have cb : c v < B := by unfold c B buyer tOf; omega
  have buyerFee : old B=K*(2^30*B) := DirectFortyReceipts.buyer_price Extra _
  have above : B ≤ old B := by
    rw [buyerFee]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<(2:ℕ)^30)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have paidFee : old E < old (parent (ix (tOf v))) := by rw [address]; exact fee.trans (cb.trans_le above)
  constructor
  · rcases contacts with ⟨left, right⟩ | ⟨left, right⟩
    · apply Or.inl
      right; right; left
      exact ⟨E,dp,unit,paidFee,address.symm ▸ left,address.symm ▸ right⟩
    · exact Or.inr ⟨E,dp,unit,paidFee,address.symm ▸ left,address.symm ▸ right⟩
  · intro P inv below
    have q : Q P B := label inv contacts (below E dp unit fee)
    exact (Row314Ray40SmallOdd.comparison inv (tOf v)).mp q

structure ReturnChart where
  depth : ℕ
  residue : ℕ
  base : ℕ
  slope : ℕ
  small : residue < 2^depth
  deep : 0 < depth
  odd : residue%2=1
  slope_odd : Odd slope
  unit : base%9=1
  flat : slope%9=0
  contacts : ∀ u, Contact ((residue+2^depth*u+1)/2) (base+slope*u)
  size : ∀ u, base+slope*u ≤ 1+(residue+2^depth*u)

def chart11 : ReturnChart where
  depth := 7
  residue := 11
  base := 1
  slope := 9
  small := by decide
  deep := by decide
  odd := by decide
  slope_odd := ⟨4,rfl⟩
  unit := by decide
  flat := by decide
  contacts := by
    intro u
    obtain ⟨lo, hi, _, _⟩ := Ray40FeeOneContacts.chart11 u
    exact Or.inl ⟨⟨6,0,lo⟩,⟨6,0,hi⟩⟩
  size := by intro u; omega

def chart185 : ReturnChart where
  depth := 9
  residue := 185
  base := 10
  slope := 27
  small := by decide
  deep := by decide
  odd := by decide
  slope_odd := ⟨13,rfl⟩
  unit := by decide
  flat := by decide
  contacts := by
    intro u
    obtain ⟨lo, hi, _, _⟩ := Ray40FeeOneContacts.chart185 u
    exact Or.inl ⟨⟨8,0,lo⟩,⟨8,0,hi⟩⟩
  size := by intro u; omega

def chart369 : ReturnChart where
  depth := 10
  residue := 369
  base := 10
  slope := 27
  small := by decide
  deep := by decide
  odd := by decide
  slope_odd := ⟨13,rfl⟩
  unit := by decide
  flat := by decide
  contacts := by
    intro u
    obtain ⟨lo, hi, _, _⟩ := Ray40FeeOneContacts.chart369 u
    exact Or.inr ⟨⟨9,0,lo⟩,⟨9,0,hi⟩⟩
  size := by intro u; omega

def chart1857 : ReturnChart where
  depth := 12
  residue := 1857
  base := 37
  slope := 81
  small := by decide
  deep := by decide
  odd := by decide
  slope_odd := ⟨40,rfl⟩
  unit := by decide
  flat := by decide
  contacts := by
    intro u
    obtain ⟨lo, hi, _, _⟩ := Ray40FeeOneContacts.chart1857 u
    exact Or.inr ⟨⟨11,0,lo⟩,⟨11,0,hi⟩⟩
  size := by intro u; omega

def chart17 : ReturnChart where
  depth := 11
  residue := 17
  base := 1
  slope := 81
  small := by decide
  deep := by decide
  odd := by decide
  slope_odd := ⟨40,rfl⟩
  unit := by decide
  flat := by decide
  contacts := by
    intro u
    obtain ⟨lo, hi, _, _⟩ := Ray40FeeOneContacts.chart17 u
    exact Or.inr ⟨⟨10,0,lo⟩,⟨10,0,hi⟩⟩
  size := by intro u; omega

private theorem input_odd (C : ReturnChart) (u : ℕ) : (C.residue+2^C.depth*u)%2=1 := by
  have two : 2 ∣ (2:ℕ)^C.depth := dvd_pow_self _ (Nat.ne_of_gt C.deep)
  rw [Nat.add_mod, Nat.mul_mod, C.odd, Nat.mod_eq_zero_of_dvd two]
  simp

private theorem unit_output (C : ReturnChart) (u : ℕ) : (C.base+C.slope*u)%9=1 := by
  rw [Nat.add_mod,Nat.mul_mod,C.unit,C.flat]
  simp

private theorem gain (n : ℕ) : Row314Word.factor (List.replicate n G) = 7^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, Row314Word.factor, ih, pow_succ']; rfl

noncomputable def Outcome (v : ℕ) : Prop :=
  Row314PaidCrossed.PaidCrossed old (ix (tOf v)) ∧ Row314PrepaidRank.Certificate old (c v)

def PaidChart (C : ReturnChart) (k v : ℕ) : Prop :=
  ∃ w m, helper v=1+4^k*w ∧ w%2=1 ∧
    3^k*w=C.residue+2^C.depth*m ∧ Outcome v

private theorem odd_param {C : ReturnChart} {k w m : ℕ}
    (q : 3^k*w=C.residue+2^C.depth*m) : w%2=1 := by
  have three : Odd ((3:ℕ)^k) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
  have word : (3^k*w)%2=1 := by rw [q]; exact input_odd C m
  rw [Nat.mul_mod,Nat.odd_iff.mp three,one_mul,Nat.mod_mod] at word
  exact word

theorem cofinal_runs (C : ReturnChart) (k n : ℕ) (positive : 0<k) :
    ∃ v₀ vS, 0<vS ∧ ∀ j, ∃ w m z, let v := v₀+vS*j
      helper v=1+4^k*w ∧ 3^k*w=C.residue+2^C.depth*m ∧
        Runs (List.replicate n G) (C.base+C.slope*m) (feeBase+feeStride*z) := by
  obtain ⟨v₀,vS,w₀,wS,q₀,qS,vs,qs,chart⟩ :=
    Ray40FeeOneRayCharts.ray_chart k C.depth C.residue positive C.small
  let A := C.base+C.slope*q₀
  let S := C.slope*qS
  have sOdd : Odd S := C.slope_odd.mul qs
  have aUnit : A%9=1 := unit_output C q₀
  have sFlat : S%9=0 := by change (C.slope*qS)%9=0; rw [Nat.mul_mod,C.flat]; simp
  obtain ⟨r,_,pick⟩ := Ray40FeeOneChain.fee_progression n A S sOdd aUnit sFlat
  let m := 2^(6*n+46)
  refine ⟨v₀+vS*(r+m*feeBase),vS*m,Nat.mul_pos vs (Nat.two_pow_pos _),?_⟩
  intro j
  let u := r+m*(feeBase+j)
  have index : v₀+vS*(r+m*feeBase)+vS*m*j = v₀+vS*u := by dsimp only [u]; ring
  obtain ⟨z,run⟩ := pick j
  obtain ⟨address,phase⟩ := chart u
  refine ⟨w₀+wS*u,q₀+qS*u,z,?_,phase,?_⟩
  · rw [index]
    exact address
  · have align : C.base+C.slope*(q₀+qS*u) = A+S*u := by dsimp only [A,S]; ring
    rw [align]
    exact run

private theorem depth_pos {C : ReturnChart} {k w m : ℕ}
    (q : 3^k*w=C.residue+2^C.depth*m) : 0<w := by
  by_contra no
  have zero : w=0 := by omega
  have odd := input_odd C m
  rw [←q,zero,Nat.mul_zero] at odd
  exact (by decide : (0:ℕ)%2 ≠ 1) odd

private theorem full_bound {n D E : ℕ} (run : Runs (List.replicate n G) D E)
    (u : D%9=1) : 7^n*E≤D := by
  have dp : 0<D := by have h := Nat.mod_le D 9; rw [u] at h; exact h
  have bound := (Row314Word.bounds run dp u).2.2
  rwa [gain] at bound

private theorem finish {C : ReturnChart} {v k w m z n : ℕ}
    (positive : 0<k) (addr : helper v=1+4^k*w) (q : 3^k*w=C.residue+2^C.depth*m)
    (run : Runs (List.replicate n G) (C.base+C.slope*m) (feeBase+feeStride*z))
    (fee : K*(feeBase+feeStride*z)<c v) : Outcome v := by
  have odd : (3^k*w)%2=1 := by rw [q]; exact input_odd C m
  have choices : Contact ((3^k*w+1)/2) (C.base+C.slope*m) := by rw [q]; exact C.contacts m
  exact certificates (terminal_contact positive addr odd choices run) fee

/-- All five charts have a cofinal paid refinement at each exact even
    valuation, using 117 G returns from the selected unit endpoint. -/
theorem every_chart (C : ReturnChart) (k : ℕ) (positive : 0<k) :
    ∃ v₀ vS, 0<vS ∧ ∀ j, PaidChart C k (v₀+vS*j) := by
  obtain ⟨v₀,vS,vs,runs⟩ := cofinal_runs C k 117 positive
  refine ⟨v₀,vS,vs,?_⟩
  intro j
  obtain ⟨w,m,z,addr,q,run⟩ := runs j
  have wp := depth_pos q
  have small : C.base+C.slope*m ≤ (3^k+1)*w := by
    calc
      _ ≤ 1+(C.residue+2^C.depth*m) := C.size m
      _ = 1+3^k*w := congrArg (1+·) q.symm
      _ ≤ _ := by rw [Nat.add_mul,one_mul]; omega
  have fit := full_bound run (unit_output C m)
  have fee := Ray40FeeOneMargins.absolute (A:=3^k+1) (s:=1) (by decide) addr fit
    (by simpa only [one_mul] using small)
    (by simpa only [Nat.mul_one] using Ray40FeeOneMargins.coarse k positive)
  exact ⟨w,m,addr,odd_param q,q,finish positive addr q run fee⟩

private theorem sharp_start {k w m : ℕ} (wp : 0<w) (q : 3^k*w=11+128*m) :
    128*(1+9*m) ≤ (9*3^k+29)*w := by
  have eq : 128*(1+9*m)=9*(3^k*w)+29 := by rw [q]; omega
  rw [eq,Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ wp) _

/-- The first chart requires only 116 G returns from its unit endpoint. -/
theorem first_chart (k : ℕ) (positive : 0<k) :
    ∃ v₀ vS, 0<vS ∧ ∀ j, PaidChart chart11 k (v₀+vS*j) := by
  obtain ⟨v₀,vS,vs,runs⟩ := cofinal_runs chart11 k 116 positive
  refine ⟨v₀,vS,vs,?_⟩
  intro j
  obtain ⟨w,m,z,addr,q,run⟩ := runs j
  have fit := full_bound run (unit_output chart11 m)
  have fee := Ray40FeeOneMargins.absolute (s:=128) (by decide) addr fit
    (sharp_start (depth_pos (C:=chart11) q) q) (Ray40FeeOneMargins.sharp k positive)
  exact ⟨w,m,addr,odd_param (C:=chart11) q,q,finish (C:=chart11) positive addr q run fee⟩

/-- The specified direct terminal chart uses zero G returns for k ≥ 779. -/
theorem direct_chart {v k w z : ℕ} (start : 779≤k) (addr : helper v=1+4^k*w)
    (phase : 3^k*w=239581406950539+2^53*z) : Outcome v := by
  have positive : 0<k := (by decide : 0<779).trans_le start
  let m := 1871729741801+2^46*z
  have q : 3^k*w=chart11.residue+2^chart11.depth*m := by
    rw [phase]
    change 239581406950539+9007199254740992*z = 11+128*(1871729741801+70368744177664*z)
    omega
  have terminal : chart11.base+chart11.slope*m = feeBase+feeStride*z := by
    change 1+9*(1871729741801+70368744177664*z)=16845567676210+633318697598976*z
    omega
  have run : Runs (List.replicate 0 G) (chart11.base+chart11.slope*m) (feeBase+feeStride*z) :=
    by rw [terminal]; exact .nil _
  have fit := full_bound run (unit_output chart11 m)
  have fee := Ray40FeeOneMargins.absolute (s:=128) (by decide) addr fit
    (sharp_start (depth_pos (C:=chart11) q) q) (Ray40FeeOneMargins.direct k start)
  exact finish (C:=chart11) positive addr q run fee

theorem direct_cofinal (k : ℕ) (start : 779≤k) :
    ∃ v₀ vS, 0<vS ∧ ∀ u, ∃ w z,
      helper (v₀+vS*u)=1+4^k*w ∧ w%2=1 ∧
        3^k*w=239581406950539+2^53*z ∧ Outcome (v₀+vS*u) := by
  have positive : 0<k := (by decide : 0<779).trans_le start
  obtain ⟨v₀,vS,w₀,wS,q₀,qS,vs,_,h⟩ :=
    Ray40FeeOneRayCharts.ray_chart k 53 239581406950539 positive (by decide +kernel)
  refine ⟨v₀,vS,vs,?_⟩
  intro u
  obtain ⟨address,phase⟩ := h u
  have three : Odd ((3:ℕ)^k) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
  have wOdd : (w₀+wS*u)%2=1 := by
    have unit : (3^k*(w₀+wS*u))%2=1 := by rw [phase]; omega
    rwa [Nat.mul_mod,Nat.odd_iff.mp three,one_mul,Nat.mod_mod] at unit
  exact ⟨w₀+wS*u,q₀+qS*u,address,wOdd,phase,direct_chart start address phase⟩

end CollatzConjecture.Ray40FeeOneReceipts
