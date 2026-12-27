import Collatz.Community.Ledger.PhysicalBinaryRank
import Collatz.Community.Ledger.WidePaidMixedClocks
import Collatz.Community.Ledger.TriplingOneFamilyMixedLowerArmBase

/-!
# The named binary edge on the second sparse tower

Take B=10+288j and 77+2187j=2·4^q v. The original primary mass
243(2j)+17 is odd on this entire family. Its sibling runs for 2+2q
steps to 1+3^q v, which the original sparse wallet pays precisely from
q=48 on for this terminal. The earlier published 62-step lower receipt
then leaves exactly the binary comparison at u=B/2. On all sufficiently
large wide blocks the original mixed clocks buy that named edge, including
cofinally many members of the historical Residual4.
-/

namespace CollatzConjecture.WidePhysicalBinaryEdge

open Function
open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open PhysicalBinaryWindow (Edge)
open OneFamilyChainEndToEnd (V label_iterate)

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

abbrev parent (j : ℕ) := 10+288*j
abbrev index (j : ℕ) := 5+144*j
abbrev sibling (j : ℕ) := 17+486*j

private theorem mass {j q v : ℕ} (h : 77+2187*j=2*4^q*v) :
    243*parent j+34=64*(4^q*v) := by
  rw [Nat.mul_assoc] at h
  unfold parent
  omega

/-- Two ordinary odd steps expose a positive ladder. -/
theorem sibling_two {j q v : ℕ} (h : 77+2187*j=2*4^q*v) :
    shortcutStep^[2] (sibling j)=1+4^q*v := by
  have eqn : 77+2187*j=2*(4^q*v) := by simpa only [Nat.mul_assoc] using h
  have a : shortcutStep (sibling j)=26+729*j := by
    unfold sibling
    rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega
  change shortcutStep (shortcutStep (sibling j))=_
  rw [a,TowerJumpIsCollatz.ss_odd _ (by omega)]
  omega

/-- The number of positive-ladder pairs spent on the sibling is q. -/
theorem sibling_exit {j q v : ℕ} (h : 77+2187*j=2*4^q*v) :
    shortcutStep^[2*q+2] (sibling j)=1+3^q*v := by
  rw [iterate_add_apply,sibling_two h,TriplingOneFamilyMixedLowerArm.cycle_iterate]

private theorem scale_price (q : ℕ) (hq : 48≤q) :
    243*196609*3^q+(243*196609+34)≤64*4^q := by
  induction q, hq using Nat.le_induction with
  | base => decide +kernel
  | succ q _ ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    omega

/-- From pair 48 on the actual terminal fits the original wallet. -/
theorem sibling_paid {j q v : ℕ} (hq : 48≤q) (vp : 0<v) (h : 77+2187*j=2*4^q*v) :
    196609*(1+3^q*v)≤parent j := by
  have p := scale_price q hq
  have c := Nat.le_mul_of_pos_right (243*196609+34) vp
  have le : 243*(196609*(1+3^q*v))+34≤243*parent j+34 := by
    calc 243*(196609*(1+3^q*v))+34 = (243*196609*3^q)*v+(243*196609+34) := by ring
      _ ≤ (243*196609*3^q)*v+(243*196609+34)*v := Nat.add_le_add_left c _
      _ = (243*196609*3^q+(243*196609+34))*v := by ring
      _ ≤ (64*4^q)*v := Nat.mul_le_mul_right _ p
      _ = 243*parent j+34 := by rw [mass h]; ring
  omega

/-- At pair 47 the same terminal exceeds the wallet for every positive
cofactor, including a physically compatible odd cofactor. -/
theorem previous_price {j v : ℕ} (vp : 0<v) (h : 77+2187*j=2*4^47*v) :
    parent j<196609*(1+3^47*v) := by
  have short : 64*4^47<243*196609*3^47 := by decide +kernel
  have e := Nat.mul_lt_mul_of_pos_right short vp
  have m := mass h
  rw [←Nat.mul_assoc] at m
  omega

theorem physical_previous : 77+2187*62292101254356437353497404025=2*4^47*3439 ∧
    parent 62292101254356437353497404025 <
      196609*(1+3^47*3439) := by decide +kernel

private theorem lower_price {j q v : ℕ} (hq : 48≤q) (h : 77+2187*j=2*4^q*v) :
    196609*shortcutStep^[62] (parent j)≤parent j := by
  let m : ℕ := 2^62
  let c : ℕ := 3833582616141285418
  have dy : 4^q=2^(2*q) := by rw [show (4:ℕ)=2^2 by decide,pow_mul]
  have div : m ∣ 4^q := by rw [dy]; exact Nat.pow_dvd_pow 2 (by omega : 62≤2*q)
  have hz : 243*parent j+34 ≡ 0 [MOD m] := by
    rw [mass h]
    apply Nat.modEq_zero_iff_dvd.mpr
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left div v) 64
  have hc : 243*c+34 ≡ 0 [MOD m] := by decide +kernel
  have e := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : m.gcd 243=1)
    (Nat.ModEq.add_right_cancel' 34 (hz.trans hc.symm))
  have rem : parent j%m=c := Eq.trans e (by decide +kernel : c%m=c)
  have form : parent j=c+2^62*(parent j/m) :=
    (Nat.mod_add_div (parent j) m).symm.trans (by rw [rem])
  exact form.symm ▸ (DelayedTwentyOneVisitor.lower_sixty_two (parent j/m)).le

open private source_positive from Collatz.Community.Ledger.WidePaidMixedClocks

/-- The entire second tower has primary depth zero. At every original sparse
parent on it with q≥48, Q is equivalent to the one named binary edge and
to the adjacent ternary towers on the same cofactor. -/
theorem alternate_diagonal {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j q v : ℕ} (hq : 48≤q) (vp : 0<v) (h : 77+2187*j=2*4^q*v)
    (hit : S (parent j)) (below : TriplingAgreementBelowWith V P (parent j)) :
    (243*(2*j)+17)%2=1 ∧ index j%4=1 ∧ 2*index j=parent j ∧
      (P (4*index j-1) ↔ P 1) ∧ (Q P (parent j) ↔ Edge P (index j)) ∧
      (Q P (parent j) ↔ (P (9*index j-1) ↔ P (27*index j-1))) := by
  have lower := (label_iterate hp 62 (parent j)).trans
    (OneFamilyStepBridge.labels_of_sparse_below hp hit below
      (source_positive (by unfold parent; omega) 62) (lower_price hq h))
  have paid := OneFamilyStepBridge.labels_of_sparse_below hp hit below
    (show 0<1+3^q*v by omega) (sibling_paid hq vp h)
  have l := label_iterate hp (2*q+2) (sibling j)
  rw [sibling_exit h] at l
  have base : Q P (SparsePhysicalBinary.transverse (2*j)) := by
    change P (2+27*(2*j)) ↔ P (9*(2+27*(2*j))-1)
    have direct : shortcutStep^[4] (parent j)=2+27*(2*j) := by
      rw [show parent j=10+2^4*(18*j) by unfold parent; ring,shortcutIterate_add_pow,
        show shortcutStep^[4] 10=2 by decide,show shortcutSlope 4 10=3 by decide]
      ring
    have lo := label_iterate hp 4 (parent j)
    rw [direct] at lo
    rw [show 9*(2+27*(2*j))-1=sibling j by unfold sibling; omega]
    exact (lo.symm.trans lower).trans (l.trans paid).symm
  have inx : SparsePhysicalBinary.wallet (2*j)=index j := by unfold SparsePhysicalBinary.wallet index; omega
  have par : SparsePhysicalBinary.parent (2*j)=parent j := by unfold SparsePhysicalBinary.parent parent; omega
  have diag := (SparsePhysicalBinary.comparison_triangle hp (2*j)).mp base
  have loedge := (SparsePhysicalBinary.transverse_iff hp (2*j)).mp base
  rw [inx,par] at diag loedge
  have raw := SparsePhysicalBinary.edge_iff_tower (P:=P) hp (v:=index j) (by unfold index; omega)
  exact ⟨by omega,by unfold index;omega,by unfold index parent;omega,
    loedge.symm.trans lower,diag,diag.trans raw⟩

/-- Every member of every sufficiently large published wide block buys the
named common tower at u=B/2 under its original sparse Below. -/
theorem block_edge {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {m t : ℕ} (hm : 1000 ≤ m) (ht : t < WidePaidEnumeration.count m)
    (below : TriplingAgreementBelowWith V P
      (WidePaidProgression.parent m (WidePaidEnumeration.term m t))) :
    let B:=WidePaidProgression.parent m (WidePaidEnumeration.term m t)
    let u:=B/2
    S B ∧ u%4=1 ∧ Edge P u ∧ (P (9*u-1) ↔ P (27*u-1)) := by
  let w:=WidePaidEnumeration.term m t
  let j:=WidePaidProgression.index m w
  let q:=500*m-1
  obtain ⟨lo,_,phase⟩ := (WidePaidEnumeration.member_iff (by omega : 4 ≤ m)).mpr ⟨t,ht,rfl⟩
  change WidePaidProgression.firstBound m≤w at lo
  change WidePaidProgression.Phase m w at phase
  have wp : 0<w := (show 0<WidePaidProgression.firstBound m by unfold WidePaidProgression.firstBound; positivity).trans_le lo
  have address : 77+2187*j=2^(1000*m)*w := (WidePaidProgression.address (by omega) phase).1.symm
  have powers : 2^(1000*m)*w=2*4^q*(2*w) := by
    rw [show 1000*m=2*q+2 by dsimp [q]; omega,pow_add,pow_mul]
    norm_num
    ring
  have qual := WidePaidMixedClocks.tower_labels hp hm ht below
  change S (parent j) ∧ Q P (parent j) ∧ _ at qual
  have a := alternate_diagonal hp (show 48≤q by dsimp [q];omega) (show 0<2*w by omega)
    (address.trans powers) qual.1 below
  have eu : parent j/2=index j := by unfold parent index; omega
  change S (parent j) ∧ (parent j/2)%4=1 ∧ Edge P (parent j/2) ∧
    (P (9*(parent j/2)-1) ↔ P (27*(parent j/2)-1))
  rw [eu]
  exact ⟨qual.1,a.2.1,a.2.2.2.2.1.mp qual.2.1,a.2.2.2.2.2.mp qual.2.1⟩

open TriplingPhysicalBitHorizonWords (Route odds)

/-- Each paid ordinary route into the first binary-length window of the
named upper tower inherits the earlier mixed-clock lower bound. -/
theorem tower_route_cost {B u y N : ℕ} (pos : 0<u) (form : B=2*u)
    (cmp : WidePaidMixedClocks.Comparison B y N) {i z : ℕ} {W : List Bool}
    (clock : i≤B.log2) (zp : 0<z) (fee : 196609*z≤B)
    (route : Route W z (shortcutStep^[i] (27*u-1))) :
    N<odds W ∧ B.log2+1<125*odds W := by
  have step : shortcutStep (9*B-1)=27*u-1 := by
    rw [form,TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega
  apply cmp.odd_cost (i+1) (by omega) z W zp fee
  rwa [iterate_succ_apply,step]

open private index_of_population from Collatz.Community.Ledger.WidePaidMixedClocks

/-- Cofinal genuine Residual4 parents pay exactly the price-boundary edge
of the common tower test, with an arbitrarily high odd count on every
affordable route to its upper tower in the stated time window. -/
theorem cofinal_named (N bound : ℕ) :
    ∃ B>bound, ∃ u, 2*u=B ∧ u%4=1 ∧ S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
      B<196609*(8*u-1) ∧
      (∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P B → (P (9*u-1) ↔ P (27*u-1))) ∧
      (∀ i≤B.log2, ∀ (z : ℕ) (W : List Bool), 0<z → 196609*z≤B →
        Route W z (shortcutStep^[i] (27*u-1)) → N<odds W ∧ B.log2+1<125*odds W) := by
  classical
  obtain ⟨m₀,counts⟩ := WidePaidSeparation.full_clock_separation.2.2.1
  let m:=max (max 1000 N) (max m₀ bound)
  have left : max 1000 N ≤ m := le_max_left ..
  have right : max m₀ bound ≤ m := le_max_right ..
  have large := (le_max_left 1000 N).trans left
  have deep := (le_max_right 1000 N).trans left
  have mb := (le_max_right m₀ bound).trans right
  have count := (counts m ((le_max_left m₀ bound).trans right)).2.2
  have poppos : 0<(WidePaidInfinitude.paidMisses m).card := by omega
  obtain ⟨B,mem⟩ := Finset.card_pos.mp poppos
  have pop : B∈WidePaidInfinitude.population m := (Finset.mem_filter.mp mem).1
  have cert : WidePaidInfinitude.Qualifies B := (Finset.mem_filter.mp mem).2
  obtain ⟨t,ht,rfl⟩ := index_of_population pop
  let w:=WidePaidEnumeration.term m t
  let B:=WidePaidProgression.parent m w
  let u:=B/2
  have phys : B=10+288*WidePaidProgression.index m w := rfl
  have form : 2*u=B := by dsimp [u]; omega
  have up : 0<u := by omega
  have hm : bound<B := mb.trans_lt (WidePaidEnumeration.parent_gt_parameter (by omega) t)
  have cmp := (WidePaidMixedClocks.block_comparison large ht).weaken (n:=N) (by omega)
  refine ⟨B,hm,u,form,by dsimp [u];omega,cert.1,cert.2.2,by omega,?_,?_⟩
  · intro P hp below
    exact (block_edge hp large ht below).2.2.2
  · intro i hi z W zp fee route
    exact tower_route_cost up form.symm cmp hi zp fee route

#print axioms sibling_exit
#print axioms sibling_paid
#print axioms previous_price
#print axioms alternate_diagonal
#print axioms block_edge
#print axioms tower_route_cost
#print axioms cofinal_named

end CollatzConjecture.WidePhysicalBinaryEdge
