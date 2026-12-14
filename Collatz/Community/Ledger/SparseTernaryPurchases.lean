import Collatz.Community.Ledger.SparsePhysicalTernary
import Collatz.Community.Ledger.AdjacentTowerTernaryDonors
import Collatz.Community.Ledger.AdjacentTowerCycleDonors

/-!
# A ternary purchase at the exact original sparse half-parent

At every prescribed primary depth and every chosen ternary precision, the
two-arm donor progression contains arbitrarily large genuine sparse parents.
At depth 77 and above it pays the entire physical comparison from its
original Below. For each fixed pair of clocks all sufficiently large members
are already accepted by the historical full-horizon search.
-/

namespace CollatzConjecture.SparseTernaryPurchases

open Function
open SparsePhysicalBinary (wallet parent)
open AdjacentTowerTernaryDonors (Clocks On)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyChainEndToEnd (V)

theorem exact_callback {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {c : Clocks} {d k w : ℕ} (deep : 77≤d) (wp : 0<w) (row : 243*k+17=2^d*w)
    (live : S (parent k)) (hit : On c (wallet k))
    (below : TriplingAgreementBelowWith V P (parent k)) : Q P (parent k) := by
  apply (SparsePhysicalBinary.deep_iff_edge hp deep wp row live below).mpr
  exact AdjacentTowerTernaryDonors.edge_of_interval (B:=parent k) hp (by unfold wallet;omega) hit
    (by unfold parent wallet;omega)
    (fun z zp fee => OneFamilyStepBridge.labels_of_sparse_below hp live below zp fee.le)

/-- Both ancestors have the same fixed clocks for the whole ternary class.
Once the physical bit length absorbs the upper clock, the exact class is
already outside the historical residual. -/
theorem historical {c : Clocks} {d k w : ℕ} (deep : 77≤d) (wp : 0<w)
    (row : 243*k+17=2^d*w) (hit : On c (wallet k))
    (lower : 81≤(parent k).log2+1) (upper : c.e+c.L+2≤(parent k).log2+1) :
    ¬Residual4 (parent k) := by
  obtain ⟨_,y,_,yp,_,price,_,route⟩ := AdjacentTowerTernaryDonors.both_donors
    (by unfold wallet;omega : 0<wallet k) hit
  have first : shortcutStep (8*wallet k-1)=12*wallet k-1 := by
    have : 0<wallet k := by unfold wallet;omega
    rw [TowerJumpIsCollatz.ss_odd _ (by omega)];omega
  rw [first] at route
  intro r
  have late := (SparsePhysicalTernary.initial_upper_horizon deep wp row lower r yp
    (by unfold wallet at price;unfold parent;omega)).2 route
  omega

/-- A simultaneous all-depth construction. The bound is on the actual
integer parameter, so the original parents are cofinal as well. -/
theorem cofinal_exact (A d bound : ℕ) (large : 41≤A) (deep : 77≤d) :
    ∃ (c : Clocks) (k w e : ℕ), c.A=A ∧ bound<k ∧ Odd w ∧ 0<w ∧ 0<e ∧
      243*k+17=2^d*w ∧ 3^(d+2)*w+1=2^e ∧ S (parent k) ∧
      2*wallet k=parent k ∧ On c (wallet k) ∧ ¬Residual4 (parent k) ∧
      ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (parent k) → Q P (parent k) := by
  obtain ⟨c,ca⟩ := AdjacentTowerTernaryDonors.clocks_at large
  obtain ⟨b,_,profile,addr⟩ := AdjacentTowerTernaryDonors.residue_class c
  let H:=max 81 (c.e+c.L+2)
  obtain ⟨k,w,e,big,wp,odd,ep,row,mers,phase,live,physical⟩ :=
    SparsePhysicalTernary.genuine_half_class d c.L b (max bound (2^H)) profile
  have enough : 2^H≤parent k := by
    have := le_max_right bound (2^H)
    unfold parent;omega
  have bit := (Nat.le_log2 (show parent k≠0 by unfold parent;omega)).mpr enough
  have lo : 81≤H := le_max_left _ _
  have hi : c.e+c.L+2≤H := le_max_right _ _
  have hit := (addr _).mpr phase
  have kb := le_max_left bound (2^H)
  exact ⟨c,k,w,e,ca,by omega,odd,wp,ep,row,mers,live,physical,hit,
    historical deep wp row hit (by omega) (by omega),
    fun _ inv below => exact_callback inv deep wp row live hit below⟩

#print axioms exact_callback
#print axioms historical
#print axioms cofinal_exact

private theorem cycle_fee {B u y : ℕ} (phys : 2*u=B) (fee : 393218*(y+17)<u) :
    196609*y≤B := by omega

private theorem cycle_cap {B u : ℕ} (phys : 2*u=B) : u≤2*B := by omega

/-- On the explicit signed-cycle address every deep member, including the
smallest realizable one, already passes the historical search. Its final
upper witness forces the original bit horizon to be at least 2719. -/
theorem cycle_complete {d k w : ℕ} (deep : 77≤d) (wp : 0<w) (row : 243*k+17=2^d*w)
    (live : S (parent k)) (hit : AdjacentTowerCycleDonors.Address (wallet k)) :
    2719≤(parent k).log2+1 ∧ ¬Residual4 (parent k) ∧
    ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P (parent k) → Q P (parent k) := by
  have up : 0<wallet k := by unfold wallet;omega
  have physical : 2*wallet k=parent k := by unfold wallet parent;omega
  obtain ⟨t,addr⟩ := hit
  obtain ⟨_,yp,_,_,_,price,_,_⟩ := AdjacentTowerCycleDonors.receipt up addr
  obtain ⟨_,_,clock,path⟩ := AdjacentTowerCycleDonors.upper_shadow up addr
  rw [physical] at clock path
  refine ⟨clock,SparsePhysicalTernary.historic_accepts deep wp row
    ((by decide : 81≤2719).trans clock) yp (cycle_fee physical price) clock path,?_⟩
  intro P inv below
  apply (SparsePhysicalBinary.deep_iff_edge inv deep wp row live below).mpr
  exact AdjacentTowerCycleDonors.edge_of_interval (B:=parent k) inv up ⟨t,addr⟩ (cycle_cap physical)
    (fun z zp fee => OneFamilyStepBridge.labels_of_sparse_below inv live below zp fee.le)

theorem cofinal_cycle (d bound : ℕ) (deep : 77≤d) :
    ∃ k w e, bound<k ∧ Odd w ∧ 0<w ∧ 0<e ∧ 243*k+17=2^d*w ∧ 3^(d+2)*w+1=2^e ∧
      S (parent k) ∧ AdjacentTowerCycleDonors.Address (wallet k) ∧
      2719≤(parent k).log2+1 ∧ ¬Residual4 (parent k) ∧
      ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (parent k) → Q P (parent k) := by
  obtain ⟨k,w,e,big,wp,odd,ep,row,mers,phase,live,_⟩ :=
    SparsePhysicalTernary.genuine_half_class d 1728 AdjacentTowerCycleDonors.residue bound
      AdjacentTowerCycleDonors.residue_spec.2.1
  have hit := (AdjacentTowerCycleDonors.address_iff (wallet k)).mpr phase
  exact ⟨k,w,e,big,odd,wp,ep,row,mers,live,hit,cycle_complete deep wp row live hit⟩

#print axioms cycle_complete
#print axioms cofinal_cycle

end CollatzConjecture.SparseTernaryPurchases
