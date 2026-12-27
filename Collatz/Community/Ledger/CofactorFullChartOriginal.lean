import Collatz.Community.Ledger.CofactorFullChartRules
import Collatz.Community.Ledger.CofactorFullChartRegistry
import Collatz.Community.Ledger.CofactorOriginalShares
namespace CollatzConjecture.CofactorFullChart
open TriplingMersenneSupport TriplingOneFamilySparseRequests FullHorizonOccupancy

private theorem compatible_at {r : RequestRay} {z k : ℕ} (eq : parent r k=helper z) : compatible r=true := by
  let g := Nat.gcd r.parentStride 301989888
  have e1 : r.parentStride%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have e2 : 301989888%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have e := congrArg (fun x => x%g) eq
  change (r.parentBase+r.parentStride*k)%g=(4188538+301989888*z)%g at e
  simp only [Nat.add_mod,Nat.mul_mod,e1,e2,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at e
  exact beq_iff_eq.mpr e

theorem funded_of_live (occurs : ∀ e ∈ certificates, e.ray ∈ paperRequests)
    (z : ℕ) (hit : Hits paidCells z) (alive : Live (parentSource z)) : S (helper z) := by
  obtain ⟨e,he,typ,cellHit⟩ := (paid_iff z).1 hit
  have tag : e.kind=.merge := of_decide_eq_true typ
  have v := checked_entries he
  have legal : e.clock ≤ 22 ∧ Sync e e.clock := by simpa only [tag] using v.2.2.2
  exact buys (occurs e he) v.1 legal.2 z cellHit alive

theorem helper_possible (complete : ∀ r ∈ paperRequests, compatible r=true → ∃ e ∈ certificates, e.ray=r)
    (z : ℕ) (hs : S (helper z)) : Hits possibleCells z := by
  obtain ⟨r,hr,k,_,addr,_,surv⟩ := sparse_iff.mp hs
  obtain ⟨e,he,er⟩ := complete r hr (compatible_at addr)
  rw [← er] at addr surv
  have v := checked_entries he
  obtain ⟨t,zt,kt⟩ := coords_at e v.1 addr
  have possible : isPossible e=true := by
    by_contra h
    have tag : e.kind=.drop := by
      cases eq : e.kind <;> simp_all [isPossible]
    have drop : Drop e e.clock ∧ found e=false := by simpa only [tag] using v.2.2.2
    rw [kt,source_coord] at surv
    let y := sourceBase e+sourceStep e*t
    have yp : 0 < y := v.1.2.2.2.2.2.trans_le (Nat.le_add_right ..)
    have sz : y.size=y.log2+1 :=
      Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le yp.ne'))
    change drops y y.size y=false at surv
    rw [sz] at surv
    exact drop_lifts e v.1 e.clock drop.1 t ((live_iff_drops yp).2 surv)
  apply (possible_iff z).2
  refine ⟨e,he,possible,?_⟩
  change z%e.period=e.residue
  rw [zt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v.1.2.1]

private theorem hits_periodic (M : ℕ) (cs : List (ℕ × ℕ)) (ok : ∀ c ∈ cs, c.2 ∣ M) (z : ℕ) :
    Hits cs (z%M) ↔ Hits cs z := by
  constructor <;> rintro ⟨c,hc,h⟩ <;> refine ⟨c,hc,?_⟩
  · change (z%M)%c.2=c.1 at h
    rwa [Nat.mod_mod_of_dvd _ (ok c hc)] at h
  · change (z%M)%c.2=c.1
    rwa [Nat.mod_mod_of_dvd _ (ok c hc)]

theorem period (z : ℕ) : (Hits paidCells (z%4782969) ↔ Hits paidCells z) ∧
    (Hits possibleCells (z%4782969) ↔ Hits possibleCells z) := by
  have lower : paidCells.all (fun c => decide (c.2 ∣ 4782969))=true := by decide +kernel
  have upper : possibleCells.all (fun c => decide (c.2 ∣ 4782969))=true := by decide +kernel
  exact ⟨hits_periodic _ _ (fun c hc => of_decide_eq_true (List.all_eq_true.mp lower c hc)) z,
    hits_periodic _ _ (fun c hc => of_decide_eq_true (List.all_eq_true.mp upper c hc)) z⟩
theorem paid_implies_possible {z : ℕ} (hit : Hits paidCells z) : Hits possibleCells z := by
  obtain ⟨e,he,paid,cellHit⟩ := (paid_iff z).1 hit
  have tag : e.kind=.merge := of_decide_eq_true paid
  exact (possible_iff z).2 ⟨e,he,by simp [isPossible,tag],cellHit⟩

open Classical Finset in
theorem address_partition :
    ((addresses 4782969 possibleCells) \ (addresses 4782969 paidCells)).card=1173157 ∧
    ((range 4782969) \ (addresses 4782969 possibleCells)).card=3550725 := by
  have incl : addresses 4782969 paidCells ⊆ addresses 4782969 possibleCells := by
    intro n hn
    obtain ⟨h,hit⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨h,paid_implies_possible hit⟩
  have cap : addresses 4782969 possibleCells ⊆ range 4782969 := filter_subset .. 
  rw [card_sdiff_of_subset incl,card_sdiff_of_subset cap,paid_mass,possible_mass,card_range]
  decide
#print axioms address_partition
#print axioms funded_of_live
#print axioms helper_possible
#print axioms period
end CollatzConjecture.CofactorFullChart
namespace CollatzConjecture.CofactorFullChart
open TriplingMersenneSupport TriplingOneFamilySparseRequests FullHorizonOccupancy CofactorShareComparison
attribute [local irreducible] paperRequests

theorem declared_original (r : RequestRay) : r ∈ paperRequests ∧ compatible r=true ↔ r ∈ certificates.map Entry.ray := by
  constructor
  · rintro ⟨mem,ok⟩
    exact List.mem_map.mpr (original_rows.2 r mem ok)
  · intro h
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp h
    have sh := (checked_entries mem).1
    exact ⟨original_rows.1 e mem,compatible_at sh.2.2.2.1⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 32000000 in
theorem distinct_rays : (certificates.map Entry.ray).Nodup := by decide +kernel
#print axioms declared_original
#print axioms distinct_rays

/-- The literal chart source connects every paid address to the actual sparse rank. -/
theorem original_funds (z : ℕ) (hs : S (B z)) (paid : Hits paidCells z) :
    S (helper z) ∧ V (helper z) < V (B z) := by
  have alive := parent_live (fun _ hr => CofactorShareRegistry.registry hr) z hs
  have hc := funded_of_live original_rows.1 z paid alive
  refine ⟨hc,?_⟩
  unfold V
  rw [rank_at_sparse hc,rank_at_sparse hs]
  unfold helper B;omega

theorem outside_possible (z : ℕ) (absent : ¬ Hits possibleCells z) : ¬ S (helper z) :=
  fun hc => absent (helper_possible original_rows.2 z hc)

/-- Every original sparse parent outside the 172 remaining classes rejects this price. -/
theorem original_refuses (z : ℕ) (hs : S (B z)) (absent : ¬ Hits possibleCells z) :
    V (B z) < V (helper z) := by
  have hc := outside_possible z absent
  change ¬ sparse Nat.size paperRequests (helper z)=true at hc
  unfold V
  rw [rank_at_sparse hs,rank,if_neg hc]
  unfold B helper;omega

theorem original_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (J u z : ℕ)
    (large : 4 ≤ J) (hu : 0 < u) (power : 2^J*u-1=parentSource z)
    (phase : (3^(J-4)*u)%4=3) (hs : S (B z)) (paid : Hits paidCells z)
    (below : TriplingAgreementBelowWith V P (B z)) : P (B z) ↔ P (9*B z-1) :=
  TriplingProfile214UniformCofactor.at_original_price hp V J u z large hu power phase below
    (original_funds z hs paid).2
#print axioms original_funds
#print axioms outside_possible
#print axioms original_refuses
#print axioms original_step
end CollatzConjecture.CofactorFullChart
