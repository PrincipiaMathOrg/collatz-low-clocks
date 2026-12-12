import Collatz.Community.Ledger.RegistryHistogramFold
import Collatz.Community.Ledger.RegistryRowPrice
import Collatz.Community.Ledger.RegistryChunkData
import Collatz.Community.Ledger.RegistryParentCover
import Collatz.Community.Ledger.RegistrySpliceFamilies
import Collatz.Community.Ledger.RegistryFiniteBandComparison

/-! Original physical rows use the checked histogram at its exact
multiplicities. Rejected signatures have no surviving parameter. -/
namespace CollatzConjecture.RegistryPhysicalTotals
open RegistrySignatureAPI RegistryHistogramFold RegistryWeightTable RegistryRowPrice
open RegistryParentCover RegistryTransferNumerics RegistryEndpointCounts
open RegistryRowZeroWordCount TriplingMersenneSupport TriplingOneFamilySparseRequests
open FullHorizonOccupancy

attribute [local irreducible] paperRequests

abbrev Histogram := (paperRequests.tail.filterMap tag).Perm expanded
abbrev Geometry := ∀ r ∈ paperRequests.tail, valid r=true
abbrev Approved := ∀ e ∈ entries, checkPrice e.a e.b e.o (tailLength e.b) e.micro=true

def finiteWords (a b o L : ℕ) : ℕ :=
  if L ≤ b then 1 else count (weakGate (sourceStart a o)) (L-b) (fun _ => true)

private theorem geometry {r : RequestRay} (yes : valid r=true) :
    0<r.sourceStride ∧ 615 ≤ r.sourceBase ∧ dyadic r ≤ r.sourceBase.log2+1 ∧
    2^(bandLog r) ≤ r.parentStride ∧ bandLog r ≤ 48 ∧ dyadic r<64 ∧
    2^(dyadic r)*r.parentBase ≤ 2^(bandLog r)*r.sourceBase ∧
    2^(dyadic r)*r.parentStride ≤ 2^(bandLog r)*r.sourceStride :=
  of_decide_eq_true yes

theorem charge_large {L : ℕ} (big : 48 ≤ L) (hist : Histogram) (geo : Geometry)
    (costs : Approved) {r : RequestRay} (row : r ∈ paperRequests.tail) :
    1000000*(params r L).card ≤ charge (fun e => e.micro*(rowZeroBand L).card) r := by
  obtain ⟨pos,base,clock,stride,cap,lim,hbase,hstep⟩ := geometry (geo r row)
  obtain ⟨u,fac,coprime⟩ := odd_factor r.sourceStride pos
  change r.sourceStride=2^(dyadic r)*u at fac
  have unit : Nat.Coprime u 2 := (Nat.coprime_two_left.mpr coprime).symm
  cases yes : accepts r with
  | false =>
    rw [reject_row fac clock base yes]
    simp
  | true =>
    obtain ⟨e,mem,p,ha,hb,ho⟩ := picked hist row lim yes (by omega)
    have approved : checkPrice (dyadic r) (bandLog r) (oddCount r) (tailLength (bandLog r)) e.micro=true := by
      rw [ha,hb,ho];exact costs e mem
    have bmin : 8 ≤ bandLog r := by rw [hb];exact (depths mem).1
    let R := tailLength (bandLog r)
    let q := L-bandLog r-R
    have Rbound : R ≤ 48-bandLog r := Nat.min_le_right .. 
    have shape : bandLog r+(q+R)=L := by dsimp only [q];omega
    have estimate := physical_large (q:=q) fac unit stride base hbase hstep bmin approved
    rw [shape] at estimate
    have natbound : 1000000*(params r L).card ≤ e.micro*(rowZeroBand L).card := by
      have rat : (1000000:ℚ)*(params r L).card ≤ (e.micro:ℚ)*(rowZeroBand L).card := by linarith
      exact_mod_cast rat
    simpa only [charge,tag,yes,if_true,Option.map_some,Option.getD_some,p] using natbound

private theorem add_cost {A z n : ℕ} (cover : A ≤ z+n)
    (cost : 1000000*n ≤ z*130247233) : 1000000*A ≤ 131247233*z := by omega

private theorem scale_price (xs : List Entry) (z : ℕ) :
    (xs.map fun e => e.mult*(e.micro*z)).sum=z*(xs.map fun e => e.mult*e.micro).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
    ring

theorem large_bound {L : ℕ} (big : 48 ≤ L) (hist : Histogram) (geo : Geometry)
    (costs : Approved) :
    1000000*(actual L).card ≤ 131247233*(rowZeroBand L).card := by
  let z:=(rowZeroBand L).card
  apply add_cost (actual_count L)
  calc
    1000000*(paperRequests.tail.map fun r => (params r L).card).sum =
        (paperRequests.tail.map fun r => 1000000*(params r L).card).sum :=
      (scale_sum paperRequests.tail (fun r => (params r L).card) 1000000).symm
    _ ≤ (paperRequests.tail.map (charge (fun e => e.micro*z))).sum :=
      sum_le paperRequests.tail _ _ (fun _ row => charge_large big hist geo costs row)
    _ = (entries.map (fun e => e.mult*(e.micro*z))).sum := total hist _
    _ = z*(entries.map (fun e => e.mult*e.micro)).sum := scale_price entries z
    _ = z*130247233 := congrArg (fun m => z*m) price_sum

theorem charge_finite (L : ℕ) (hist : Histogram) (geo : Geometry)
    {r : RequestRay} (row : r ∈ paperRequests.tail) :
    (params r L).card ≤ charge (fun e => finiteWords e.a e.b e.o L) r := by
  obtain ⟨pos,base,clock,stride,cap,lim,hbase,hstep⟩ := geometry (geo r row)
  obtain ⟨u,fac,coprime⟩ := odd_factor r.sourceStride pos
  change r.sourceStride=2^(dyadic r)*u at fac
  have unit : Nat.Coprime u 2 := (Nat.coprime_two_left.mpr coprime).symm
  cases yes : accepts r with
  | false =>
    rw [reject_row fac clock base yes]
    simp
  | true =>
    obtain ⟨e,mem,p,ha,hb,ho⟩ := picked hist row lim yes (by omega)
    simp only [charge,tag,yes,if_true,Option.map_some,Option.getD_some,p,←ha,←hb,←ho,finiteWords]
    split
    · rename_i less
      exact physical_small ((Nat.pow_le_pow_right (by decide : 0<2) less).trans stride)
    · rename_i more
      have count := physical_middle (q:=L-bandLog r) fac unit stride base hbase hstep (sourceStart_ge_one yes)
      rwa [show bandLog r+(L-bandLog r)=L by omega] at count

private theorem split_rows {rows rs : List RequestRay} (split : rows=first::rs) (f : RequestRay → ℕ) :
    (rows.map f).sum=f first+(rs.map f).sum := by rw [split,List.map_cons,List.sum_cons]

theorem finite_bound {L : ℕ} (lo : 7<L) (hist : Histogram) (geo : Geometry) :
    (actual L).card ≤ finiteWords 6 7 5 L + (entries.map fun e => e.mult*finiteWords e.a e.b e.o L).sum := by
  have firstest : (params first L).card ≤ finiteWords 6 7 5 L := by
    have lim := first_finite (L-7)
    rw [show 7+(L-7)=L by omega] at lim
    simpa only [finiteWords,if_neg (by omega : ¬ L ≤ 7)] using lim
  have rest := (sum_le paperRequests.tail (fun r => (params r L).card)
    (charge (fun e => finiteWords e.a e.b e.o L)) (fun _ row => charge_finite L hist geo row)).trans_eq
      (total hist (fun e => finiteWords e.a e.b e.o L))
  have cover := (all_occurrences L).trans_eq (split_rows table_split (fun r => (params r L).card))
  exact cover.trans (Nat.add_le_add firstest rest)

end CollatzConjecture.RegistryPhysicalTotals

/-! The number of possible parameters in a finite parent band depends
only on the parent intercept and positive stride. This includes both
boundary bands where the ballot upper alone is too weak. -/
namespace CollatzConjecture.RegistryCandidateBands
open RegistryChunkData RegistryParentCover RegistryRowZeroWordCount RegistrySpliceFamilies
open RegistryTransferNumerics RegistryEndpointCounts RegistryHistogramFold
open TriplingMersenneSupport TriplingOneFamilySparseRequests RegistryRowWordInjection
attribute [local irreducible] paperRequests

theorem before {r : RequestRay} (pos : 0<r.parentStride) (X t : ℕ) :
    t<cut r X ↔ parent r t<X := by
  unfold cut parent
  split
  · rename_i yes
    rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le pos,Nat.mul_comm t r.parentStride]
    omega
  · rename_i no
    omega

theorem candidate_bound {r : RequestRay} (pos : 0<r.parentStride) (L : ℕ) :
    (params r L).card ≤ candidate r L := by
  classical
  have subset : params r L ⊆ Finset.Ico (cut r (2^L)) (cut r (2^(L+1))) := by
    intro t ht
    have band := (Finset.mem_filter.mp ht).2.1
    refine Finset.mem_Ico.mpr ⟨?_,(before pos _ _).mpr band.2⟩
    exact le_of_not_gt (fun h => (not_lt_of_ge band.1) ((before pos _ _).mp h))
  have bound := Finset.card_le_card subset
  rw [Nat.card_Ico] at bound
  exact bound

theorem small_cover (L : ℕ) : (actual L).card ≤ (rowZeroBand L).card+
    (paperRequests.tail.map fun r => candidate r L).sum := by
  apply (actual_count L).trans
  apply Nat.add_le_add_left
  apply sum_le
  intro r hr
  have row : r ∈ paperRequests := (congrArg (fun rows : List RequestRay => r ∈ rows) table_split).mpr
    (List.mem_cons_of_mem _ hr)
  exact candidate_bound (OneFamilyPaperRequestBounds.paper_ray_bounds r row).1 L

private theorem arithmetic20 {A z : ℕ} (upper : A ≤ z+1584) (lower : 78 ≤ z) :
    A ≤ 38*z := by omega

private theorem arithmetic21 {A z : ℕ} (upper : A ≤ z+3345) (lower : 91 ≤ z) :
    A ≤ 38*z := by omega

theorem band20 (census : (paperRequests.tail.map fun r => candidate r 20).sum=1584) :
    (actual 20).card ≤ 38*(rowZeroBand 20).card := by
  have lower := middle_denominator 12
  have test : count headPart 12 (endGate headStart 12)=78 := by decide +kernel
  rw [test] at lower
  change 78 ≤ (rowZeroBand 20).card at lower
  have upper := small_cover 20
  rw [census] at upper
  exact arithmetic20 upper lower

theorem band21 (census : (paperRequests.tail.map fun r => candidate r 21).sum=3345) :
    (actual 21).card ≤ 38*(rowZeroBand 21).card := by
  have lower := middle_denominator 13
  have test : count headPart 13 (endGate headStart 13)=91 := by decide +kernel
  rw [test] at lower
  change 91 ≤ (rowZeroBand 21).card at lower
  have upper := small_cover 21
  rw [census] at upper
  exact arithmetic21 upper lower

end CollatzConjecture.RegistryCandidateBands

/-! The same original occurrence bound covers all three length ranges. -/
namespace CollatzConjecture.RegistryAllBandAssembly
open RegistryPhysicalTotals RegistryParentCover RegistryRowZeroWordCount
open RegistrySignatureAPI RegistryTransferNumerics RegistryEndpointCounts
open RegistrySpliceFamilies RegistryCandidateBands RegistryFiniteBandComparison
open RegistryChunkData TriplingMersenneSupport

theorem middle {L : ℕ} (lo : 22 ≤ L) (hi : L<48) (hist : Histogram) (geo : Geometry) :
    (actual L).card ≤ 94*(rowZeroBand L).card := by
  have covered : (actual L).card ≤ allSourceWords L := finite_bound (by omega) hist geo
  have d := middle_denominator (L-8)
  rw [show L-8+8=L by omega] at d
  exact covered.trans ((middle_bound lo hi).trans (Nat.mul_le_mul_left _ d))

theorem all_micro {L : ℕ}
    (small : ∀ k<20, (actual k).card ≤ 2*(rowZeroBand k).card)
    (c20 : (paperRequests.tail.map fun r => candidate r 20).sum=1584)
    (c21 : (paperRequests.tail.map fun r => candidate r 21).sum=3345)
    (hist : Histogram) (geo : Geometry) (costs : Approved) :
    1000000*(actual L).card ≤ 131247233*(rowZeroBand L).card := by
  by_cases low : L<20
  · have h := small L low
    omega
  by_cases x : L=20
  · subst L
    have h := band20 c20
    omega
  by_cases y : L=21
  · subst L
    have h := band21 c21
    omega
  by_cases mid : L<48
  · have h := middle (by omega : 22 ≤ L) mid hist geo
    omega
  exact large_bound (by omega : 48 ≤ L) hist geo costs

end CollatzConjecture.RegistryAllBandAssembly
