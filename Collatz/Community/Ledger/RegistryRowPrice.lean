import Collatz.Community.Ledger.RegistrySpliceFamilies
import Collatz.Community.Ledger.RegistryPhysicalRow
import Collatz.Community.Ledger.RegistryParentCover

/-! The checked word price applies to every original physical row
occurrence, with the literal Nat.size horizon and parent dyadic band. -/
namespace CollatzConjecture.RegistryRowPrice
open RegistryPhysicalWords RegistryPhysicalRow RegistryParentCover
open RegistryRowWordInjection RegistryLiveBarrier RegistrySpliceFamilies
open RegistrySplicePrice RegistryTransferNumerics RegistryAllLengthTransfer
open RegistryEndpointCounts RegistryHeightWordBridge RegistryBallotWords
open RegistryRowZeroWordCount TriplingOneFamilySparseRequests FullHorizonOccupancy

theorem weak_of_pass {a o : ℕ} {w : List Bool} (pass : SuffixPass a o w) :
    Weak (sourceStart a o) w := by
  intro i hi
  have bound := pass i hi
  rw [pow_add,pow_add] at bound
  unfold sourceStart height RegistrySplicePrice.slope
  rw [List.length_take,Nat.min_eq_left hi]
  have val : (99:ℚ)*((2:ℚ)^a*2^i) ≤ 100*((3:ℚ)^o*3^((w.take i).count true)) :=
    by exact_mod_cast bound
  field_simp
  nlinarith only [val]

private theorem suffix_data {r : RequestRay} {a b q u : ℕ}
    (fac : r.sourceStride=2^a*u) (unit : Nat.Coprime u 2)
    (stride : 2^b ≤ r.parentStride) (large : 615 ≤ r.sourceBase)
    (hbase : 2^a*r.parentBase ≤ 2^b*r.sourceBase)
    (hstep : 2^a*r.parentStride ≤ 2^b*r.sourceStride) :
    ∃ S : Finset (List Bool), S.card=(params r (b+q)).card ∧
      (∀ w ∈ S, w.length=q) ∧
      (∀ w ∈ S, Weak (sourceStart a (shortcutOddCount a r.sourceBase)) w) := by
  classical
  let F := params r (b+q)
  let f := tail r a q
  refine ⟨F.image f,?_,?_,?_⟩
  · apply Finset.card_image_of_injOn
    intro t ht v hv eq
    exact suffix_injective fac unit (band_width (q:=q) stride)
      (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp hv).2.1 eq
  · rintro w h
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
    exact tail_length ..
  · rintro w h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_,band,alive⟩ := Finset.mem_filter.mp ht
    have min : 615 ≤ source r t := by unfold source;omega
    exact weak_of_pass (suffix_pass fac min alive (source_horizon hbase hstep band alive.1))

/-- One valid table entry bounds all L ≥ b+R without any fixed cap on L. -/
theorem physical_large {r : RequestRay} {a b u R q micro : ℕ}
    (fac : r.sourceStride=2^a*u) (unit : Nat.Coprime u 2)
    (stride : 2^b ≤ r.parentStride) (large : 615 ≤ r.sourceBase)
    (hbase : 2^a*r.parentBase ≤ 2^b*r.sourceBase)
    (hstep : 2^a*r.parentStride ≤ 2^b*r.sourceStride) (bmin : 8 ≤ b)
    (approved : checkPrice a b (shortcutOddCount a r.sourceBase) R micro=true) :
    ((params r (b+(q+R))).card:ℚ) ≤ ((micro:ℚ)/1000000)*(rowZeroBand (b+(q+R))).card := by
  obtain ⟨S,card,size,valid⟩ := suffix_data (q:=q+R) fac unit stride large hbase hstep
  have bound := row_word_bound _ _ _ _ q _ approved S size valid
  rwa [card,show 6+(b-8)+q+R+2=b+(q+R) by omega] at bound

theorem physical_middle {r : RequestRay} {a b u q : ℕ}
    (fac : r.sourceStride=2^a*u) (unit : Nat.Coprime u 2)
    (stride : 2^b ≤ r.parentStride) (large : 615 ≤ r.sourceBase)
    (hbase : 2^a*r.parentBase ≤ 2^b*r.sourceBase)
    (hstep : 2^a*r.parentStride ≤ 2^b*r.sourceStride)
    (basePass : 1 ≤ sourceStart a (shortcutOddCount a r.sourceBase)) :
    (params r (b+q)).card ≤ count (weakGate (sourceStart a (shortcutOddCount a r.sourceBase))) q
      (fun _ => true) := by
  obtain ⟨S,card,size,valid⟩ := suffix_data (q:=q) fac unit stride large hbase hstep
  let g := weakGate (sourceStart a (shortcutOddCount a r.sourceBase))
  have subset : S ⊆ selected g q (fun _ => true) := by
    intro w hw
    exact mem_selected.mpr ⟨size w hw,(weak_pass _ _ basePass).mp (valid w hw),rfl⟩
  simpa only [g,card,card_selected] using Finset.card_le_card subset

theorem physical_small {r : RequestRay} {L : ℕ} (stride : 2^L ≤ r.parentStride) :
    (params r L).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact small_band (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1 stride

def acceptedPrefix (r : RequestRay) (a : ℕ) : Bool :=
  (List.range (a+1)).all fun i => decide (99*2^i ≤ 100*3^(shortcutOddCount i r.sourceBase))

theorem reject_row {r : RequestRay} {a u : ℕ} (factor : r.sourceStride=2^a*u)
    (clock : a ≤ r.sourceBase.log2+1) (large : 615 ≤ r.sourceBase)
    (rejected : acceptedPrefix r a=false) (L : ℕ) : params r L=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t mem
  obtain ⟨_,_,alive⟩ := Finset.mem_filter.mp mem
  have low : r.sourceBase ≤ source r t := by unfold source;omega
  have monotone : r.sourceBase.log2 ≤ (source r t).log2 :=
    (Nat.le_log2 (by omega : source r t ≠ 0)).mpr ((Nat.log2_self_le (by omega : r.sourceBase ≠ 0)).trans low)
  have cl : a+0 ≤ (source r t).log2+1 := by omega
  have passes := prefix_pass (q:=0) factor (large.trans low) alive cl
  have truth : acceptedPrefix r a=true := by
    apply List.all_eq_true.mpr
    intro i hi
    simpa only [decide_eq_true_eq] using passes i (by have h:=List.mem_range.mp hi;omega)
  rw [truth] at rejected
  contradiction

theorem sourceStart_ge_one {r : RequestRay} {a : ℕ} (yes : acceptedPrefix r a=true) :
    1 ≤ sourceStart a (shortcutOddCount a r.sourceBase) := by
  have h := List.all_eq_true.mp yes a (List.mem_range.mpr (by omega))
  have bound := of_decide_eq_true h
  change 99*2^a ≤ 100*3^(shortcutOddCount a r.sourceBase) at bound
  have rat : (99:ℚ)*2^a ≤ 100*3^(shortcutOddCount a r.sourceBase) := by exact_mod_cast bound
  unfold sourceStart height
  field_simp
  linarith

/-- The literal head occurrence also has the finite upper signature
(a,b,o)=(6,7,5), so the middle table counts every original row. -/
theorem first_finite (q : ℕ) : (params first (7+q)).card ≤ 
    count (weakGate (sourceStart 6 5)) q (fun _ => true) := by
  have o : shortcutOddCount 6 first.sourceBase=5 := by decide +kernel
  have lim := physical_middle (r:=first) (a:=6) (b:=7) (u:=9) (q:=q)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [o] at lim

end CollatzConjecture.RegistryRowPrice
