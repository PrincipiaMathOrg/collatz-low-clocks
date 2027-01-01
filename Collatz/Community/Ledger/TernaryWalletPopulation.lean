import Collatz.Community.Ledger.TernaryMeetWallet
import Collatz.Community.Ledger.TernaryTwoArmShare
import Collatz.Community.Ledger.TriplingForwardBandResidual
import Collatz.Community.Ledger.AffinePhysicalShare
import Collatz.Community.Ledger.DirectedPrefixSourceRule
import Collatz.Community.Ledger.MarkedBandSources
import Collatz.Community.Ledger.DirectedClock24

/-! A 12-clock join recognizes another ternary original-wallet class. The original
    row-zero source drops at clock eight throughout this phase. Row 26 supplies
    live sources of a physical subclass disjoint from both preceding policies. -/
namespace CollatzConjecture.TernaryRow26Share

open Function Finset TriplingOneFamilySparseRequests FullHorizonOccupancy
open TriplingMersenneSupport (S paperRequests)
open TernaryMeetWallet (candidate mate accepts accepts_of_match)

abbrev base : ℕ := 328757282845527074698
abbrev period : ℕ := 1092955779869348265984
abbrev sourceBase : ℕ := 23115746450076122439
abbrev sourceStride : ℕ := 76848453272063549952
abbrev parentAt (t : ℕ) := base+period*t
abbrev sourceAt (t : ℕ) := sourceBase+sourceStride*t
abbrev row : RequestRay := ⟨43335,41472,616330,589824⟩
abbrev Sector (C : ℕ) := C%65536=26506 ∧ C%3^34=1

/-- The upper 9C−1 and mate 9C−10 coincide after exactly twelve applications. -/
theorem aligned12 {C : ℕ} (phase : C%4096=1930) :
    shortcutStep^[12] (9*C-1) = shortcutStep^[12] (mate C 2) := by
  obtain ⟨t,rfl⟩ : ∃ t,C=1930+4096*t := ⟨C/4096,by omega⟩
  rw [show 9*(1930+4096*t)-1=17369+36864*t by omega,
    show mate (1930+4096*t) 2=17360+36864*t by unfold mate; omega,
    ForwardSourceReduction.iterate_on_ray (by decide : 2^12 ∣ 36864),
    ForwardSourceReduction.iterate_on_ray (by decide : 2^12 ∣ 36864)]
  rfl

/-- At ternary depth 34, the common mate has a 36-step odd inverse inside the original wallet. -/
theorem accepts_phase {C : ℕ} (phase : C%4096=1930) (ternary : C%3^34=1) : accepts C=true := by
  let w := C/3^34
  have repr : C=1+3^34*w := (Nat.mod_add_div C (3^34)).symm.trans (congrArg (·+3^34*w) ternary)
  have pw : 0<w := by
    by_contra! no
    have zero : w=0 := by omega
    rw [zero,Nat.mul_zero,Nat.add_zero] at repr
    subst C
    revert phase
    decide
  have low : 2^34≤ C := calc
    _ ≤ 3^34 := by decide
    _ ≤ 3^34*w := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (3^34) pw
    _ ≤ C := by omega
  have len : 34<C.size := Nat.lt_size.mpr low
  have fact : C-1=3^34*w := (congrArg (fun a : ℕ => a-1) repr).trans (Nat.add_sub_cancel_left 1 _)
  have power : 3^34 ∣ C-1 := ⟨w,fact⟩
  have deep : 3^29 ∣ C-1 := dvd_trans (pow_dvd_pow (3:ℕ) (by decide : 29≤34)) power
  apply accepts_of_match deep (by omega : 34≤ C.size) (by omega : 2≤ C.size) (by omega : 12≤ C.size) power _ _ (aligned12 phase)
  all_goals rw [candidate,fact,Nat.mul_div_cancel_left _ (by decide : 0<(3:ℕ)^34)]
  · change 0<68719476736*w-1
    omega
  · calc
      _ ≤ 196609*(2^(34+2)*w) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
      _ = (196609*2^(34+2))*w := (Nat.mul_assoc ..).symm
      _ ≤ 3^34*w := Nat.mul_le_mul_right w (by decide : 196609*(2:ℕ)^(34+2)≤3^34)
      _ ≤ 1+3^34*w := Nat.le_add_left ..
      _ = C := repr.symm

/-- The source 4C−1 of original row zero drops at clock eight on the whole 12-bit phase. -/
theorem row_zero_drops {C : ℕ} (phase : C%4096=1930) :
    shortcutStep^[8] (4*C-1)<4*C-1 ∧ ¬Live (4*C-1) := by
  obtain ⟨t,rfl⟩ : ∃ t,C=1930+4096*t := ⟨C/4096,by omega⟩
  rw [show 4*(1930+4096*t)-1=7719+16384*t by omega]
  have at_eight : shortcutStep^[8] (7719+16384*t) = 7328+15552*t := by
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^8 ∣ 16384)]
    rfl
  have drop : shortcutStep^[8] (7719+16384*t)<7719+16384*t := by rw [at_eight]; omega
  refine ⟨drop,?_⟩
  intro live
  have lg : 8≤(7719+16384*t).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  exact (not_le_of_gt drop) (live.2 8 (by omega))

private abbrev suffix (i : ℕ) := 26506+65536*i

set_option maxHeartbeats 0 in
private theorem suffix_order : ∀ i : Fin 256,
    let x := suffix i
    let l := shortcutStep^[24] x
    let u := shortcutStep^[24] (9*x-1)
    let p := shortcutSlope 24 x
    let q := 9*shortcutSlope 24 (9*x-1)
    (l<u ∧ p≤ q) ∨ (u<l ∧ q≤ p) := by decide +kernel

/-- The row-26 subclass omits every equality of the actual arms at clock 24. -/
theorem misses24 {C : ℕ} (phase : C%65536=26506) : ¬DirectedClock24.Hit C := by
  let k := C/65536
  let i : Fin 256 := ⟨k%256,Nat.mod_lt _ (by decide)⟩
  let t := k/256
  have parts : C=suffix i+2^24*t := by dsimp [suffix,i,k,t]; omega
  have pos : 0<suffix i := by dsimp [suffix]; omega
  have up : 9*C-1=(9*suffix i-1)+2^24*(9*t) := by omega
  intro hit
  change shortcutStep^[24] C=shortcutStep^[24] (9*C-1) at hit
  rw [up,parts,shortcutIterate_add_pow,shortcutIterate_add_pow] at hit
  rcases suffix_order i with ⟨strict,slopes⟩|⟨strict,slopes⟩
  all_goals have mult := Nat.mul_le_mul_right t slopes
  all_goals rw [Nat.mul_comm 9 _,Nat.mul_assoc] at mult
  all_goals omega

/-- The broader 12-bit phase can meet the old clock-24 policy. -/
theorem broad_overlap : ∃ C, C%4096=1930 ∧ C%3^34=1 ∧ DirectedClock24.Hit C := by
  refine ⟨90292679913341256218506,by decide,by decide,?_⟩
  unfold DirectedClock24.Hit
  decide +kernel

theorem misses117 {C : ℕ} (phase : C%4096=1930) : ¬SourcePriceOriginalWallet.PaidCylinder C := by
  intro paid
  have old : C ≡ 4010 [MOD 4096] :=
    (paid.of_dvd (by decide : 4096 ∣ SourcePriceOriginalWallet.modulus)).trans (by decide)
  change C%4096=4010%4096 at old
  omega

theorem distinct20 {C : ℕ} (phase : C%4096=1930) : C%2^20≠367962 := by omega

theorem matching {C : ℕ} (member : Sector C) : C%4096=1930 := by have := member.1; omega

theorem sector_iff {C : ℕ} : Sector C ↔ ∃ t,C=parentAt t := by
  have crt : Sector C ↔ C ≡ base [MOD period] :=
    Nat.modEq_and_modEq_iff_modEq_mul (a:=C) (b:=base) (by decide : Nat.Coprime 65536 (3^34))
  rw [crt]
  constructor
  · intro res
    have r : C%period=base := res
    exact ⟨C/period, (Nat.mod_add_div C period).symm.trans (congrArg (·+period*(C/period)) r)⟩
  · rintro ⟨t,rfl⟩
    change (base+period*t)%period=base
    simpa [Nat.add_mod] using (show base<period by decide)

open private paper_at from Collatz.Community.Ledger.DirectedPrefixSourceRule

set_option maxRecDepth 100000 in
theorem row_in_paper : row ∈ paperRequests :=
  paper_at 0 24 _ _ (by decide +kernel) rfl (by decide +kernel)

private theorem bit_length {n : ℕ} (pos : 0<n) : n.size=n.log2+1 :=
  Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le pos.ne'))

theorem active_of_live {rays : List RequestRay} (mem : row ∈ rays) {t : ℕ}
    (live : Live (sourceAt t)) : sparse Nat.size rays (parentAt t)=true := by
  let j := 557382003522282+1853020188851841*t
  apply sparse_iff.mpr
  refine ⟨row,mem,j,by decide,?_,?_,?_⟩
  · change 616330+589824*j=base+period*t
    dsimp [j,base,period]
    omega
  · change (base+period*t)%144=10
    dsimp [base,period]
    omega
  · have src : source row j=sourceAt t := by
      change 43335+41472*j=sourceBase+sourceStride*t
      dsimp [j,sourceBase,sourceStride]
      omega
    rw [src,bit_length live.1]
    exact (live_iff_drops live.1).mp live

theorem sparse_of_live {t : ℕ} (live : Live (sourceAt t)) : S (parentAt t) :=
  active_of_live row_in_paper live

theorem family_bounds : AffinePhysicalShare.Bounds sourceBase 9 150094635296999121 59 100 base period 172 := by
  refine ⟨⟨75047317648499560,by decide⟩,?_,by decide,by decide,by decide,by decide⟩
  have finite : ∀ i : Fin 10, 2^i.val ≤ shortcutSlope i.val sourceBase := by decide +kernel
  exact fun i hi => finite ⟨i,by omega⟩

/-- Distinct genuine physical parents in the narrower row-26 congruence class. -/
abbrev membersUpTo (X : ℕ) : Finset ℕ := (SymmetricShare.sparseUpTo X).filter Sector

theorem mem_membersUpTo {C X : ℕ} : C ∈ membersUpTo X ↔ 0<C ∧ C≤ X ∧ S C ∧ Sector C := by
  constructor
  · intro mem
    obtain ⟨inS,phase⟩ := mem_filter.mp mem
    obtain ⟨interval,active⟩ := mem_filter.mp inS
    exact ⟨(mem_Icc.mp interval).1,(mem_Icc.mp interval).2,active,phase⟩
  · rintro ⟨pos,cap,active,phase⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,cap⟩,active⟩,phase⟩

theorem positive_share (X : ℕ) (large : 2^172≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^177*(membersUpTo X).card := by
  apply AffinePhysicalShare.sparse_share_finset family_bounds (membersUpTo X) _ large
    ((by decide : 51208120046≤2^172).trans large)
  exact fun t live pos cap => mem_membersUpTo.mpr ⟨pos,cap,sparse_of_live live,sector_iff.mpr ⟨t,rfl⟩⟩

/-- The entire counted numerator is new relative to both named policies. -/
theorem gain_of_mem {C X : ℕ} (mem : C ∈ membersUpTo X) :
    DirectedClock24.OutsideBoth C ∧ accepts C=true ∧ ¬Live (4*C-1) ∧ C%2^20≠367962 := by
  obtain ⟨_,_,active,sec⟩ := mem_membersUpTo.mp mem
  have phase := matching sec
  exact ⟨⟨active,misses117 phase,misses24 sec.1⟩,accepts_phase phase sec.2,(row_zero_drops phase).2,distinct20 phase⟩

theorem cofinal (K : ℕ) : ∃ t, K<parentAt t ∧ S (parentAt t) ∧ Sector (parentAt t) := by
  have pre : ∀ i ≤ sourceStride.factorization 2, 2^i ≤ shortcutSlope i sourceBase := by
    simpa only [show sourceStride.factorization 2=9 by decide +kernel] using family_bounds.noncontracting
  obtain ⟨n,far,same,live⟩ := (progression_iff sourceBase sourceStride (by decide)).mpr pre
    (sourceBase+sourceStride*K)
  let t := (n-sourceBase)/sourceStride
  have eq : n=sourceAt t := AffinePhysicalShare.recover_cofactor (by omega) same
  rw [eq] at far live
  refine ⟨t,?_,sparse_of_live live,sector_iff.mpr ⟨t,rfl⟩⟩
  unfold sourceAt sourceBase sourceStride at far
  unfold parentAt base period
  omega

theorem witness : S 33117430678925975054218 ∧ Sector 33117430678925975054218 := by
  change S (parentAt 30) ∧ Sector (parentAt 30)
  refine ⟨sparse_of_live ?_,sector_iff.mpr ⟨30,rfl⟩⟩
  apply (live_iff_drops (by decide)).mpr
  decide +kernel

#print axioms accepts_phase
#print axioms row_zero_drops
#print axioms gain_of_mem
#print axioms positive_share
#print axioms cofinal
#print axioms witness
end CollatzConjecture.TernaryRow26Share

/-! Compare the two-arm class witness with the older full-horizon and forward-band
    tests. The comprehensive inverse search needs only be run on the upper arm. -/
namespace CollatzConjecture.TernaryTwoArmWitness

open Function TriplingShortAncestorResidual TriplingFullHorizonResidual TriplingForwardBandResidual

abbrev B : ℕ := 276562214986354021240249690
abbrev U : ℕ := 9*B-1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem misses_ancestors : search B (B.log2+1) U=false := by
  rw [← TriplingResidual4Witness.prunedSearch_eq]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem misses_forward_bank : ResistantTwoBlockNative.forwardCheck B U=false ∧
    TriplingExactWordDecision.bank B (6*B-1)=false := by decide +kernel

/-- Both pure-ancestor tests, the single-block bank and the upper forward test
    miss. These upper-arm failures suffice for all disjuncts of test4. -/
theorem residual4 : Residual4 B := by
  have physical : 10+144*(B/144)=B := by decide
  have clock : TriplingSymmetricResidual.clock B=B.log2+1 := by decide
  have short : shortAncestor B U=false := (reverse_search_eq B U).symm.trans misses_ancestors
  change test4 (B/144)=false
  unfold test4 TriplingSymmetricResidual.test TriplingSymmetricResidual.pairSearch fullPair extended
    TriplingExactWordDecision.improved
  simp only [physical,clock,misses_forward_bank.1,
    misses_forward_bank.2,short,misses_ancestors,Bool.or_false,Bool.and_false]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- First forward wallet entries in the quadratic band occur at clocks 72 and 235. -/
theorem clocks :
    bandSearch B (B^2) shortcutStep 71 B=false ∧ bandSearch B (B^2) shortcutStep 72 B=true ∧
    bandSearch B (B^2) shortcutStep 234 U=false ∧ bandSearch B (B^2) shortcutStep 235 U=true ∧
    shortcutStep^[72] B=976687922743964334185 ∧
    shortcutStep^[235] U=1162400425782528183716 := by decide +kernel

theorem band_accepts : bandPair B=true := by
  change (forwardBand B (B^2) B && forwardBand B (B^2) U)=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · obtain ⟨j,_,visit⟩ := (bandSearch_iff B (B^2) shortcutStep 72 B).mp clocks.2.1
    exact (forwardBand_iff ..).mpr ⟨j,visit⟩
  · obtain ⟨j,_,visit⟩ := (bandSearch_iff B (B^2) shortcutStep 235 U).mp clocks.2.2.2.1
    exact (forwardBand_iff ..).mpr ⟨j,visit⟩

/-- This genuine original sparse parent in the paid sector survives R4 and is
    already served by the older quadratic forward-band test. -/
theorem witness_comparison : TriplingMersenneSupport.S B ∧ TernaryTwoArmShare.Sector B ∧
    Residual4 B ∧ ¬ResidualBand B := by
  refine ⟨TernaryTwoArmShare.witness.1,TernaryTwoArmShare.witness.2,residual4,?_⟩
  intro surviving
  exact Bool.noConfusion (band_accepts.symm.trans surviving.2)

#print axioms residual4
#print axioms clocks
#print axioms band_accepts
#print axioms witness_comparison
end CollatzConjecture.TernaryTwoArmWitness

/-! Count both mixed payments among previously unpaid original sparse parents, at one cutoff. -/
namespace CollatzConjecture.TernaryWalletPopulation
open Finset TriplingMersenneSupport FullHorizonOccupancy TernaryMeetWallet
open DirectedClock24 (paperWhere mem_paperWhere)
open SymmetricShare (sparseUpTo)

abbrev OldPaid (C : ℕ) := SourcePriceOriginalWallet.PaidCylinder C ∨ DirectedClock24.Hit C

def Gained (C : ℕ) : Prop := DirectedClock24.OutsideBoth C ∧ accepts C = true

def Paid (C : ℕ) : Prop := OldPaid C ∨ accepts C = true

private theorem gain_first {C X : ℕ} (h : C ∈ TernaryTwoArmShare.membersUpTo X) :
    Gained C ∧ C%2^20=367962 := by
  obtain ⟨_,_,active,p,q⟩ := TernaryTwoArmShare.mem_membersUpTo.mp h
  exact ⟨⟨⟨active,sector_misses117 p,sector_misses24 p⟩,accepts_sector p q⟩,p⟩

private theorem gain_second {C X : ℕ} (h : C ∈ TernaryRow26Share.membersUpTo X) :
    Gained C ∧ C%2^20≠367962 := by
  obtain ⟨outside,yes,_,distinct⟩ := TernaryRow26Share.gain_of_mem h
  exact ⟨⟨outside,yes⟩,distinct⟩

private theorem count_disjoint {a b c : Finset ℕ} (dis : Disjoint a b) (one : a ⊆ c) (two : b ⊆ c) :
    a.card+b.card ≤ c.card := by
  rw [←Finset.card_union_of_disjoint dis]
  exact Finset.card_le_card (Finset.union_subset one two)

/-- Disjoint gain at the old rank, relative to all original physical sparse parents. -/
theorem gained_share (X : ℕ) (large : 2^185 ≤ X) :
    (1+2^13)*(sparseUpTo X).card ≤ 18822*24*2^190*(paperWhere Gained X).card := by
  have small : 2^172 ≤ X := (by decide : (2:ℕ)^172 ≤ 2^185).trans large
  have counts := count_disjoint (a:=TernaryTwoArmShare.membersUpTo X) (b:=TernaryRow26Share.membersUpTo X)
    (c:=paperWhere Gained X) (Finset.disjoint_left.mpr (fun _ m n => (gain_second n).2 (gain_first m).2))
    (fun _ h => mem_paperWhere.mpr ⟨(Finset.mem_filter.mp h).1,(gain_first h).1⟩)
    (fun _ h => mem_paperWhere.mpr ⟨(Finset.mem_filter.mp h).1,(gain_second h).1⟩)
  have gains := Nat.add_le_add (TernaryTwoArmShare.positive_share X large)
    (Nat.mul_le_mul_left (2^13) (TernaryRow26Share.positive_share X small))
  calc
    _ = (sparseUpTo X).card+2^13*(sparseUpTo X).card := by ring
    _ ≤ _ := gains
    _ = 18822*24*2^190*((TernaryTwoArmShare.membersUpTo X).card+(TernaryRow26Share.membersUpTo X).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ counts

/-- Previous original-wallet payments and the two mixed receipts share a common denominator. -/
theorem total_paid_share (X : ℕ) (large : 2^185 ≤ X) :
    ((2^98+1)*2^36+(1+2^13))*(sparseUpTo X).card ≤ 18822*24*2^190*(paperWhere Paid X).card := by
  have dis : Disjoint (paperWhere OldPaid X) (paperWhere Gained X) := by
    apply Finset.disjoint_left.mpr
    intro C earlier fresh
    obtain ⟨_,no117,no24⟩ := (mem_paperWhere.mp fresh).2.1
    exact (mem_paperWhere.mp earlier).2.elim no117 no24
  have counts := count_disjoint (c:=paperWhere Paid X) dis
    (fun _ h => mem_paperWhere.mpr ⟨(mem_paperWhere.mp h).1,Or.inl (mem_paperWhere.mp h).2⟩)
    (fun _ h => mem_paperWhere.mpr ⟨(mem_paperWhere.mp h).1,Or.inr (mem_paperWhere.mp h).2.2⟩)
  have old := DirectedClock24.combined_original_share X ((by decide : (2:ℕ)^149 ≤ 2^185).trans large)
  have gains := Nat.add_le_add (Nat.mul_le_mul_left (2^36) old) (gained_share X large)
  calc
    _ = 2^36*((2^98+1)*(sparseUpTo X).card)+(1+2^13)*(sparseUpTo X).card := by ring
    _ ≤ _ := gains
    _ = 18822*24*2^190*((paperWhere OldPaid X).card+(paperWhere Gained X).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ counts

private theorem survivor_bounds : AffinePhysicalShare.Bounds 7527 22 27 6 10 1882 28311552 37 := by
  refine ⟨⟨13,by decide⟩,?_,by decide,by decide,by decide,by decide⟩
  exact DirectedClock24.survivor_bounds.noncontracting

/-- Every third cofactor of the earlier surviving row-zero ray misses the ternary threshold. -/
theorem survivor {t : ℕ} (live : Live (7527+113246208*t)) : Remaining (1882+28311552*t) := by
  let u := 3*t
  have shape : DirectedClock24.sourceZero u=7527+113246208*t := by dsimp [DirectedClock24.sourceZero,u]; omega
  have pshape : DirectedClock24.parentZero u=1882+28311552*t := by dsimp [DirectedClock24.parentZero,u]; omega
  have orig : S (DirectedClock24.parentZero u) :=
    DirectedClock24.rowZero_active TernaryTwoArmShare.zero_in_paper (shape.symm ▸ live)
  have outside : DirectedClock24.OutsideBoth (1882+28311552*t) :=
    pshape ▸ (show DirectedClock24.OutsideBoth (DirectedClock24.parentZero u) from
      ⟨orig,DirectedClock24.rowZero_outside117 u,DirectedClock24.rowZero_misses u⟩)
  refine ⟨outside,?_⟩
  cases h : accepts (1882+28311552*t) with
  | false => rfl
  | true =>
    have deep := ((accepts_iff _).mp h).1
    have shallow : 27 ∣ 1882+28311552*t-1 := dvd_trans (pow_dvd_pow (3:ℕ) (by decide : 3 ≤ 29)) deep
    omega

theorem remaining_share (X : ℕ) (large : 2^37 ≤ X) :
    (sparseUpTo X).card ≤ 18822*24*2^42*(AffinePhysicalShare.upTo Remaining X).card :=
  AffinePhysicalShare.sparse_share survivor_bounds Remaining (fun _ h => survivor h) large
    ((by decide : 51208120046 ≤ 2^37).trans large)

/-- Both sides of the original R4 restriction are inhabited at genuine physical parents. -/
theorem proper_on_r4 : R4Remaining 1882 ∧
    S TernaryTwoArmWitness.B ∧ TriplingFullHorizonResidual.Residual4 TernaryTwoArmWitness.B ∧
    accepts TernaryTwoArmWitness.B = true ∧ ¬TriplingForwardBandResidual.ResidualBand TernaryTwoArmWitness.B := by
  have live : Live 7527 := (live_iff_drops (by decide)).mpr (by decide +kernel)
  have rem := survivor (t:=0) live
  obtain ⟨sparse,sector,old,newer⟩ := TernaryTwoArmWitness.witness_comparison
  exact ⟨⟨rem.1.1,(TiedSourceBandExamples.small_parent_in_band (B:=1882) (by decide) (by decide)).1,rem.2⟩,
    sparse,old,accepts_sector sector.1 sector.2,newer⟩

#print axioms gained_share
#print axioms total_paid_share
#print axioms remaining_share
#print axioms proper_on_r4
end CollatzConjecture.TernaryWalletPopulation
