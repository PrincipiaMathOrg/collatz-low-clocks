import Collatz.Community.Ledger.AffinePhysicalShare

/-! Count the genuine original paper parents in the simultaneous congruence
    C = 367962 mod 2^20, C = 1 mod 3^37. The lower bound uses live sources of
    the original row zero and compares distinct parents at the same cutoff. -/
namespace CollatzConjecture.TernaryTwoArmShare

open Finset TriplingOneFamilySparseRequests FullHorizonOccupancy
open TriplingMersenneSupport (S paperRequests)

abbrev base : ℕ := 350430297772327460773210
abbrev period : ℕ := 472156896903558450905088
abbrev sourceBase : ℕ := 1401721191089309843092839
abbrev sourceStride : ℕ := 1888627587614233803620352
abbrev parentAt (t : ℕ) := base+period*t
abbrev sourceAt (t : ℕ) := sourceBase+sourceStride*t
abbrev zeroRow : RequestRay := ⟨615,576,154,144⟩

abbrev Sector (C : ℕ) := C%2^20=367962 ∧ C%3^37=1

theorem source_eq (t : ℕ) : sourceAt t=4*parentAt t-1 := by
  unfold sourceAt parentAt sourceBase base sourceStride period
  omega

theorem sector_iff {C : ℕ} : Sector C ↔ ∃ t,C=parentAt t := by
  have crt : Sector C ↔ C ≡ base [MOD period] :=
    Nat.modEq_and_modEq_iff_modEq_mul (a:=C) (b:=base)
      (by decide : Nat.Coprime (2^20) (3^37))
  rw [crt]
  constructor
  · intro res
    have r : C%period=base := res
    exact ⟨C/period, (Nat.mod_add_div C period).symm.trans (congrArg (·+period*(C/period)) r)⟩
  · rintro ⟨t,rfl⟩
    change (base+period*t)%period=base
    simpa [Nat.add_mod] using (show base<period by decide)

theorem zero_in_paper : zeroRow ∈ paperRequests :=
  List.mem_of_getElem? (show paperRequests[0]? = some zeroRow by rfl)

private theorem binary_length {n : ℕ} (pos : 0<n) : n.size=n.log2+1 :=
  Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le pos.ne'))

/-- The indicated physical parent occurs at this exact cofactor on the original row zero. -/
theorem active_of_live {rays : List RequestRay} (mem : zeroRow ∈ rays) {t : ℕ}
    (live : Live (sourceAt t)) : sparse Nat.size rays (parentAt t)=true := by
  let j := 2433543734530051810924+3278867339608044797952*t
  apply sparse_iff.mpr
  refine ⟨zeroRow,mem,j,by decide,?_,?_,?_⟩
  · change 154+144*j=base+period*t
    dsimp [j,base,period]
    omega
  · change (base+period*t)%144=10
    dsimp [base,period]
    omega
  · have source_eq : source zeroRow j=sourceAt t := by
      change 615+576*j=sourceBase+sourceStride*t
      dsimp [j,sourceBase,sourceStride]
      omega
    rw [source_eq,binary_length live.1]
    exact (live_iff_drops live.1).mp live

theorem sparse_of_live {t : ℕ} (live : Live (sourceAt t)) : S (parentAt t) :=
  active_of_live zero_in_paper live

theorem family_bounds : AffinePhysicalShare.Bounds sourceBase 22 (3^37) 61 104 base period 185 := by
  refine ⟨⟨225141952945498681,by decide⟩,?_,by decide,by decide,by decide,by decide⟩
  have finite : ∀ i : Fin 23, 2^i.val ≤ shortcutSlope i.val sourceBase := by decide +kernel
  exact fun i hi => finite ⟨i,by omega⟩

/-- The numerator counts original sparse physical parents satisfying both arithmetic congruences. -/
abbrev membersUpTo (X : ℕ) : Finset ℕ := (SymmetricShare.sparseUpTo X).filter Sector

theorem mem_membersUpTo {C X : ℕ} : C ∈ membersUpTo X ↔ 0<C ∧ C≤X ∧ S C ∧ Sector C := by
  constructor
  · intro mem
    obtain ⟨inS,phase⟩ := mem_filter.mp mem
    obtain ⟨interval,active⟩ := mem_filter.mp inS
    exact ⟨(mem_Icc.mp interval).1,(mem_Icc.mp interval).2,active,phase⟩
  · rintro ⟨pos,cap,active,phase⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,cap⟩,active⟩,phase⟩

theorem positive_share (X : ℕ) (large : 2^185≤X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^190*(membersUpTo X).card := by
  apply AffinePhysicalShare.sparse_share_finset family_bounds (membersUpTo X) _ large
    ((by decide : 51208120046≤2^185).trans large)
  exact fun t live pos cap => mem_membersUpTo.mpr ⟨pos,cap,sparse_of_live live,sector_iff.mpr ⟨t,rfl⟩⟩

/-- For any cutoff there is a larger original sparse parent in this sector. -/
theorem cofinal (K : ℕ) : ∃ t, K<parentAt t ∧ S (parentAt t) ∧ Sector (parentAt t) := by
  have pre : ∀ i ≤ sourceStride.factorization 2, 2^i ≤ shortcutSlope i sourceBase := by
    simpa only [show sourceStride.factorization 2=22 by decide +kernel] using family_bounds.noncontracting
  obtain ⟨n,far,same,live⟩ := (progression_iff sourceBase sourceStride (by decide)).mpr pre
    (sourceBase+sourceStride*K)
  let t := (n-sourceBase)/sourceStride
  have eq : n=sourceAt t := AffinePhysicalShare.recover_cofactor (by omega) same
  rw [eq] at far live
  refine ⟨t,?_,sparse_of_live live,sector_iff.mpr ⟨t,rfl⟩⟩
  unfold sourceAt sourceBase sourceStride at far
  unfold parentAt base period
  omega

/-- At cofactor 585 the original source survives all 90 shortcuts of its full horizon. -/
theorem witness : S 276562214986354021240249690 ∧ Sector 276562214986354021240249690 := by
  change S (parentAt 585) ∧ Sector (parentAt 585)
  refine ⟨sparse_of_live ?_,sector_iff.mpr ⟨585,rfl⟩⟩
  apply (live_iff_drops (by decide)).mpr
  decide +kernel

#print axioms sector_iff
#print axioms sparse_of_live
#print axioms positive_share
#print axioms cofinal
#print axioms witness
end CollatzConjecture.TernaryTwoArmShare
