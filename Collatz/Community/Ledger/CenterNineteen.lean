import Collatz.Community.Ledger.VariablePrefixWallet
import Collatz.Community.Ledger.AffinePhysicalShare
import Collatz.Community.Ledger.DirectedPrefixSourceRule

/-! A common positive ternary center supplies different ordinary mates for the two physical
arms. Original paper occurrence 1866 witnesses a positive relative share in this sector. -/
namespace CollatzConjecture.CenterNineteen
open Function Finset TriplingOneFamilySparseRequests FullHorizonOccupancy
open TriplingMersenneSupport (S paperRequests)

abbrev loMate (C : ℕ) := 3*(C-19)-1
abbrev hiMate (C : ℕ) := (C-19)/3-1

/-- Both affine endpoints are 1676+6561t for C=133898+524288t. -/
theorem lower_alignment {C : ℕ} (dy : C%524288=133898) :
    shortcutStep^[19] C=shortcutStep^[19] (loMate C) := by
  obtain ⟨t,rfl⟩ : ∃ t,C=133898+524288*t := ⟨C/524288,by omega⟩
  rw [show loMate (133898+524288*t)=401636+1572864*t by unfold loMate; omega,
    ForwardSourceReduction.iterate_on_ray (by decide : 2^19 ∣ 524288),
    ForwardSourceReduction.iterate_on_ray (by decide : 2^19 ∣ 1572864)]
  rfl

/-- The upper and its representative coincide at clock 17 for the same dyadic phase. -/
theorem upper_alignment {C : ℕ} (dy : C%524288=133898) (tri : C%3=1) :
    shortcutStep^[17] (9*C-1)=shortcutStep^[17] (hiMate C) := by
  have res : C≡658186 [MOD 524288*3] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (a:=C) (b:=658186) (by decide : Nat.Coprime 524288 3)).mp ⟨dy,tri⟩
  obtain ⟨t,rfl⟩ : ∃ t,C=658186+1572864*t := ⟨C/1572864, (Nat.mod_add_div C 1572864).symm.trans
    (congrArg (·+1572864*(C/1572864)) res)⟩
  rw [show 9*(658186+1572864*t)-1=5923673+14155776*t by omega,
    show hiMate (658186+1572864*t)=219388+524288*t by unfold hiMate; omega,
    ForwardSourceReduction.iterate_on_ray (by decide : 2^17 ∣ 14155776),
    ForwardSourceReduction.iterate_on_ray (by decide : 2^17 ∣ 524288)]
  rfl

set_option maxHeartbeats 1200000 in
/-- The actual parent supplies the quotient w through division. The variable-prefix test
uses at most 19 ordinary moves in each direction before taking the whole odd inverse run. -/
theorem accepts_at {C J : ℕ} (dy : C%524288=133898) (tri : C%3^32=19) (radius : 19≤ J) :
    VariablePrefixWallet.accepts C J=true := by
  obtain ⟨w,repr⟩ : ∃ w : ℕ,C=19+1853020188851841*w :=
    ⟨C/3^32,(Nat.mod_add_div C (3^32)).symm.trans (congrArg (·+3^32*(C/3^32)) tri)⟩
  have pos : 0<w := by
    cases w with
    | zero =>
      have small : C=19 := by simpa using repr
      exact ((by decide : 19%524288≠133898) (small ▸ dy)).elim
    | succ e => exact Nat.succ_pos e
  have m3 : C%3=1 := (show C≡19 [MOD 3^32] from tri).of_dvd (by decide : 3∣3^32)
  have lo := lower_alignment dy
  have hi := upper_alignment dy m3
  clear dy tri m3
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply VariablePrefixWallet.arm_of_prefix (e:=33) (w:=w) radius radius _ lo _ _
    · unfold loMate; omega
    · change 3*(C-19)-1+1=5559060566555523*w
      omega
    · change 196609*(8589934592*w-1)≤ C
      omega
  · apply VariablePrefixWallet.arm_of_prefix (e:=31) (w:=w) (by omega : 17≤ J) (by omega : 17≤ J) _ hi _ _
    · unfold hiMate; omega
    · change (C-19)/3-1+1=617673396283947*w
      omega
    · change 196609*(2147483648*w-1)≤ C
      omega

abbrev base : ℕ := 16332414322389362019082
abbrev period : ℕ := 62177039921456256909312
abbrev sourceBase : ℕ := 26914989422882859771
abbrev sourceStride : ℕ := 102464604362751399936
abbrev parentAt (t : ℕ) := base+period*t
abbrev sourceAt (t : ℕ) := sourceBase+sourceStride*t
abbrev row : RequestRay := ⟨721659,497664,437914378,301989888⟩
abbrev Sector (C : ℕ) := C%2^24=1706762 ∧ C%3^32=19

theorem on_sector (t : ℕ) : Sector (parentAt t) := by
  change (16332414322389362019082+62177039921456256909312*t)%16777216=1706762 ∧
    (16332414322389362019082+62177039921456256909312*t)%1853020188851841=19
  constructor <;> omega

theorem accepts_sector {C : ℕ} (sec : Sector C) : VariablePrefixWallet.accepts C C.size=true := by
  have congr : C≡1706762 [MOD 16777216] := sec.1
  have dy : C%524288=133898 := congr.of_dvd (by decide : 524288∣16777216)
  have big : 2^19≤ C := calc
    _ ≤ 1706762 := by decide
    _ = C%16777216 := sec.1.symm
    _ ≤ C := Nat.mod_le .. 
  exact accepts_at dy sec.2 (Nat.lt_size.mpr big).le

open private paper_at from Collatz.Community.Ledger.DirectedPrefixSourceRule

set_option maxRecDepth 100000 in
theorem row_in_paper : row∈paperRequests :=
  paper_at 29 8 _ _ (by decide +kernel) rfl (by decide +kernel)

private theorem bit_length {n : ℕ} (pos : 0<n) : n.size=n.log2+1 :=
  Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le pos.ne'))

theorem active_of_live {rays : List RequestRay} (mem : row∈rays) {t : ℕ} (live : Live (sourceAt t)) :
    sparse Nat.size rays (parentAt t)=true := by
  let j := 54082653000583+205891132094649*t
  apply sparse_iff.mpr
  refine ⟨row,mem,j,by decide,?_,?_,?_⟩
  · change 437914378+301989888*j=16332414322389362019082+62177039921456256909312*t
    dsimp [j]
    omega
  · change (16332414322389362019082+62177039921456256909312*t)%144=10
    omega
  · have src : source row j=sourceAt t := by
      change 721659+497664*j=26914989422882859771+102464604362751399936*t
      dsimp [j]
      omega
    rw [src,bit_length live.1]
    exact (live_iff_drops live.1).mp live

theorem sparse_of_live {t : ℕ} (live : Live (sourceAt t)) : S (parentAt t) :=
  active_of_live row_in_paper live

theorem family_bounds : AffinePhysicalShare.Bounds sourceBase 11 50031545098999707 57 97 base period 175 := by
  refine ⟨⟨25015772549499853,by decide⟩,?_,by decide,by decide,by decide,by decide⟩
  have finite : ∀ i : Fin 12, 2^i.val≤ shortcutSlope i.val sourceBase := by decide +kernel
  exact fun i hi => finite ⟨i,by omega⟩

/-- Physical parents in the safe 24-bit phase, counting each actual original sparse parent once. -/
abbrev membersUpTo (X : ℕ) : Finset ℕ := (SymmetricShare.sparseUpTo X).filter Sector

theorem mem_membersUpTo {C X : ℕ} : C∈membersUpTo X ↔ 0<C ∧ C≤ X ∧ S C ∧ Sector C := by
  constructor
  · intro m
    obtain ⟨inS,sec⟩ := mem_filter.mp m
    obtain ⟨bound,act⟩ := mem_filter.mp inS
    exact ⟨(mem_Icc.mp bound).1,(mem_Icc.mp bound).2,act,sec⟩
  · rintro ⟨pos,cap,active,sec⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,cap⟩,active⟩,sec⟩

theorem positive_share (X : ℕ) (large : 2^175≤ X) :
    (SymmetricShare.sparseUpTo X).card≤18822*24*2^180*(membersUpTo X).card := by
  apply AffinePhysicalShare.sparse_share_finset family_bounds (membersUpTo X) _ large
    ((by decide : 51208120046≤2^175).trans large)
  exact fun t live pos cap => mem_membersUpTo.mpr ⟨pos,cap,sparse_of_live live,on_sector t⟩

theorem cofinal (K : ℕ) : ∃ t, K<parentAt t ∧ S (parentAt t) ∧ Sector (parentAt t) := by
  have pre : ∀ i ≤ sourceStride.factorization 2, 2^i≤ shortcutSlope i sourceBase := by
    simpa only [show sourceStride.factorization 2=11 by decide +kernel] using family_bounds.noncontracting
  obtain ⟨n,far,same,live⟩ := (progression_iff sourceBase sourceStride (by decide)).mpr pre
    (sourceBase+sourceStride*K)
  let t := (n-sourceBase)/sourceStride
  have eq : n=sourceAt t := AffinePhysicalShare.recover_cofactor (by omega) same
  rw [eq] at far live
  refine ⟨t,?_,sparse_of_live live,on_sector t⟩
  unfold sourceAt sourceBase sourceStride at far
  unfold parentAt base period
  omega

theorem witness : S 5363557847567627456219914 ∧ Sector 5363557847567627456219914 := by
  change S (parentAt 86) ∧ Sector (parentAt 86)
  refine ⟨sparse_of_live ?_,on_sector 86⟩
  apply (live_iff_drops (by decide)).mpr
  decide +kernel

#print axioms accepts_at
#print axioms positive_share
#print axioms cofinal
#print axioms witness
end CollatzConjecture.CenterNineteen
