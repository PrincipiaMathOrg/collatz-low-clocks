import Collatz.Community.Ledger.Row314GuardedSeedReachability

namespace CollatzConjecture.Row314SeedBinaryNormalForm

set_option exponentiation.threshold 10000

open Row314CommonRank (parent)
open Row314PositiveSeedNeighborhoods (Family Ready)
open Row314BatchSeedCriterion (Covered)
open Row314ResidualBuyerRank (Source)
open Row314GuardedSeedReachability (exists_ready_clock_iff covered_of_both_arms_reach_one)

theorem fits_iff_index_lt (a j : ℕ) : parent a≤288*2^j ↔ a<2^j := by
  unfold parent
  omega

/-- The seed at a given clock is the canonical low binary residue. The
size test forces the next 5480 binary digits above its first j to vanish. -/
theorem covered_iff_binary_seed (h : ℕ) :
    Covered h ↔ ∃ j, 3≤j ∧ h%2^(j+5480)<2^j ∧
      Family (h%2^(j+5480)) ∧ Ready (h%2^(j+5480)) j := by
  constructor
  · rintro ⟨a,j,w,family,big,small,ready,eq⟩
    have fit := (fits_iff_index_lt a j).mp small
    have width : (2:ℕ)^j≤2^(j+5480) := Nat.pow_le_pow_right (by decide) (by omega)
    have residue : h%2^(j+5480)=a := by
      rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (fit.trans_le width)]
    exact ⟨j,big,by rwa [residue],by rwa [residue],by rwa [residue]⟩
  · rintro ⟨j,big,fit,family,ready⟩
    refine ⟨h%2^(j+5480),j,h/2^(j+5480),family,big,?_,ready,?_⟩
    · exact (fits_iff_index_lt _ _).mpr fit
    · exact (Nat.mod_add_div h (2^(j+5480))).symm

private theorem split_at_clock (h j : ℕ) :
    h%2^(j+5480)=h%2^j+2^j*(h/2^j%2^5480) := by
  rw [pow_add,Nat.mod_mul]

private theorem zero_block_iff (h j : ℕ) :
    h/2^j%2^5480=0 ↔ h%2^(j+5480)<2^j := by
  rw [split_at_clock h j]
  constructor
  · intro zero
    rw [zero,Nat.mul_zero,Nat.add_zero]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro small
    by_contra nonzero
    have large := Nat.le_mul_of_pos_right (2^j) (Nat.pos_of_ne_zero nonzero)
    omega

private theorem residue_of_zero_block {h j : ℕ} (zero : h/2^j%2^5480=0) :
    h%2^(j+5480)=h%2^j := by rw [split_at_clock h j,zero,Nat.mul_zero,Nat.add_zero]

theorem covered_iff_zero_block (h : ℕ) :
    Covered h ↔ ∃ j, 3≤j ∧ h/2^j%2^5480=0 ∧ Family (h%2^j) ∧ Ready (h%2^j) j := by
  rw [covered_iff_binary_seed]
  constructor
  · rintro ⟨j,big,small,family,ready⟩
    have zero := (zero_block_iff h j).mpr small
    rw [residue_of_zero_block zero] at family ready
    exact ⟨j,big,zero,family,ready⟩
  · rintro ⟨j,big,zero,family,ready⟩
    rw [←residue_of_zero_block zero] at family ready
    exact ⟨j,big,(zero_block_iff h j).mp zero,family,ready⟩

theorem family_of_low_digits {h j : ℕ} (big : 3≤j) (family : Family h) :
    Family (h%2^j) := by
  rcases family with even|seven
  · have div : (2:ℕ)∣2^j := by
      simpa only [pow_one] using Nat.pow_dvd_pow (2:ℕ) (show 1≤j by omega)
    exact Or.inl ((Nat.mod_mod_of_dvd h div).trans even)
  · have div : (8:ℕ)∣2^j := Nat.pow_dvd_pow (2:ℕ) big
    exact Or.inr ((Nat.mod_mod_of_dvd h div).trans seven)

theorem source_misses_zero_block {h j : ℕ} (source : Source h) (big : 3≤j)
    (family : Family h) (zero : h/2^j%2^5480=0) : ¬Ready (h%2^j) j :=
  fun ready => source.seed ((covered_iff_zero_block h).mpr
    ⟨j,big,zero,family_of_low_digits big family,ready⟩)

theorem source_misses_binary_seed {h j : ℕ} (source : Source h) (big : 3≤j)
    (fit : h%2^(j+5480)<2^j) (family : Family (h%2^(j+5480))) :
    ¬Ready (h%2^(j+5480)) j :=
  fun ready => source.seed ((covered_iff_binary_seed h).mpr ⟨j,big,fit,family,ready⟩)

/-- Below the minimum nonzero displacement, the only possible centre is h. -/
theorem covered_before_first_displacement_iff {h : ℕ} (family : Family h)
    (small : h<2^5483) :
    Covered h ↔ ReachesOne (parent h) ∧ ReachesOne (9*parent h-1) := by
  constructor
  · rintro ⟨a,j,w,_,big,fit,ready,eq⟩
    have zero : w=0 := by
      by_contra nonzero
      have width : (2:ℕ)^5483≤2^(j+5480) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have mul : 2^(j+5480)≤2^(j+5480)*w :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero nonzero)
      have addr : 2^(j+5480)*w≤h := by rw [eq]; omega
      exact (Nat.not_lt_of_ge (width.trans (mul.trans addr))) small
    have atCentre : h=a := by simpa only [zero,Nat.mul_zero,Nat.add_zero] using eq
    rw [atCentre]
    exact (exists_ready_clock_iff (a:=a) (J:=3)).mp ⟨j,big,fit,ready⟩
  · rintro ⟨lo,hi⟩
    exact covered_of_both_arms_reach_one family lo hi

def CoveredFromSmall (h : ℕ) : Prop :=
  ∃ a j w, a<1024 ∧ Family a ∧ 3≤j ∧ parent a≤288*2^j ∧
    Ready a j ∧ h=a+2^(j+5480)*w

/-- At the original guarded binary depth, zero is the only possible small
centre. Its exact cutoff is the first common Ready clock, namely 88. -/
theorem guarded_small_centre_iff (t : ℕ) :
    CoveredFromSmall (2^24*t) ↔ (2:ℕ)^5544∣t := by
  constructor
  · rintro ⟨a,j,w,small,_,big,fit,ready,eq⟩
    have divTail : (2:ℕ)^24∣2^(j+5480)*w :=
      dvd_mul_of_dvd_left (Nat.pow_dvd_pow (2:ℕ) (show 24≤j+5480 by omega)) w
    have divA : (2:ℕ)^24∣a :=
      (Nat.dvd_add_iff_left divTail).mpr (eq ▸ dvd_mul_right (2^24) t)
    have az : a=0 := Nat.eq_zero_of_dvd_of_lt divA (small.trans (by decide))
    subst a
    exact (Row314GuardedSeedReachability.covered_from_zero_seed_iff t).mp
      ⟨j,w,big,fit,ready,by simpa only [zero_add] using eq⟩
  · intro hit
    obtain ⟨j,w,big,fit,ready,eq⟩ :=
      (Row314GuardedSeedReachability.covered_from_zero_seed_iff t).mpr hit
    exact ⟨0,j,w,by decide,Or.inl rfl,big,fit,ready,by simpa only [zero_add] using eq⟩

theorem no_small_centre_of_index_mod {h : ℕ} (away : 1024≤h%65536) :
    ¬CoveredFromSmall h := by
  rintro ⟨a,j,w,small,_,_,_,_,eq⟩
  have divTail : 65536∣2^(j+5480)*w :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow (2:ℕ) (show 16≤j+5480 by omega)) w
  have residue := congrArg (fun n : ℕ => n%65536) eq
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd divTail,Nat.add_zero,Nat.mod_mod,
    Nat.mod_eq_of_lt (small.trans (by decide))] at residue
  omega

theorem no_small_centre_on_depth15_shield (v : ℕ) :
    ¬CoveredFromSmall (440167633289216+641959232274432*v) :=
  no_small_centre_of_index_mod (by omega)

#print axioms covered_iff_binary_seed
#print axioms covered_iff_zero_block
#print axioms source_misses_zero_block
#print axioms source_misses_binary_seed
#print axioms covered_before_first_displacement_iff
#print axioms guarded_small_centre_iff
#print axioms no_small_centre_on_depth15_shield
end CollatzConjecture.Row314SeedBinaryNormalForm
