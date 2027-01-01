import Collatz.Community.Ledger.Row314Raw53FourOriginalProgressions
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.Row314Raw53FourChargedOverlap
open Row314RegisteredCarryCharts (buyer)
open Row314Raw53NativePhases (raw)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
open Row314Raw53FourOriginalProgressions (residues)
open HeightOneSparseJacobiOriginal (Accepts actual_membership)

def Hit (B : ℕ) : Prop := ∃ r ∈ residues, Accepts B (buyer r) (2^20*3^30)

private theorem degree (r k : ℕ) :
    buyer (r+19683*k) = buyer r + (2^20*3^30)*k := by
  unfold buyer
  omega

private theorem in_range {r : ℕ} (h : r ∈ residues) : r < 19683 := by
  simp [residues] at h
  omega

theorem addresses (B : ℕ) : Hit B ↔ ∃ r ∈ residues, ∃ k, B=buyer (r+19683*k) := by
  constructor
  · rintro ⟨r,hr,obs⟩
    obtain ⟨k,eqn⟩ := (actual_membership B (buyer r) 20 30).mp obs
    exact ⟨r,hr,k,eqn.trans (degree r k).symm⟩
  · rintro ⟨r,hr,k,rfl⟩
    exact ⟨r,hr,(actual_membership _ _ 20 30).mpr ⟨k,degree r k⟩⟩

theorem raw_iff (s : ℕ) : Hit (buyer s) ↔ s%19683 ∈ residues := by
  rw [addresses]
  constructor
  · rintro ⟨r,hr,k,eqn⟩
    have lo := in_range hr
    unfold buyer at eqn
    rwa [show s%19683=r by omega]
  · intro found
    refine ⟨s%19683,found,s/19683,?_⟩
    exact congrArg buyer (Nat.mod_add_div s 19683).symm

theorem signed_iff (g : Guard) (hg : g ∈ guards) (i : ℕ) :
    Hit (signedBuyer g i) ↔ raw g.nativeRow i % 19683 ∈ residues := by
  rw [same_buyer g hg,raw_iff]

def commonResidues : List ℕ := [10491,12044,2039,8221]

private theorem invert (v : ℕ) :
    (11184+12856*((40296+65536*v)%19683))%19683 = v%19683 := calc
  _ = (11184+12856*(40296+65536*v))%19683 := by simp [Nat.add_mod,Nat.mul_mod]
  _ = (v+19683*(26320+42805*v))%19683 := by
    rw [show 11184+12856*(40296+65536*v) = v+19683*(26320+42805*v) by ring]
  _ = _ := by simp

/-- Pull the four raw classes back through the common 37-run coordinate. -/
theorem common_iff (v : ℕ) : Hit (buyer (40296+65536*v)) ↔ v%19683 ∈ commonResidues := by
  rw [raw_iff]
  constructor
  · intro h
    have table : residues.all (fun r => decide ((11184+12856*r)%19683 ∈ commonResidues)) = true := by decide +kernel
    rw [← invert v]
    exact of_decide_eq_true (List.all_eq_true.mp table _ h)
  · intro h
    have table : commonResidues.all (fun r => decide ((40296+65536*r)%19683 ∈ residues)) = true := by decide +kernel
    have canonical : (40296+65536*v)%19683=(40296+65536*(v%19683))%19683 := by
      simp [Nat.add_mod,Nat.mul_mod]
    rw [canonical]
    exact of_decide_eq_true (List.all_eq_true.mp table _ h)

/-- The actual coefficient at the physical buyer pays under its original Below. -/
theorem selected_original {B : ℕ} (hit : Hit B) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Row314CommonRank.Below Row314CriticalOriginal.old P B) :
    ThreeLowPairRank.Q P B := by
  obtain ⟨r,hr,k,rfl⟩ := (addresses B).mp hit
  exact Row314Raw53FourOriginalProgressions.original r hr k inv below

def commonGuards : List Guard := guards.filter fun g => decide (29 ≤ g.nativeRow.1)

theorem count : commonGuards.length=37 := by decide +kernel

def commonIndex (g : Guard) (i : ℕ) :=
  (g.nativeRow.2.1-40296)/65536+(g.nativeRow.2.2/65536)*i

private def hasCommon (g : Guard) := decide
  (g.nativeRow.2.1=40296+65536*((g.nativeRow.2.1-40296)/65536) ∧
   g.nativeRow.2.2=65536*(g.nativeRow.2.2/65536))

private theorem maps : commonGuards.all hasCommon=true := by decide +kernel

theorem common_signed_iff (g : Guard) (hg : g ∈ commonGuards) (i : ℕ) :
    Hit (signedBuyer g i) ↔ commonIndex g i % 19683 ∈ commonResidues := by
  have mem : g ∈ guards := (List.mem_filter.mp hg).1
  have good : hasCommon g=true := List.all_eq_true.mp maps g hg
  obtain ⟨base,stride⟩ := of_decide_eq_true good
  have addr : raw g.nativeRow i = 40296+65536*(commonIndex g i) := calc
    _ = g.nativeRow.2.1+g.nativeRow.2.2*i := rfl
    _ = (40296+65536*((g.nativeRow.2.1-40296)/65536))+(65536*(g.nativeRow.2.2/65536))*i :=
      congrArg₂ (fun a d : ℕ => a+d*i) base stride
    _ = _ := by unfold commonIndex; ring
  rw [same_buyer g mem i,addr,common_iff]

theorem common_signed_original (g : Guard) (hg : g ∈ commonGuards) (i : ℕ)
    (hit : commonIndex g i % 19683 ∈ commonResidues)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := selected_original ((common_signed_iff g hg i).mpr hit) inv below

#print axioms count
#print axioms common_signed_iff
#print axioms common_signed_original

#print axioms addresses
#print axioms signed_iff
#print axioms common_iff
#print axioms selected_original
end CollatzConjecture.Row314Raw53FourChargedOverlap
