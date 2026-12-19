import Collatz.Community.Ledger.Row314RationalOrbitSquare

set_option maxRecDepth 60000
set_option maxHeartbeats 50000000

namespace CollatzConjecture.Row314Depth15ReverseSquareContacts

open Function
open Row314BatchRationalReturns (Returns)
open Row314RationalOrbitSquare (Contacts contacts)

abbrev base : ℕ := 126768278387294290
abbrev parentStep : ℕ := 184884258895036416
abbrev anchor : ℤ := -243000239402778542

abbrev physical (v : ℕ) : ℕ := base+parentStep*v
abbrev coordinate (m z : ℕ) : ℕ := m*(z+1)-2

abbrev boughtStep : ℕ := 2^181*3^8
abbrev leftStep : ℕ := 2^182*3^7
abbrev rightStep : ℕ := 2^192*3
abbrev cornerStep : ℕ := 2^193

abbrev buyer (z : ℕ) := physical (coordinate boughtStep z)
abbrev leftHelper (z : ℕ) := physical (coordinate leftStep z)
abbrev rightHelper (z : ℕ) := physical (coordinate rightStep z)
abbrev cornerHelper (z : ℕ) := physical (coordinate cornerStep z)

theorem lower_return : Returns 1 anchor 213 1 1 := by decide +kernel
theorem upper_return : Returns 1 (9*anchor-1) 191 11 7 := by decide +kernel

private theorem address {m : ℕ} (two_le : 2 ≤ m) (z : ℕ) :
    (physical (coordinate m z):ℤ)=anchor+(parentStep:ℤ)*m*(z+1) := by
  change ((base+parentStep*(m*(z+1)-2):ℕ):ℤ)=anchor+(parentStep:ℤ)*m*(z+1)
  have enough : 2 ≤ m*(z+1) := by
    calc 2 ≤ m := two_le
         _ ≤ m*(z+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos z)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub enough]
  push_cast
  unfold anchor
  ring

theorem signed_address (z : ℕ) :
    (buyer z:ℤ)=anchor+2^213*(43046721*3^8*(z+1)) := by
  rw [address (by decide : 2≤boughtStep)]
  simp only [boughtStep,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

private theorem positive (v : ℕ) : 0<physical v := Nat.add_pos_left (by decide) _

theorem reverse_contacts (z : ℕ) : Contacts (buyer z) (leftHelper z) (rightHelper z) (cornerHelper z) := by
  let w : ℤ := 43046721*((z:ℤ)+1)
  have x : 1*(cornerHelper z:ℤ)=anchor+2^(213+1+11)*w := by
    rw [address (by decide : 2≤cornerStep)]
    simp only [cornerStep,Nat.cast_pow,Nat.cast_ofNat]
    dsimp [w,parentStep]
    ring
  have c : 1*(rightHelper z:ℤ)=anchor+2^(213+11)*3^1*w := by
    rw [address (by decide : 2≤rightStep)]
    simp only [rightStep,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    dsimp [w,parentStep]
    ring
  have e : 1*(leftHelper z:ℤ)=anchor+2^(213+1)*3^7*w := by
    rw [address (by decide : 2≤leftStep)]
    simp only [leftStep,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    dsimp [w,parentStep]
    ring
  have f : 1*(buyer z:ℤ)=anchor+2^213*3^(1+7)*w := by
    rw [signed_address]
    unfold w
    ring
  have square := contacts (by decide : (1:ℤ)%2=1) lower_return upper_return
    (by decide : 213≤213) (by decide : 191≤213)
    (positive _) (positive _) (positive _) (positive _) x c e f
  obtain ⟨xc,xe,cf,ef⟩ := square
  obtain ⟨xc1,xc2,xcEq⟩ := xc
  obtain ⟨xe1,xe2,xeEq⟩ := xe
  obtain ⟨cf1,cf2,cfEq⟩ := cf
  obtain ⟨ef1,ef2,efEq⟩ := ef
  exact ⟨⟨ef2,ef1,efEq.symm⟩,⟨cf2,cf1,cfEq.symm⟩,⟨xe2,xe1,xeEq.symm⟩,⟨xc2,xc1,xcEq.symm⟩⟩

private theorem smaller {a b : ℕ} (a2 : 2 ≤ a) (_b2 : 2 ≤ b) (less : a<b) (z : ℕ) :
    physical (coordinate a z)<physical (coordinate b z) := by
  have positiveZ : 0<z+1 := Nat.succ_pos z
  have ab := Nat.mul_lt_mul_of_pos_right less positiveZ
  have al := Nat.le_mul_of_pos_right a positiveZ
  have bl := Nat.le_mul_of_pos_right b positiveZ
  have params : coordinate a z<coordinate b z := by unfold coordinate; omega
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left params (by decide)) _

theorem helpers_smaller (z : ℕ) :
    leftHelper z<buyer z ∧ rightHelper z<buyer z ∧ cornerHelper z<buyer z := by
  exact ⟨smaller (by decide) (by decide) (by decide) z,
    smaller (by decide) (by decide) (by decide) z,
    smaller (by decide) (by decide) (by decide) z⟩

#print axioms lower_return
#print axioms upper_return
#print axioms reverse_contacts
#print axioms helpers_smaller
end CollatzConjecture.Row314Depth15ReverseSquareContacts
