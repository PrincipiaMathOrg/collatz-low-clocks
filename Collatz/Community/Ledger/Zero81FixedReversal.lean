import Mathlib.Data.Nat.ModEq
namespace CollatzConjecture.Zero81FixedReversal
set_option maxHeartbeats 300000
def HasDonor (s : ℕ) : Prop := ∃ c : ℕ,c%9=1 ∧ 3^19*c+14802422503=2^30*2^(770+54*s)

private theorem numerator (c : ℕ) (row : c%9=1) :
    (3^19*c+14802422503)%10460353203=5504330767 := by omega

theorem necessary {s : ℕ} (yes : HasDonor s) :
    Nat.powMod 2 (800+54*s) 10460353203=5504330767 := by
  obtain ⟨c,row,form⟩:=yes
  rw [Nat.powMod_def,show 800+54*s=30+(770+54*s) by omega,pow_add,←form]
  exact numerator c row

theorem obstruction : ¬HasDonor (2289060+43046721) := by
  intro h
  have bad := necessary h
  have actual : Nat.powMod 2 (800+54*(2289060+43046721)) 10460353203=8991115168 := by decide +kernel
  exact (by decide : (8991115168:ℕ)≠5504330767) (actual.symm.trans bad)

theorem coarser (p : ℕ) (hp : p∣43046721) :
    ∃ s : ℕ,s%p=2289060%p ∧ s%81=0 ∧ ¬HasDonor s := by
  refine ⟨2289060+43046721,?_,by decide,obstruction⟩
  obtain ⟨a,h⟩:=hp
  rw [h,Nat.add_mul_mod_self_left]
#print axioms necessary
#print axioms obstruction
#print axioms coarser
end CollatzConjecture.Zero81FixedReversal
