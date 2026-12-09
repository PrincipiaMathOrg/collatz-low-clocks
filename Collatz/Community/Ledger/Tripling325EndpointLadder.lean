import Collatz.Community.Ledger.TriplingClockTwoNine
import Collatz.Community.Ledger.TriplingChargedClassRank

/-! Exact upper-endpoint repairs at the combined five-row mask.
The earlier two mod-nine cases and ten further donor cases use public native
224/225 words. Four additional cases come from the conjugacy ladder below.
Only the sixteen listed APs are certified; the whole 325 interval remains open. -/
namespace CollatzConjecture.Tripling325EndpointLadder
open TriplingAffineRoute
open TriplingChargedClassRank (pay Prices gSafe)
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def marks : List (Nat × Nat) :=
  TriplingClockTwoNine.marks ++ [(288,244),(288,28),(288,82),(576,460)]

structure Repair where
  residue : Nat
  modulus : Nat
  word : List Nat
deriving DecidableEq

def Repair.start (p : Repair) : Nat := 1839+2304*p.residue
def Repair.stride (p : Repair) : Nat := 2304*p.modulus
def Repair.target (p : Repair) : Nat := 1379+1728*p.residue
def Repair.targetStride (p : Repair) : Nat := 1728*p.modulus

def repairs : List Repair := [
  ⟨0,9,[2,0,0,3,0,3,3,0,4,2,1,1,1,2,1,1,1,1,3]⟩,
  ⟨7,9,[2,0,0,3,0,3,3,4,1,2,1,2,1,1,1,1,3]⟩,
  ⟨4,27,[2,0,4,2,1,1,3,0,3,3,0,3,0,0,0,3,0,3,3,4,1,2,1,2,1,1,2,1,1,1,1,1,1,3]⟩,
  ⟨46,243,[2,0,0,3,0,3,0,0,3,3,0,3,3,4,1,2,1,2,2,2,1,1,1,2,1,1,1,1,3]⟩,
  ⟨100,243,[2,0,0,3,0,3,0,0,3,3,0,3,3,0,4,2,1,1,1,2,2,2,1,1,1,2,1,1,1,1,3]⟩,
  ⟨240,243,[2,0,0,3,0,3,3,3,3,0,0,3,0,4,2,1,2,2,2,1,1,1,1,1,1,1,1]⟩,
  ⟨226,729,[2,0,0,3,0,3,0,0,3,3,0,3,0,3,3,4,1,2,1,2,1,2,2,2,1,1,1,2,1,1,1,1,3]⟩,
  ⟨631,729,[2,0,0,3,0,3,0,0,3,3,0,3,0,3,3,0,4,2,1,1,1,2,1,2,2,2,1,1,1,2,1,1,1,1,3]⟩,
  ⟨118,2187,[2,0,0,3,0,3,0,0,3,3,0,3,0,3,0,3,3,0,4,2,1,1,1,2,1,2,1,2,2,2,1,1,1,2,1,1,1,1,3]⟩,
  ⟨361,2187,[2,0,0,3,0,3,0,0,3,3,0,3,0,3,0,3,3,4,1,2,1,2,1,2,1,2,2,2,1,1,1,2,1,1,1,1,3]⟩,
  ⟨1234,2187,[2,0,0,3,0,3,0,0,3,0,0,3,3,3,3,3,0,4,2,1,1,2,1,2,1,2,2,2,1,1,1,2,1,1,1,1,3]⟩,
  ⟨1814,2187,[2,0,0,0,0,3,3,3,0,3,3,0,0,3,3,3,0,4,2,1,1,2,2,1,1,2,2,2,1,1,1,2,1,1,1,1,3]⟩,
  ⟨1625,6561,[2,0,0,0,0,3,3,0,0,3,3,3,3,0,3,3,3,0,4,2,1,1,2,2,2,1,1,2,2,2,1,1,1,2,1,1,1,1,3]⟩,
  ⟨3196,6561,[2,0,0,3,0,3,0,0,3,3,0,3,0,3,0,3,0,3,3,4,1,2,1,2,1,2,1,2,1,2,2,2,1,1,1,2,1,1,1,1,3]⟩,
  ⟨10243,19683,[2,0,0,3,0,3,0,0,3,3,0,3,0,3,0,3,0,3,0,3,3,4,1,2,1,2,1,2,1,2,1,2,1,2,2,2,1,1,1,2,1,1,1,1,3]⟩,
  ⟨20449,59049,[2,0,0,3,0,3,0,0,3,3,0,3,0,3,0,3,0,3,0,3,0,3,3,4,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,2,1,1,1,2,1,1,1,1,3]⟩
]

private def exactTest (p : Repair) : Bool :=
  decide (follow (pay marks (38*p.start) (38*p.stride))
    (p.start,p.stride) p.word = some (p.target,p.targetStride))

/-- Every guard, permitted helper, strict original price and exact endpoint. -/
theorem checked : repairs.all exactTest = true := by
  decide +kernel

/-- Direct drop-in subtrees for the common original-budget interval. -/
theorem patches_checked :
    repairs.all (fun p => gSafe marks 38 38 (.word p.word) p.start p.stride) = true := by
  decide +kernel

/-- The target is exactly 3B-1 when the input is 4B-1. -/
theorem endpoint_identity (r m j : Nat) :
    4*(1379+1728*r+1728*m*j)+1 =
    3*(1839+2304*r+2304*m*j) := by ring

/-- Label comparison under the SAME original B and its SAME Below. -/
theorem comparison {P : Nat → Prop} {V : Nat → Nat} {B : Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices marks V)
    (below : TriplingAgreementBelowWith V P B) {p : Repair}
    (mem : p ∈ repairs) (j : Nat)
    (budget : 38*(p.start+p.stride*j) ≤ V B) :
    P (p.start+p.stride*j) ↔ P (p.target+p.targetStride*j) := by
  have h : follow (pay marks (38*p.start) (38*p.stride))
      (p.start,p.stride) p.word = some (p.target,p.targetStride) :=
    of_decide_eq_true (List.all_eq_true.mp checked p mem)
  have fee : 38*p.start+38*p.stride*j ≤ V B := by nlinarith only [budget]
  exact g_label hp price fee below h

/-- ID, OH, and the middle return, as rational affine maps. -/
def rise (x : ℚ) : ℚ := (4*x-2)/3
def fall (x : ℚ) : ℚ := (3*x+1)/4
def core (x : ℚ) : ℚ := (3*x-4)/2

theorem core_conjugacy (x : ℚ) : fall (core (rise x)) = core x := by
  dsimp [rise,fall,core]
  ring

/-- The affine identity holds at every ladder height.
Guard and price certification above is limited to the listed repairs. -/
theorem core_conjugacy_iterate (t : Nat) (x : ℚ) :
    (fall^[t]) (core ((rise^[t]) x)) = core x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    calc
      (fall^[t+1]) (core ((rise^[t+1]) x)) =
          fall ((fall^[t]) (core ((rise^[t]) (rise x)))) := by
            rw [Function.iterate_succ_apply',Function.iterate_succ_apply]
      _ = fall (core (rise x)) := by rw [ih]
      _ = core x := core_conjugacy x

theorem price_boundaries :
    (2^21 : Nat) < 38*3^10 ∧ 38*3^11 < 2^23 ∧
    (2^16 : Nat) < 38*3^7 ∧ 38*3^8 < 2^18 := by decide +kernel

#print axioms checked
#print axioms patches_checked
#print axioms comparison
#print axioms core_conjugacy_iterate
end CollatzConjecture.Tripling325EndpointLadder
