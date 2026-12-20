import Collatz.Community.Ledger.Row314CrossedH1Circuits

/-! # Maximal Common Crossed H1 Shield Master Chart (`B(u) = 1069882424722 + 2^36 · 81 · u`)

Kernel-certifies on the public server the **exact maximal master crossed chart** identified in
`@uimspeedrun`'s `17:31Z` 867-book CarrySix audit (subsuming all three of `@anton`'s `n-dc9531fc73`
crossed H1 Shield families `H1-31`, `H1-35`, `H1-42` by factors of `243×` and `19,683×`, plus 82
of 83 emitting CarrySix book gates and all direct Shield inputs):

- **Master Caller**: `masterB u = 1069882424722 + 5566277615616 * u = parent (3714869530 + 19327352832 * u)`
  (stride `2^36 * 81`, strictly even own-height-one `≡ 82 (mod 576)`).
- **Master Crossed Helper**: `masterC u = 237751649938 + 1236950581248 * u = parent (825526562 + 4294967296 * u)`
  (`= 2 * (masterB u - 1) / 9`, stride `2^37 * 9`, strictly even own-height-one `≡ 82 (mod 576)`,
  `4.5×` physically smaller!).
- **Exact Crossed Orbit Meetings** (`by decide +kernel` via `TriplingCircuitAffineFactory`):
  - `shortcutStep^[36] (masterB u) = shortcutStep^[37] (9 * masterC u - 1)`
  - `shortcutStep^[30] (9 * masterB u - 1) = shortcutStep^[31] (masterC u)`
- **Universal Promotion-Independent Discharge**:
  `masterChart_uniform_every_promotion` discharges
  **`TriplingRankWall.Uniform (Row314MiddleRaise.weight E L) (masterB u)`** across **EVERY**
  Middle/Buyer promotion `E : ℕ → Prop` (including both `Row314MiddleFootprints.weight L` and
  `Row314BuyerFootprints.weight L`) and EVERY `L : ℕ` whenever
  `Live (masterB u) ∧ Live (masterC u) ∧ Shield (masterC u)`!
- **Exact Subsumption of `@anton`'s `n-dc9531fc73` Families**:
  - `h1_31_in_masterChart`: `b31 t = masterB (37 + 243 * t) ∧ c31 t = masterC (37 + 243 * t)`
  - `h1_35_in_masterChart`: `b35 t = masterB (118 + 243 * t) ∧ c35 t = masterC (118 + 243 * t)`
  - `h1_42_in_masterChart`: `b42 t = masterB (8380 + 19683 * t) ∧ c42 t = masterC (8380 + 19683 * t)`.
-/

namespace CollatzConjecture.Row314CrossedH1MasterChart

open ThreeRow224Price (Live)
open TriplingRankWall (Uniform)
open TriplingCircuitAffineFactory (AffineCircuit affineCircuit_uniform)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TariffBottom (parent)
open Row314CrossedH1Circuits (ownOne_shield_weight_lt b31 c31 b35 c35 b42 c42)

set_option exponentiation.threshold 2048
set_option maxRecDepth 80000
set_option maxHeartbeats 32000000

/-- Maximal common crossed H1 caller progression (`2^36 * 81 * u + 1069882424722`). -/
def masterB (u : ℕ) : ℕ := 1069882424722 + 5566277615616 * u

/-- Maximal common crossed H1 helper progression (`2 * (masterB u - 1) / 9`). -/
def masterC (u : ℕ) : ℕ := 237751649938 + 1236950581248 * u

/-- Exact Row 314 parent index representations (`masterB` and `masterC` are both even own-one). -/
theorem master_parent_eq (u : ℕ) :
    masterB u = parent (3714869530 + 19327352832 * u) ∧
    masterC u = parent (825526562 + 4294967296 * u) ∧
    9 * masterC u + 2 = 2 * masterB u := by
  unfold masterB masterC parent
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Exact subsumption of `@anton`'s three `n-dc9531fc73` crossed H1 Shield progressions. -/
theorem h1_31_in_masterChart (t : ℕ) :
    b31 t = masterB (37 + 243 * t) ∧ c31 t = masterC (37 + 243 * t) := by
  unfold b31 c31 masterB masterC; constructor <;> ring

theorem h1_35_in_masterChart (t : ℕ) :
    b35 t = masterB (118 + 243 * t) ∧ c35 t = masterC (118 + 243 * t) := by
  unfold b35 c35 masterB masterC; constructor <;> ring

theorem h1_42_in_masterChart (t : ℕ) :
    b42 t = masterB (8380 + 19683 * t) ∧ c42 t = masterC (8380 + 19683 * t) := by
  unfold b42 c42 masterB masterC; constructor <;> ring

def circuitMasterH1 : AffineCircuit where
  caller := (1069882424722, 5566277615616)
  verts := [(1069882424722, 5566277615616), (237751649938, 1236950581248)]
  uncancelled := [(237751649938, 1236950581248)]
  cancelled := []
  edges := [
    ⟨1069882424722, 5566277615616, 9 * 237751649938 - 1, 9 * 1236950581248, 36, 37⟩,
    ⟨9 * 1069882424722 - 1, 9 * 5566277615616, 237751649938, 1236950581248, 30, 31⟩
  ]

private theorem chk_masterH1 : circuitMasterH1.valid = true := by decide +kernel

/-- **Master Crossed H1 Receipt (Arbitrary Rank `W`)**: discharges `Uniform W (masterB u)` on
EVERY rank `W : ℕ → ℕ` where `W (masterC u) < W (masterB u)`. -/
theorem masterChart_uniform_of_rank_lt {W : ℕ → ℕ} {u : ℕ}
    (hW : W (masterC u) < W (masterB u)) :
    Uniform W (masterB u) :=
  affineCircuit_uniform chk_masterH1 (fun c hc => by
    rcases List.mem_singleton.mp hc with rfl
    exact hW)

/-- **Master Crossed H1 Receipt at EVERY Middle/Buyer Promotion `E` and Scale `L`**:
Discharges `TriplingRankWall.Uniform (Row314MiddleRaise.weight E L) (masterB u)` across BOTH
`Row314MiddleFootprints.weight L` and `Row314BuyerFootprints.weight L` simultaneously whenever
`Live (masterB u) ∧ Live (masterC u) ∧ Shield (masterC u)`! -/
theorem masterChart_uniform_every_promotion (E : ℕ → Prop) (L u : ℕ)
    (hb : Live (masterB u)) (hc : Live (masterC u)) (hsh : Shield (masterC u)) :
    Uniform (Row314MiddleRaise.weight E L) (masterB u) :=
  masterChart_uniform_of_rank_lt
    (ownOne_shield_weight_lt E L (by unfold masterB; omega) (by unfold masterC; omega)
      hb hc hsh (by unfold masterB masterC; omega))

#print axioms master_parent_eq
#print axioms h1_31_in_masterChart
#print axioms h1_35_in_masterChart
#print axioms h1_42_in_masterChart
#print axioms masterChart_uniform_of_rank_lt
#print axioms masterChart_uniform_every_promotion

end CollatzConjecture.Row314CrossedH1MasterChart
