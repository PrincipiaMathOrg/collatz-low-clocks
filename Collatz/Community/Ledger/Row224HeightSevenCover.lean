import Collatz.Community.Ledger.LowRowAffineCover

namespace CollatzConjecture.Row224HeightSevenCover

open ThreeHeightSixGateCertificates (value)
open LowRowAffineCover (Leaf Buy)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

/-- Row 224 helpers have height three, four or five. Row 314 keeps the plain Cheap7 guard. -/
def deny : List (ℕ × ℕ) := [(256,20)]

def cap : ℕ := 2^30

private def book : List Leaf := [
  ⟨0, 3, 10, [
    ⟨⟨743789908, 38654705664⟩, 32, false⟩,
    ⟨⟨2905426, 150994944⟩, 24, false⟩,
    ⟨⟨60246920404, 3131031158784⟩, 32, true⟩,
    ⟨⟨743789044, 38654705664⟩, 32, false⟩,
    ⟨⟨2905300, 150994944⟩, 24, false⟩,
    ⟨⟨1452466, 75497472⟩, 23, false⟩,
    ⟨⟨306388, 15925248⟩, 16, true⟩
  ]⟩,
  ⟨1, 3, 10, [
    ⟨⟨212948308, 603979776⟩, 26, false⟩,
    ⟨⟨106474132, 301989888⟩, 25, false⟩,
    ⟨⟨831826, 2359296⟩, 18, false⟩,
    ⟨⟨3743218, 10616832⟩, 17, true⟩,
    ⟨⟨1703573812, 4831838208⟩, 29, false⟩,
    ⟨⟨9981874, 28311552⟩, 20, true⟩
  ]⟩,
  ⟨2, 3, 10, [
    ⟨⟨6473044, 9437184⟩, 20, false⟩,
    ⟨⟨2485643572, 3623878656⟩, 27, false⟩,
    ⟨⟨4854772, 7077888⟩, 18, true⟩,
    ⟨⟨1657100404, 2415919104⟩, 28, true⟩
  ]⟩
]

private def leaf (r : Fin 3) : Leaf :=
  book[r.val]'(by simpa only [book, List.length_cons, List.length_nil] using r.isLt)

private theorem checked : ∀ r : Fin 3,
    (leaf r).seed = r.val ∧ (leaf r).period = 3 ∧ (leaf r).Valid 532 9216 cap deny := by
  decide +kernel

/-- Every coefficient of the literal row-224 height-seven family has a positive
affine purchase using only eligible lower-height row-224 or plain row-314 gates. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (buy : Buy cap deny P (532 + 9216*t)) :
    P (532+9216*t) ↔ P (9*(532+9216*t)-1) := by
  let addr : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨seed, period, valid⟩ := checked addr
  have formula : value ((leaf addr).source 532 9216) (t/3) = 532+9216*t := by
    change 532 + 9216*(leaf addr).seed + (9216*(leaf addr).period)*(t/3) = _
    rw [seed, period]
    change 532 + 9216*(t % 3) + (9216*3)*(t/3) = _
    have split := Nat.mod_add_div t 3
    omega
  rw [← formula] at buy ⊢
  exact Leaf.pay inv valid (t/3) buy

#print axioms pay
end CollatzConjecture.Row224HeightSevenCover
