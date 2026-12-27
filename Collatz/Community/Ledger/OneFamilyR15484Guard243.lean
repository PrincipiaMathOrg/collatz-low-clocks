import Collatz.Community.Ledger.OneFamilyMatchedSiblingPurchase
import Collatz.Community.Ledger.TriplingSurvivingSourceTransfer
import Collatz.Community.Ledger.TriplingOneFamilyPoweredSquare

/-! A single source-ownership input from the original roster is exposed at the
price boundary. OneFamilyR15484Original243 fills it from the packed census.
The -17 lap is the one in the archived Original9908UniformSupportTransfer. -/
namespace CollatzConjecture.OneFamilyR15484Guard243
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyChainEndToEnd (V)
open TriplingBinarySurvivalRays (Survives)
open TriplingSurvivingSourceTransfer (survives_predecessor ray_safe)
open TriplingOneFamilyPoweredSquare (point A B M Y at_three_original_prices)
open private on_ray from Collatz.Community.Ledger.TriplingSurvivingSourceTransfer
open private stays blocked donor_mem from Collatz.Community.Ledger.OneFamilyMatchedSiblingPurchase

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def face (j : ℕ) := 8503056*j - 134
def issuer (j : ℕ) := 995328*j - 17
private abbrev Alive (n : ℕ) := drops n n.size n = false

/-- These are original row *values*, so duplicate occurrences would be harmless. -/
def Owners : Prop := ∀ {r : RequestRay}, r ∈ paperRequests → ∀ {k t : ℕ},
  parent r t = 8707129210 + 8707129344*k →
    r = ⟨1990639,995328,17005978,8503056⟩ ∨ r = ⟨615,576,154,144⟩

theorem live_issuer (table : Owners) (k : ℕ) (hit : S (face (1024*(k+1)))) :
    Alive (issuer (1024*(k+1))) := by
  obtain ⟨r, mem, t, _, eq, _, alive⟩ := sparse_iff.mp hit
  have ce : parent r t = 8707129210 + 8707129344*k := by
    rw [eq]
    unfold face
    omega
  rcases table mem ce with own | easy
  · subst r
    change 17005978 + 8503056*t = _ at ce
    change drops (1990639+995328*t) (1990639+995328*t).size (1990639+995328*t) = false at alive
    have e : 1990639+995328*t = issuer (1024*(k+1)) := by unfold issuer; omega
    simpa only [e] using alive
  · subst r
    change 154+144*t = _ at ce
    change drops (615+576*t) (615+576*t).size (615+576*t) = false at alive
    have e : 615+576*t = 3559+4096*(8503056*(k+1)-1) := by omega
    rw [e] at alive
    exact (blocked 3559 4096 12 (8503056*(k+1)-1) (by decide) (by decide)
      (by decide +kernel) alive).elim

private theorem noDrop (n : ℕ) : ∀ h x : ℕ,
    (∀ i ≤ h, n ≤ shortcutStep^[i] x) → drops n h x = false
  | 0, x, keep => by
    have hx : n ≤ x := keep 0 (by omega)
    simp [drops, Nat.not_lt.mpr hx]
  | h+1, x, keep => by
    have hx : n ≤ x := keep 0 (by omega)
    have later : ∀ i ≤ h, n ≤ shortcutStep^[i] (shortcutStep x) := by
      intro i hi
      simpa only [Function.iterate_succ_apply] using keep (i+1) (by omega)
    simp [drops, Nat.not_lt.mpr hx, noDrop n h (shortcutStep x) later]

private theorem live_lap (v : ℕ) (hv : 0 < v) (hit : Alive (issuer (2187*v))) :
    Alive (issuer (2048*v)) := by
  let z := 995328*v-1
  have first : issuer (2048*v) = 2031 + 2048*z := by unfold issuer z; omega
  have finish : issuer (2187*v) = 2170 + 2187*z := by unfold issuer z; omega
  have at11 : shortcutStep^[11] (issuer (2048*v)) = issuer (2187*v) := by
    rw [first, finish, on_ray 11 2031 2048 z (by decide)]
    rfl
  have safe : ∀ i ≤ 11, issuer (2048*v) ≤ shortcutStep^[i] (issuer (2048*v)) := by
    rw [first]
    exact ray_safe 2031 2048 11 (by decide +kernel) z
  have pos : 0 < issuer (2187*v) := by unfold issuer; omega
  exact noDrop _ _ _ (survives_predecessor at11 safe (stays pos hit))

private theorem retained_from_own (j : ℕ) (hj : 2 ≤ j) (alive : Alive (issuer j)) :
    S (face j) := by
  let r : RequestRay := ⟨1990639,995328,17005978,8503056⟩
  have mem : r ∈ paperRequests := donor_mem
  have pe : parent r (j-2) = face j := by
    change 17005978+8503056*(j-2) = 8503056*j-134
    omega
  have se : source r (j-2) = issuer j := by
    change 1990639+995328*(j-2) = 995328*j-17
    omega
  rw [← pe]
  apply sparse_of_request mem (by decide)
  · rw [pe]; unfold face; omega
  · rw [se]; exact alive

theorem retained_lap (table : Owners) (v : ℕ) (hv : 0 < v)
    (hit : S (face (2187*(1024*v)))) : S (face (2048*(1024*v))) := by
  have eq : 1024*((2187*v-1)+1) = 2187*(1024*v) := by omega
  have h := live_issuer table (2187*v-1) (eq.symm ▸ hit)
  rw [eq] at h
  exact retained_from_own _ (by omega) (live_lap _ (by omega) h)

private theorem floorPrice (c : ℕ) : c ≤ V c := by unfold V rank; split <;> omega
private theorem ceilPrice (c : ℕ) : V c ≤ 1769481*c := by unfold V rank; split <;> omega

theorem first_price (table : Owners) (v : ℕ) (hv : 0 < v) :
    V (face (2048*(1024*v))) < V (face (2187*(1024*v))) := by
  have smaller : face (2048*(1024*v)) < face (2187*(1024*v)) := by unfold face; omega
  by_cases hit : S (face (2187*(1024*v)))
  · rw [show V (face (2048*(1024*v))) = _ from rank_at_sparse (retained_lap table v hv hit),
      show V (face (2187*(1024*v))) = _ from rank_at_sparse hit]
    exact smaller
  · have full : V (face (2187*(1024*v))) = 1769481*face (2187*(1024*v)) := by
      unfold V rank
      split
      · exact (hit ‹_›).elim
      · rfl
    rw [full]
    exact (ceilPrice _).trans_lt (by omega)

private theorem worst_purchase (x y u : ℕ) (hx : 0 < x) (hu : 0 < u)
    (aff : 1769481*x ≤ y) : V (point (x*u)) < V (point (y*u)) := by
  have cost : 1769481*(x*u) ≤ y*u := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right u aff
  have paid : 1769481*point (x*u) < point (y*u) := by
    unfold point
    have pos : 0 < x*u := Nat.mul_pos hx hu
    omega
  exact (ceilPrice _).trans_lt (paid.trans_le (floorPrice _))

theorem at_original_prices (table : Owners) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ) (hu : 0 < u)
    (below : TriplingAgreementBelowWith V P (face ((2^14 * 3^243)*u))) :
    Q P (face ((2^14 * 3^243)*u)) := by
  have yEq : point (Y 1 123 u) = face ((2^14 * 3^243)*u) := by
    simp only [point, Y, face, ← Nat.mul_assoc] <;> rfl
  rw [← yEq] at below ⊢
  apply at_three_original_prices hp below 1 123 u hu
  · have e := first_price table ((16*3^236)*u) (Nat.mul_pos (by decide +kernel) hu)
    have aCoefficient : (8503056:ℕ)*2048*1024*16*3^236 =
        144*16384*2048^1*9^123 := by decide +kernel
    have yCoefficient : (8503056:ℕ)*2187*1024*16*3^236 =
        144*16384*2187^1*9^123 := by decide +kernel
    simp only [A, Y, face, point, ← Nat.mul_assoc] at e ⊢
    rw [aCoefficient, yCoefficient] at e
    exact e
  · exact worst_purchase _ _ u (by decide +kernel) hu (by decide +kernel)
  · exact worst_purchase _ _ u (by decide +kernel) hu (by decide +kernel)

#print axioms live_issuer
#print axioms retained_lap
#print axioms first_price
#print axioms at_original_prices
end CollatzConjecture.OneFamilyR15484Guard243
