import Collatz.Community.Ledger.Row314B08SixArms

namespace CollatzConjecture.Row314B08TwoPortTest

open Axis36OddGate (Agree N)
open Axis36ReturnPrice (buyer)
open Row314B08GateFourInterior (BuyerExclusion)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314B08SixArms (Y2 Y3)
set_option autoImplicit false

/-- Test the intercept and the slope of both trajectories on a low-bit class. -/
def sameLine (h x p y q : ℕ) : Bool :=
  (shortcutStep^[h] x == shortcutStep^[h] y) &&
  (shortcutSlope h x * p == shortcutSlope h y * q)

theorem sameLine_sound {h x p y q : ℕ} (hit : sameLine h x p y q = true) (k : ℕ) :
    shortcutStep^[h] (x+2^h*(p*k)) = shortcutStep^[h] (y+2^h*(q*k)) := by
  obtain ⟨head, slope⟩ : shortcutStep^[h] x = shortcutStep^[h] y ∧
      shortcutSlope h x * p = shortcutSlope h y * q := by
    simpa [sameLine] using hit
  calc
    _ = shortcutStep^[h] x + shortcutSlope h x * (p*k) := shortcutIterate_add_pow h x (p*k)
    _ = shortcutStep^[h] y + shortcutSlope h y * (q*k) := by
      rw [head, ← Nat.mul_assoc, ← Nat.mul_assoc, slope]
    _ = _ := (shortcutIterate_add_pow h y (q*k)).symm

def test (h r : ℕ) : Bool :=
  sameLine h (N r) 1162261467 (Y2 r) 10460353203 ||
  sameLine h (N r) 1162261467 (Y3 r) 94143178827

theorem original {h r : ℕ} (hit : test h r = true) (k : ℕ) (excluded : BuyerExclusion)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer (r+2^h*k))) : Agree P (buyer (r+2^h*k)) := by
  have L : N (r+2^h*k) = N r+2^h*(1162261467*k) := by unfold N; ring
  have B (v : ℕ) : Y2 v = 6000803770 + 10460353203*v := by unfold Y2 N; omega
  have C (v : ℕ) : Y3 v = 54007233902 + 94143178827*v := by unfold Y3 N; omega
  refine Row314B08SixArms.original excluded _ ?_ inv below
  have either : sameLine h (N r) 1162261467 (Y2 r) 10460353203 = true ∨
      sameLine h (N r) 1162261467 (Y3 r) 94143178827 = true := by simpa [test] using hit
  rcases either with second | third
  · left
    refine ⟨h,h,?_⟩
    rw [L,show Y2 (r+2^h*k) = Y2 r+2^h*(10460353203*k) by rw [B,B];ring]
    exact sameLine_sound second k
  · right
    refine ⟨h,h,?_⟩
    rw [L,show Y3 (r+2^h*k) = Y3 r+2^h*(94143178827*k) by rw [C,C];ring]
    exact sameLine_sound third k

theorem residue (v h : ℕ) (hit : test h (v % 2^h) = true) (excluded : BuyerExclusion)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer v)) :
    Agree P (buyer v) := by
  have eq := Nat.mod_add_div v (2^h)
  have b : Below old P (buyer (v % 2^h + 2^h*(v/2^h))) := by rwa [eq]
  simpa only [eq] using original hit (v/2^h) excluded inv b

/-- Controls exercise each value of the two-port flag on actual physical heads. -/
theorem controls : test 20 0 = false ∧
    test 20 2 = true ∧
    test 20 54 = true ∧
    test 20 358 = true := by decide +kernel

end CollatzConjecture.Row314B08TwoPortTest

#print axioms CollatzConjecture.Row314B08TwoPortTest.sameLine_sound
#print axioms CollatzConjecture.Row314B08TwoPortTest.original
#print axioms CollatzConjecture.Row314B08TwoPortTest.residue
#print axioms CollatzConjecture.Row314B08TwoPortTest.controls
